#!/usr/bin/env python3
"""离线、确定性的单页中文/英文定量比较图稿生成器。

用法：python compose.py plan.json fresh_out

按 plan.json 生成 drawing.svg、evidence.json、compose_record.json，并调用同目录
audit_export.py 完成 PDF/PNG 导出与全项自检；自检不过即非零退出，绝不留下旧的
预览文件。plan.json 里的相对路径一律以 plan.json 所在目录为基准。
"""
import csv
import hashlib
import json
import math
import shutil
import subprocess
import sys
from pathlib import Path
from xml.sax.saxutils import escape

W, H = 1600, 1000  # 默认画布；plan.canvas 可指定其他尺寸，布局坐标按比例缩放
MAX_SIDE = 16384
MAX_PIXELS = 32_000_000
FONT = "sans-serif"
BLUE, ORANGE, INK, MUTED, PANEL = "#0b3d91", "#f0a500", "#17202a", "#52606d", "#f3f6fa"
MISSING = {"", "na", "n/a", "nan", "null", "missing", "缺测"}
MAX_SERIES = 6
# 面板内文字按可用宽度折行：17px 字号下 1 个字符约 17px，问题/结论面板内宽约 660px
CLAIM_WIDTH = 37
LEGEND_NAME_MAX = 20
_FX = _FY = 1.0  # 由 plan.canvas 设定的缩放系数


def text_value(item):
    if isinstance(item, str):
        return item, "plan.json", "plan 字段"
    if isinstance(item, dict):
        return (str(item.get("text", item.get("value", ""))),
                str(item.get("source", "plan.json")),
                str(item.get("locator", "plan 字段")))
    return "", "plan.json", "plan 字段"


def safe_id(s):
    return "".join(ch if ch.isalnum() or ch in "-_" else "_" for ch in str(s)) or "item"


def wrap(text, width, max_lines=6):
    text = str(text or "")
    if not text:
        return [""]
    lines, line, count = [], "", 0
    for ch in text:
        step = 1 if ord(ch) > 127 else 0.55
        if line and count + step > width:
            lines.append(line)
            line, count = ch, step
        else:
            line += ch
            count += step
    if line:
        lines.append(line)
    if len(lines) > max_lines:
        lines = lines[:max_lines]
        lines[-1] = lines[-1][:max(1, len(lines[-1]) - 1)] + "…"
    return lines


def T(ident, x, y, value, size=18, color=INK, weight="normal", anchor="start",
      max_lines=6, width=None):
    lines = wrap(value, width if width is not None else max(10, int(72 - size * 1.5)),
                 max_lines)
    x, y = x * _FX, y * _FY
    out = [f'<text id="{ident}" x="{x:.1f}" y="{y:.1f}" fill="{color}" font-family="{FONT}" font-size="{size}px" font-weight="{weight}" text-anchor="{anchor}">']
    for i, line in enumerate(lines):
        out.append(f'<tspan x="{x:.1f}" dy="{0 if i == 0 else size * 1.35:.1f}">{escape(line)}</tspan>')
    out.append("</text>")
    return "".join(out)


def rect(ident, x, y, w, h, fill, stroke="none", sw=1, rx=0):
    x, y, w, h = x * _FX, y * _FY, w * _FX, h * _FY
    return f'<rect id="{ident}" x="{x:.1f}" y="{y:.1f}" width="{max(0.1,w):.1f}" height="{max(0.1,h):.1f}" fill="{fill}" stroke="{stroke}" stroke-width="{sw}" rx="{rx}"/>'


def resolve_source(src, base, outdir, copied):
    """把 plan 中的来源解析为 outdir/sources 下的相对路径。

    只有确实存在的本地文件才会被复制；普通字符串（如列名 "A"、"B"）不会被
    当成文件路径。相对路径一律以 plan.json 所在目录为基准。
    """
    p = Path(str(src))
    if not p.is_absolute():
        p = (base / p).resolve()
    else:
        p = p.resolve()
    key = str(p)
    if key in copied:
        return copied[key]
    if not p.is_file():
        return "sources/plan.json"
    name = p.name
    target = outdir / "sources" / name
    if target.exists() and target.resolve() != p:
        digest = hashlib.sha256(p.read_bytes()).hexdigest()[:8]
        name = "%s-%s%s" % (p.stem, digest, p.suffix)
        target = outdir / "sources" / name
    if target.resolve() != p:
        shutil.copyfile(p, target)
    copied[key] = "sources/" + name
    return copied[key]


def load_rows(data, base):
    csv_path = Path(data.get("csv", ""))
    if not csv_path.is_absolute():
        csv_path = (base / csv_path).resolve()
    if not csv_path.is_file():
        raise ValueError("CSV 不存在：%s" % csv_path)
    with csv_path.open(encoding="utf-8-sig", newline="") as f:
        reader = csv.DictReader(f, strict=True)
        names = reader.fieldnames or []
        if not names or len(names) != len(set(names)) or "" in names:
            raise ValueError("CSV 表头为空或不唯一")
        rows = list(reader)
    return csv_path, names, rows


def main():
    if len(sys.argv) != 3:
        print("用法：python compose.py plan.json fresh_out", file=sys.stderr)
        return 2
    plan_path, outdir = Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve()
    if plan_path == outdir:
        print("错误：plan 文件与输出目录不能相同", file=sys.stderr)
        return 2
    plan = json.loads(plan_path.read_text(encoding="utf-8-sig"))
    if not isinstance(plan, dict):
        print("错误：plan.json 顶层必须是对象", file=sys.stderr)
        return 2
    global _FX, _FY
    canvas = plan.get("canvas") or {}
    if not isinstance(canvas, dict):
        raise ValueError("canvas 必须是对象")
    def _canvas_int(v, default):
        if v is None:
            return default
        if isinstance(v, bool) or not isinstance(v, (int, float, str)):
            raise ValueError("canvas 宽高必须是整数")
        if isinstance(v, float) and not v.is_integer():
            raise ValueError("canvas 宽高必须是整数")
        try:
            return int(v)
        except (TypeError, ValueError):
            raise ValueError("canvas 宽高必须是整数")
    cw, ch = _canvas_int(canvas.get("width"), W), _canvas_int(canvas.get("height"), H)
    if cw < 100 or ch < 100:
        raise ValueError("画布宽高至少为 100")
    if cw > MAX_SIDE or ch > MAX_SIDE or cw * ch > MAX_PIXELS:
        raise ValueError("画布超限：%d×%d（单边 ≤ %d，总像素 ≤ %d 万）"
                         % (cw, ch, MAX_SIDE, MAX_PIXELS // 10000))
    _FX, _FY = cw / W, ch / H
    base = plan_path.parent
    outdir.mkdir(parents=True, exist_ok=True)
    (outdir / "sources").mkdir(parents=True, exist_ok=True)
    copied = {}
    plan_target = outdir / "sources" / "plan.json"
    if plan_target.resolve() != plan_path:
        shutil.copyfile(plan_path, plan_target)
    copied[str(plan_path)] = "sources/plan.json"
    evidence = {"generator": "compose.py", "version": "2.4",
                "required_ids": [], "elements": [], "records": []}
    parts = []
    for key in ("question", "method", "result", "conclusion", "conditions", "limitations"):
        if key in plan:
            parts.append((key, text_value(plan[key])))
    aliases = {"问题": "question", "方法": "method", "结果": "result",
               "结论": "conclusion", "条件": "conditions", "限制": "limitations"}
    for cn, en in aliases.items():
        if cn in plan and en not in {k for k, _ in parts}:
            parts.append((en, text_value(plan[cn])))
    if not parts:
        raise ValueError("plan.json 未提供任何问题/方法/结果/结论内容")

    def register_claim(key, item):
        txt, src, loc = item
        src_rel = resolve_source(src, base, outdir, copied)
        ident = "claim-" + key
        evidence["required_ids"].append(ident)
        evidence["elements"].append({
            "id": ident, "source": src_rel, "locator": loc, "value": txt,
            "encoding": "文字主张，未进行语义推断"})
    for key, item in parts:
        register_claim(key, item)

    svg = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{cw}" height="{ch}" viewBox="0 0 {cw} {ch}"><title>定量比较图稿</title><desc>离线生成，问题、方法、结果、结论、条件和限制均保留来源定位。</desc>']
    svg.append('<g id="layer-background">'
               + rect("background", 0, 0, W, H, "#ffffff")
               + T("title", 55, 65, plan.get("title", "定量比较"), 30, INK, "bold",
                   max_lines=1, width=49)
               + '</g>')
    svg.append('<g id="layer-panels">')
    panels = [("panel-question", 45, 105, 735, 205, "问题"),
              ("panel-method", 45, 335, 735, 205, "方法"),
              ("panel-result", 805, 105, 750, 785, "结果"),
              ("panel-conclusion", 45, 565, 735, 325, "结论与边界")]
    for pid, x, y, w, h, label in panels:
        svg.append(rect(pid, x, y, w, h, PANEL, "#c7d2de", 2, 16))
        svg.append(T(pid + "-heading", x + 24, y + 42, label, 22, INK, "bold"))
    svg.append('</g><g id="layer-entities">')
    spots = {"question": (70, 175, 6), "method": (70, 405, 6),
             "result": (830, 180, 3), "conclusion": (70, 645, 6),
             "conditions": (70, 745, 6), "limitations": (70, 845, 6)}
    for key, item in parts:
        if key in spots:
            x, y, cap = spots[key]
            svg.append(T("claim-" + key, x, y, item[0] or "未提供", 17, INK,
                         max_lines=cap, width=CLAIM_WIDTH))
    svg.append('</g>')

    data = plan.get("data") or plan.get("csv_data")
    csv_path = None
    if data:
        if not isinstance(data, dict):
            raise ValueError("data 必须是对象")
        csv_path, names, rows = load_rows(data, base)
        copied_csv = resolve_source(str(csv_path), base, outdir, copied)
        filters = data.get("filter", data.get("where", {}))
        if not isinstance(filters, dict):
            raise ValueError("filter 必须是列到字符串的对象")
        filters = {str(k): str(v) for k, v in filters.items()}
        value_col = data.get("value_column", data.get("value"))
        series_col = data.get("series_column", data.get("series", "series"))
        unit = str(data.get("unit", ""))
        if value_col not in names or series_col not in names:
            raise ValueError("CSV 缺少 value_column 或 series_column")
        matches = [row for row in rows
                   if all(str(row.get(k, "")) == str(v) for k, v in filters.items())]
        if not matches:
            raise ValueError("筛选没有匹配行")
        grouped = {}
        for row in matches:
            grouped.setdefault(str(row.get(series_col, "")), []).append(row)
        if any(len(v) != 1 for v in grouped.values()):
            raise ValueError("筛选后每个系列必须唯一")
        series = list(grouped)
        if len(series) > MAX_SERIES:
            raise ValueError("系列数 %d 超过单页上限 %d" % (len(series), MAX_SERIES))
        idset = [safe_id(s) for s in series]
        if len(idset) != len(set(idset)):
            raise ValueError("系列名清洗后 id 冲突：%s" % series)
        vals = []
        for s in series:
            raw = (grouped[s][0].get(value_col) or "").strip()
            num = None
            if raw.lower() not in MISSING:
                try:
                    num = float(raw)
                except ValueError:
                    num = None
            if num is not None and not math.isfinite(num):
                num = None
            if num == 0.0 and raw.startswith("-"):
                raise ValueError("CSV 负零值 %s（系列 %s），需先核查来源数据" % (raw, s))
            vals.append((s, raw, num, grouped[s][0]))
        finite = [abs(v) for _, _, v, _ in vals if v is not None and math.isfinite(v)]
        if not finite:
            raise ValueError("筛选后没有可绘制的有限数值")
        maxv = max(finite) or 1.0
        zero, chart_top, chart_bottom = 470.0, 280.0, 600.0
        scale = min((zero - chart_top), (chart_bottom - zero)) / maxv
        svg.append('<g id="layer-data">')
        svg.append(rect("result-chart-bg", 830, 245, 700, 435, "#ffffff", "#d9e2ec", 1, 10))
        svg.append('<line id="result-zero-axis" x1="%.1f" y1="%.1f" x2="%.1f" y2="%.1f" stroke="#17202a" stroke-width="2"/>'
                   % (850 * _FX, zero * _FY, 1510 * _FX, zero * _FY))
        colors = {}
        for i, s in enumerate(series):
            colors[s] = BLUE if i % 2 == 0 else ORANGE
        bar_w = min(90.0, 560.0 / max(1, len(series)))
        for i, (s, raw, num, row) in enumerate(vals):
            cx = 850 + (i + 0.5) * 660 / len(series)
            bid, lid = "bar-" + safe_id(s), "bar-" + safe_id(s) + "-value"
            if num is not None:
                end = zero - num * scale
                y, h = min(zero, end), max(abs(end - zero), 0.1)
                svg.append(rect(bid, cx - bar_w / 2, y, bar_w, h, colors[s]))
                label_text = raw + (" " + unit if unit else "")
                svg.append(T(lid, cx, y - 10 if num >= 0 else y + h + 25,
                             label_text, 16, INK, "bold", "middle"))
                evidence["required_ids"] += [bid, lid]
                evidence["elements"] += [
                    {"id": bid, "source": copied_csv,
                     "locator": "筛选 %s，%s=%s，列 %s" % (filters, series_col, s, value_col),
                     "csv_cell": {"where": dict(filters, **{series_col: str(s)}),
                                  "column": value_col},
                     "value": raw, "unit": unit, "label_id": lid,
                     "legend_id": "legend-swatch-" + safe_id(s),
                     "bar": {"zero_y": zero * _FY, "scale": scale * _FY,
                             "axis_id": "result-zero-axis"},
                     "panel_id": "panel-result", "encoding_role": "data",
                     "encoding": "共用零轴的线性竖条"},
                    {"id": lid, "source": copied_csv,
                     "locator": "CSV 行 %s + %s=%s，%s 列" % (filters, series_col, s, value_col),
                     "value": raw, "unit": unit, "encoding": "原始精度标签（含单位）"},
                ]
            else:
                svg.append(T(bid + "-missing", cx, zero + 36, "缺测", 16, MUTED,
                             "bold", "middle"))
                evidence["required_ids"].append(bid + "-missing")
                evidence["elements"].append(
                    {"id": bid + "-missing", "source": copied_csv,
                     "locator": "筛选 %s，%s=%s，列 %s" % (filters, series_col, s, value_col),
                     "value": "缺测", "encoding": "不画条形，明确标注缺测"})
            # 颜色之外保留系列直标：条形下方直接标注系列名（与图例互为冗余）。
            shown_name = s if len(str(s)) <= 10 else str(s)[:9] + "…"
            svg.append(T(bid + "-series", cx, 665, shown_name, 15, INK, "normal", "middle"))
            evidence["elements"].append(
                {"id": bid + "-series", "source": copied_csv,
                 "locator": "筛选 %s，%s=%s，系列直标" % (filters, series_col, s),
                 "value": str(s), "encoding": "系列直标，颜色之外保留文字区分"})
        legend_rows = (len(series) + 3) // 4
        legend_y0 = 718.0
        for i, s in enumerate(series):
            col, row = i % 4, i // 4
            swid = "legend-swatch-" + safe_id(s)
            svg.append(rect(swid, 850 + col * 150, legend_y0 + row * 40, 18, 18, colors[s]))
            shown = s if len(str(s)) <= LEGEND_NAME_MAX else str(s)[:LEGEND_NAME_MAX - 1] + "…"
            svg.append(T("legend-label-" + safe_id(s), 875 + col * 150,
                         legend_y0 + row * 40 + 16, shown, 14, INK))
            evidence["elements"].append(
                {"id": swid, "source": copied_csv, "locator": "系列值 %s，图例" % s,
                 "value": str(s), "legend_for": "bar-" + safe_id(s)})
        note = ("单位：%s。" % unit if unit else "") + "正值向上，负值向下，零值与缺测分开标注；颜色之外保留系列直标。"
        note_y = legend_y0 + legend_rows * 40 + 24
        svg.append('<g id="layer-legend">'
                   + T("legend-heading", 850, 700, "图例与读图规则", 15, INK, "bold")
                   + T("legend-note", 850, note_y, note, 14, MUTED, max_lines=3)
                   + '</g>')
        svg.append('</g>')
    else:
        svg.append('<g id="layer-data">'
                   + T("result-no-data", 830, 280, "未提供真实 CSV，结果区仅保留文字来源，不生成数值条形。", 17, MUTED, max_lines=3, width=37)
                   + '</g>')
    svg.append('</svg>')

    svg_path = outdir / "drawing.svg"
    svg_path.write_text("".join(svg), encoding="utf-8")
    evidence["records"].append({
        "input_sha256": hashlib.sha256(plan_path.read_bytes()).hexdigest(),
        "csv": str(csv_path) if data else None,
        "deterministic": True})
    ev_path = outdir / "evidence.json"
    ev_path.write_text(json.dumps(evidence, ensure_ascii=False, indent=2), encoding="utf-8")
    record_path = outdir / "compose_record.json"
    record_path.write_text(json.dumps({
        "plan": str(plan_path), "output": str(outdir), "copied_sources": copied,
        "offline": True, "deterministic": True},
        ensure_ascii=False, indent=2), encoding="utf-8")

    # 导出与自检：交给同目录 audit_export.py，全部检查通过才会产生 drawing.pdf/png。
    checker = Path(__file__).with_name("audit_export.py")
    if checker.is_file():
        proc = subprocess.run(
            [sys.executable, "-B", str(checker), str(svg_path), str(ev_path), str(outdir)],
            capture_output=True, text=True)
        if proc.returncode != 0:
            print("自检未通过：%s" % (proc.stderr or proc.stdout).strip()[:2000],
                  file=sys.stderr)
            return 1
        paths = {"svg": str(svg_path), "evidence": str(ev_path),
                 "png": str(outdir / "drawing.png"), "pdf": str(outdir / "drawing.pdf"),
                 "audit": str(outdir / "audit.json"), "records": str(record_path)}
    else:
        print("警告：未找到同目录 audit_export.py，跳过自检与 PDF/PNG 导出", file=sys.stderr)
        paths = {"svg": str(svg_path), "evidence": str(ev_path),
                 "png": None, "pdf": None, "audit": None, "records": str(record_path)}
    print(json.dumps(paths, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except Exception as exc:  # noqa: BLE001
        print("错误：%s: %s" % (type(exc).__name__, exc), file=sys.stderr)
        raise SystemExit(1)
