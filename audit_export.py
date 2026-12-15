"""可编辑图稿导出检查器 v2.5（开发版）。

用法：python audit_export.py drawing.svg evidence.json outdir

本检查器做两件事：把可信、自包含的 SVG 导出为 PDF/PNG，并对"导出件是否忠实于
源图"做确定性检查。全部离线，只读写传入的三个路径。

设计原则：命令成功不等于图稿合格。凡是 MuPDF 渲染时会静默丢弃或改写的 SVG
特性，一律在导出前拒绝，而不是导出后假装通过。

依赖：PyMuPDF 和 Pillow（必需）；lxml（可选，缺失时退回标准库 xml.etree）；
pypdfium2（可选，用于独立读回 PDF，缺失时退回 PyMuPDF 复读）。
"""
import argparse
import csv
import hashlib
import xml.etree.ElementTree as ET
import json
import math
import re
import sys
from collections import Counter
from importlib.metadata import version
from pathlib import Path
from tempfile import TemporaryDirectory

SVG_NS = "http://www.w3.org/2000/svg"
SVG = "{%s}" % SVG_NS

# 允许出现的元素（白名单之外一律拒绝）
ALLOWED_TAGS = {
    "svg", "g", "title", "desc", "text", "tspan",
    "rect", "circle", "ellipse", "path", "line", "polyline", "polygon",
    "defs", "linearGradient", "radialGradient", "stop",
}

# 允许出现的表现属性（白名单之外一律拒绝）
PRESENTATION = {
    "fill", "stroke", "color", "opacity", "fill-opacity", "stroke-opacity",
    "stroke-width", "stroke-linecap", "stroke-linejoin", "fill-rule",
    "font-family", "font-size", "font-style", "font-weight", "text-anchor",
    "dominant-baseline", "display", "visibility",
    "stop-color", "stop-opacity",
}

# 允许出现的几何与结构属性
GEOMETRY = {
    "id", "style", "transform", "width", "height", "viewBox", "preserveAspectRatio",
    "x", "y", "dx", "dy", "x1", "x2", "y1", "y2", "cx", "cy", "r", "rx", "ry",
    "d", "points", "offset", "gradientUnits", "gradientTransform",
}

ALLOWED_ATTRS = PRESENTATION | GEOMETRY

# MuPDF 渲染 SVG 时会静默丢弃的特性：必须拒绝，否则导出件与源图不一致
FORBIDDEN_TAGS = {
    "marker": "MuPDF 不渲染 <marker>，箭头会消失；请用显式 <polygon> 画箭头",
    "clipPath": "MuPDF 不支持 <clipPath>，裁剪会失效；请自行计算几何并只画可见部分",
    "mask": "MuPDF 不支持 <mask>",
    "pattern": "MuPDF 不支持 <pattern>",
    "filter": "MuPDF 不支持 <filter>",
    "image": "位图嵌入后不可编辑，且本检查器只接受矢量源文件",
    "use": "MuPDF 对 <use> 的支持不可靠；请直接展开为实际图元",
    "textPath": "MuPDF 不支持沿路径排字",
    "switch": "MuPDF 不支持 <switch>",
    "foreignObject": "MuPDF 不支持 <foreignObject>",
}
FORBIDDEN_ATTRS = {
    "marker-start": "MuPDF 不渲染 marker-start，箭头会消失；请用显式 <polygon> 画箭头",
    "marker-mid": "MuPDF 不渲染 marker-mid，箭头会消失；请用显式 <polygon> 画箭头",
    "marker-end": "MuPDF 不渲染 marker-end，箭头会消失；请用显式 <polygon> 画箭头",
    "stroke-dasharray": "MuPDF 忽略 stroke-dasharray，虚线会导出成实线；请把虚线拆成同一条 path 的多段 M/L 子路径",
    "stroke-dashoffset": "与 stroke-dasharray 配套，一并拒绝",
    "clip-path": "MuPDF 忽略 clip-path，裁剪会失效；请自行计算几何并只画可见部分",
    "mask": "MuPDF 不支持 mask",
    "filter": "MuPDF 不支持 filter",
    "class": "不使用 CSS 类，避免样式表依赖",
    "href": "不接受外部引用",
}

# 字号下限：1 个 SVG 单位在导出时等于 1 个 PDF 点，低于此值印刷不可读
MIN_FONT_SIZE = 6.0
# 文字越界容差（点）
OVERFLOW_TOL = 0.5
# 两个文字片段重叠面积占较小者的比例上限，超过视为叠字
OVERLAP_RATIO = 0.40
# WCAG 对比度：低于 CONTRAST_HARD 视为不可读（硬错误）；
# 介于两者之间视为偏弱（警告），科研图稿的辅助标注常用浅灰，不宜一律拒绝
CONTRAST_HARD = 3.0
CONTRAST_NORMAL = 4.5
LARGE_FONT = 18.0
# 通用字体族关键字，出现这些不算"字体缺失"
GENERIC_FONTS = {"sans-serif", "serif", "monospace", "cursive", "fantasy", "system-ui"}
# 画布上限
MAX_SIDE = 16384
MAX_PIXELS = 32_000_000
# 箭头端点到目标形状外框的最大允许距离（SVG 单位）。
# 面板移动后若忘记更新连线坐标，端点会落在空白处，本项用于拦截这类陈旧坐标。
ARROW_TOL = 12.0
# 两个数据编码色在灰度下的最小相对亮度差。
# 低于该值时两者在黑白打印或灰度显示中几乎无法区分，只能靠形状或直标区分。
GRAY_MIN_DELTA = 0.10


def localname(tag):
    """取出不带命名空间的标签名，非字符串标签（注释等）返回空串。"""
    if not isinstance(tag, str):
        return ""
    return tag.split("}", 1)[1] if tag.startswith("{") else tag


def parse_style(value):
    """把内联 style 拆成 (属性, 值) 列表；遇到非法声明直接报错。"""
    out = []
    for decl in value.split(";"):
        decl = decl.strip()
        if not decl:
            continue
        prop, sep, val = decl.partition(":")
        prop = prop.strip()
        if not sep or prop not in PRESENTATION:
            raise ValueError("不支持的内联样式声明：%s" % decl)
        out.append((prop, val.strip()))
    return out


def collect(root):
    """遍历整棵树，收集结构、字号、字体、文本内容，并检查白名单。"""
    ids = Counter()
    refs = set()
    texts = []          # (元素 id, 归一化文本)
    font_sizes = []     # (元素 id, 字号)
    families = set()
    layers = 0
    text_count = 0

    def walk(node, inherited_size, inherited_family, in_defs):
        nonlocal layers, text_count
        tag = localname(node.tag)
        if tag in FORBIDDEN_TAGS:
            raise ValueError("禁用元素 <%s>：%s" % (tag, FORBIDDEN_TAGS[tag]))
        if tag not in ALLOWED_TAGS:
            raise ValueError("不支持的元素：<%s>" % tag)

        size = inherited_size
        family = inherited_family
        for key, value in node.attrib.items():
            if key in FORBIDDEN_ATTRS:
                raise ValueError("禁用属性 %s：%s" % (key, FORBIDDEN_ATTRS[key]))
            if key not in ALLOWED_ATTRS:
                raise ValueError("不支持的属性：%s" % key)
            decls = parse_style(value) if key == "style" else [(key, value)]
            for prop, val in decls:
                if prop in FORBIDDEN_ATTRS:
                    raise ValueError("禁用样式属性 %s：%s" % (prop, FORBIDDEN_ATTRS[prop]))
                # url() 只允许指向本文档内的渐变
                if re.search(r"url\s*\(", val, re.I):
                    m = re.fullmatch(r"url\(#([\w.:-]+)\)", val.strip())
                    if not m:
                        raise ValueError("不接受外部或不支持的引用：%s" % val)
                    refs.add(m.group(1))
                elif any(c in val for c in ("\\", "/*", "@")) and prop not in (
                    "transform", "gradientTransform"
                ):
                    raise ValueError("不接受表达式或外部资源：%s" % val)
                if prop == "font-size":
                    size = _parse_length(val, "font-size")
                elif prop == "font-family":
                    family = val

        ident = node.get("id")
        if ident is not None:
            if not ident.strip():
                raise ValueError("存在空的 id")
            ids[ident] += 1

        in_defs = in_defs or tag == "defs"
        if not in_defs:
            if tag == "text":
                content = "".join(node.itertext())
                if content.strip():
                    text_count += 1
                    texts.append((ident or "(无 id)", content))
                    font_sizes.append((ident or "(无 id)", size))
                    if family:
                        families.add(family)
            if tag == "g" and ident and any(
                localname(n.tag) in {"rect", "circle", "ellipse", "path", "line",
                                     "polyline", "polygon", "text"}
                for n in node.iter()
                if n is not node
            ):
                layers += 1

        for child in node:
            if isinstance(child.tag, str):
                walk(child, size, family, in_defs)

    walk(root, None, None, False)
    return ids, refs, texts, font_sizes, families, layers, text_count


def _parse_length(val, what):
    """解析字号等长度值，只接受纯数字或带 px 单位。"""
    m = re.fullmatch(r"([0-9]*\.?[0-9]+)(px)?", val.strip())
    if not m:
        raise ValueError("无法解析 %s：%s（只接受数字或 px）" % (what, val))
    return float(m.group(1))


def check_canvas(root):
    """画布必须是正整数宽高；viewBox 若存在必须与宽高完全一致。"""
    size = []
    for key in ("width", "height"):
        m = re.fullmatch(r"([1-9]\d*)(?:px)?", root.get(key, ""))
        if not m:
            raise ValueError("画布 %s 必须是正整数（SVG 单位或 px）" % key)
        size.append(int(m.group(1)))
    w, h = size
    if max(size) > MAX_SIDE or w * h > MAX_PIXELS:
        raise ValueError("画布超限：%d×%d（单边上限 %d，总像素上限 %d）"
                         % (w, h, MAX_SIDE, MAX_PIXELS))
    vb = root.get("viewBox")
    if vb is not None:
        parts = re.split(r"[\s,]+", vb.strip())
        if len(parts) != 4:
            raise ValueError("viewBox 格式错误：%s" % vb)
        try:
            vx, vy, vw, vh = (float(p) for p in parts)
        except ValueError:
            raise ValueError("viewBox 含非数字：%s" % vb)
        # 本检查器按 1:1 映射核对根画布、PDF 点和默认 PNG 像素。
        if (vx, vy) != (0.0, 0.0) or abs(vw - w) > 1e-6 or abs(vh - h) > 1e-6:
            raise ValueError(
                "本检查器要求 viewBox 等于 '0 0 %d %d'（当前 '%s'），以便按 1:1 核对坐标" % (w, h, vb)
            )
    return (w, h)


def check_typography(texts, font_sizes):
    """字号下限与负零标签检查。"""
    for ident, size in font_sizes:
        if size is None:
            raise ValueError("文字元素 %s 未指定字号（需显式 font-size）" % ident)
        if size < MIN_FONT_SIZE:
            raise ValueError(
                "文字元素 %s 字号 %.1f 小于下限 %.1f（1 单位 = 1 PDF 点），印刷不可读"
                % (ident, size, MIN_FONT_SIZE)
            )
    for ident, content in texts:
        for token in re.findall(r"-?\d+(?:\.\d+)?", content):
            if token.startswith("-") and float(token) == 0.0:
                raise ValueError(
                    "文字元素 %s 出现负零标签 '%s'（浮点误差未处理），应格式化为 0"
                    % (ident, token)
                )


def _num(node, key, default="0"):
    """读取一个纯数字或带 px 单位的长度属性。"""
    raw = node.get(key, default).strip()
    m = re.fullmatch(r'([+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?)(?:px)?', raw)
    if not m:
        raise ValueError('未验证：不支持 %s=%s' % (key, raw))
    return float(m.group(1))


def _parents(root):
    """建立子节点到父节点的映射，兼容 lxml 与标准库。"""
    return {child: parent for parent in root.iter() for child in parent}


def _require_plain(node, root, parents):
    """要求元素及其祖先链上没有 transform，也没有嵌套视口。

    本检查器只按"同一坐标系、无变换"核对几何；遇到变换一律报未验证，
    不猜坐标，也不把它当成通过。
    """
    ancestor = node
    while ancestor is not None:
        if 'transform' in ancestor.attrib:
            raise ValueError('未验证：元素或祖先有 transform')
        if ancestor is not node and ancestor is not root and localname(ancestor.tag) != 'g':
            raise ValueError('未验证：不支持嵌套视口或非 g 容器')
        ancestor = parents.get(ancestor)


def _shape_bounds(node, root, parents, zero_bar=False):
    """返回形状在根坐标系下的外框 (x0, y0, x1, y1)。"""
    _require_plain(node, root, parents)
    tag = localname(node.tag)
    if tag == 'rect':
        x, y = _num(node, 'x'), _num(node, 'y')
        w, h = _num(node, 'width'), _num(node, 'height')
        box = (x, y, x + w, y + h)
        if w <= 0 or h < 0 or (h == 0 and not zero_bar):
            raise ValueError('未验证：矩形宽高必须为正')
    elif tag in ('circle', 'ellipse'):
        cx, cy = _num(node, 'cx'), _num(node, 'cy')
        if tag == 'circle':
            rx = ry = _num(node, 'r')
        else:
            rx, ry = _num(node, 'rx'), _num(node, 'ry')
        if min(rx, ry) <= 0:
            raise ValueError('未验证：半径必须为正')
        box = (cx - rx, cy - ry, cx + rx, cy + ry)
    else:
        raise ValueError('未验证：只支持 rect / circle / ellipse')
    if not all(map(math.isfinite, box)):
        raise ValueError('未验证：坐标必须有限')
    return box


def _point_to_box_distance(px, py, box):
    """点到矩形外框的距离；在框内为 0。"""
    dx = max(box[0] - px, 0.0, px - box[2])
    dy = max(box[1] - py, 0.0, py - box[3])
    return math.hypot(dx, dy)


def _hidden_reason(node, parents):
    """返回元素不可见的原因（可见时返回 None）。

    检查自身与祖先链上的 display:none / visibility:hidden|collapse / opacity=0，
    以及形状自身 fill 与 stroke 均不可见（none 或对应 opacity 为 0）。
    """
    ancestor = node
    while ancestor is not None:
        style = dict(parse_style(ancestor.get("style", "")))
        attrs = {**style, **ancestor.attrib}
        if attrs.get("display", "").strip() == "none":
            return "display:none"
        if attrs.get("visibility", "").strip() in ("hidden", "collapse"):
            return "visibility:%s" % attrs.get("visibility", "").strip()
        if str(attrs.get("opacity", "1")).strip() == "0":
            return "opacity=0"
        ancestor = parents.get(ancestor)
    tag = localname(node.tag)
    if tag in SHAPE_TAGS:
        style = dict(parse_style(node.get("style", "")))
        attrs = {**style, **node.attrib}
        fill = str(attrs.get("fill", "black")).strip()
        stroke = str(attrs.get("stroke", "none")).strip()
        fill_op = str(attrs.get("fill-opacity", "1")).strip()
        stroke_op = str(attrs.get("stroke-opacity", "1")).strip()
        stroke_width = str(attrs.get("stroke-width", "1")).strip()
        fill_on = tag not in {"line", "polyline"} and fill not in ("", "none") and fill_op not in ("", "0")
        stroke_on = stroke not in ("", "none") and stroke_op not in ("", "0") and stroke_width not in ("", "0", "0.0")
        if not fill_on and not stroke_on:
            return "fill/stroke 均不可见"
    return None


SHAPE_TAGS = {"rect", "circle", "ellipse", "line", "polyline", "polygon", "path"}


def _arc_bounds(px, py, rx, ry, rot, laf, sf, ex, ey):
    """SVG 圆弧转整椭圆中心，返回椭圆轴对齐外框的 x/y 坐标列表。

    弧线落在整椭圆内，整椭圆的外框是弧线范围的保守上界。
    """
    if rx == 0 or ry == 0:
        return [px, ex], [py, ey]
    phi = math.radians(rot % 360.0)
    cos_p, sin_p = math.cos(phi), math.sin(phi)
    x1p = cos_p * (px - ex) / 2.0 + sin_p * (py - ey) / 2.0
    y1p = -sin_p * (px - ex) / 2.0 + cos_p * (py - ey) / 2.0
    lam = (x1p / rx) ** 2 + (y1p / ry) ** 2
    if lam > 1:
        k = math.sqrt(lam)
        rx, ry = rx * k, ry * k
    num = rx * rx * ry * ry - rx * rx * y1p * y1p - ry * ry * x1p * x1p
    den = rx * rx * y1p * y1p + ry * ry * x1p * x1p
    coef = math.sqrt(max(0.0, num / den)) if den > 0 else 0.0
    if laf == sf:
        coef = -coef
    cxp = coef * rx * y1p / ry if ry else 0.0
    cyp = -coef * ry * x1p / rx if rx else 0.0
    cx = cos_p * cxp - sin_p * cyp + (px + ex) / 2.0
    cy = sin_p * cxp + cos_p * cyp + (py + ey) / 2.0
    hw = math.hypot(rx * cos_p, ry * sin_p)
    hh = math.hypot(rx * sin_p, ry * cos_p)
    return [px, ex, cx - hw, cx + hw], [py, ey, cy - hh, cy + hh]


def _path_bounds(d):
    """解析 path d，返回 (x 坐标列表, y 坐标列表) 形式的保守外框点集。

    曲线用控制点凸包（曲线必在其控制点凸包内），圆弧用整椭圆外框；
    弧线标志与坐标紧贴书写等无法确定读法的形式按未验证报错。
    """
    tokens = re.findall(r"[A-Za-z]|[-+]?(?:\d*\.\d+|\d+\.?)(?:[eE][-+]?\d+)?", d)
    if not tokens or tokens[0] not in "Mm":
        raise ValueError("未验证：path d 必须以 M/m 开头")
    xs, ys = [], []
    cx = cy = sx = sy = 0.0
    prev_cmd = ""
    prev_ctrl = None
    i = 0

    def nums(n):
        nonlocal i
        if i + n > len(tokens):
            raise ValueError("未验证：path d 参数不足")
        try:
            out = [float(tokens[i + k]) for k in range(n)]
        except ValueError:
            raise ValueError("未验证：path d 含非法数字")
        i += n
        return out

    while i < len(tokens):
        tok = tokens[i]
        if len(tok) == 1 and tok.isalpha():
            prev_cmd = tok
            i += 1
            continue
        cmd = prev_cmd or "L"
        rel = cmd.islower()
        if cmd in "Mm":
            x, y = nums(2)
            cx, cy = (cx + x, cy + y) if rel else (x, y)
            sx, sy = cx, cy
        elif cmd in "Ll":
            x, y = nums(2)
            cx, cy = (cx + x, cy + y) if rel else (x, y)
        elif cmd in "Hh":
            cx = cx + nums(1)[0] if rel else nums(1)[0]
        elif cmd in "Vv":
            cy = cy + nums(1)[0] if rel else nums(1)[0]
        elif cmd in "Cc":
            v = nums(6)
            if rel:
                v = [cx + v[0], cy + v[1], cx + v[2], cy + v[3], cx + v[4], cy + v[5]]
            xs += [v[0], v[2], v[4]]
            ys += [v[1], v[3], v[5]]
            cx, cy = v[4], v[5]
            prev_ctrl = (v[2], v[3])
        elif cmd in "Ss":
            x2, y2, x, y = nums(4)
            if rel:
                x2, y2, x, y = cx + x2, cy + y2, cx + x, cy + y
            rx, ry = prev_ctrl if prev_ctrl and prev_cmd in "CcSs" else (cx, cy)
            x1, y1 = 2 * cx - rx, 2 * cy - ry
            xs += [x1, x2, x]
            ys += [y1, y2, y]
            cx, cy = x, y
            prev_ctrl = (x2, y2)
        elif cmd in "Qq":
            x1, y1, x, y = nums(4)
            if rel:
                x1, y1, x, y = cx + x1, cy + y1, cx + x, cy + y
            xs += [x1, x]
            ys += [y1, y]
            cx, cy = x, y
            prev_ctrl = (x1, y1)
        elif cmd in "Tt":
            x, y = nums(2)
            if rel:
                x, y = cx + x, cy + y
            rx, ry = prev_ctrl if prev_ctrl and prev_cmd in "QqTt" else (cx, cy)
            x1, y1 = 2 * cx - rx, 2 * cy - ry
            xs += [x1, x]
            ys += [y1, y]
            cx, cy = x, y
            prev_ctrl = (x1, y1)
        elif cmd in "Aa":
            rx, ry, rot, laf, sf, x, y = nums(7)
            if laf not in (0.0, 1.0) or sf not in (0.0, 1.0):
                raise ValueError("未验证：弧线标志与坐标紧贴书写，无法确定读法")
            ex, ey = (cx + x, cy + y) if rel else (x, y)
            ax, ay = _arc_bounds(cx, cy, rx, ry, rot, laf, sf, ex, ey)
            xs += ax
            ys += ay
            cx, cy = ex, ey
            prev_ctrl = None
        elif cmd in "Zz":
            cx, cy = sx, sy
            prev_ctrl = None
        else:
            raise ValueError("未验证：path d 含未知命令 %s" % cmd)
        xs.append(cx)
        ys.append(cy)
    return xs, ys


def check_shape_bounds(root, size):
    """核对所有可见形状是否落在画布内（含描边外扩）。

    支持 rect/circle/ellipse/line/polyline/polygon/path；曲线用控制点凸包、
    圆弧用整椭圆外框作为保守上界。带 transform 或位于 defs 的形状不猜坐标，
    记为未验证警告。返回 (错误列表, 警告列表, 已检查数量)。
    """
    w, h = size
    errors, warnings = [], []
    parents = _parents(root)
    checked = 0

    def stroke_margin(node):
        style = dict(parse_style(node.get("style", "")))
        stroke = style.get("stroke", node.get("stroke", "none"))
        if str(stroke).strip() in ("", "none"):
            return 0.0
        raw = style.get("stroke-width", node.get("stroke-width", "1"))
        return max(_num(node, "stroke-width", str(raw)), 0.0) / 2.0

    def points_of(node):
        raw = node.get("points", "").strip()
        parts = re.split(r"[\s,]+", raw)
        if len(parts) < 4 or len(parts) % 2:
            raise ValueError("未验证：points 至少需要两个 (x,y) 点")
        try:
            pts = [(float(parts[k]), float(parts[k + 1])) for k in range(0, len(parts), 2)]
        except ValueError:
            raise ValueError("未验证：points 含非数字坐标")
        if not all(math.isfinite(v) for pt in pts for v in pt):
            raise ValueError("未验证：points 坐标必须有限")
        return pts

    def box_of(node):
        tag = localname(node.tag)
        if tag in ("rect", "circle", "ellipse"):
            # 零面积图形按 SVG 规范不渲染，直接跳过。
            if tag == "rect":
                if _num(node, "width") <= 0 or _num(node, "height") <= 0:
                    return None
            elif tag == "circle":
                if _num(node, "r") <= 0:
                    return None
            else:
                if _num(node, "rx") <= 0 or _num(node, "ry") <= 0:
                    return None
            return _shape_bounds(node, root, parents)
        if tag == "line":
            pts = [( _num(node, "x1"), _num(node, "y1")), (_num(node, "x2"), _num(node, "y2"))]
            return (min(p[0] for p in pts), min(p[1] for p in pts),
                    max(p[0] for p in pts), max(p[1] for p in pts))
        if tag in ("polyline", "polygon"):
            pts = points_of(node)
            return (min(p[0] for p in pts), min(p[1] for p in pts),
                    max(p[0] for p in pts), max(p[1] for p in pts))
        xs, ys = _path_bounds(node.get("d", ""))
        if not xs:
            raise ValueError("未验证：path d 为空")
        return (min(xs), min(ys), max(xs), max(ys))

    def walk(node, in_defs, transformed):
        nonlocal checked
        tag = localname(node.tag)
        if tag == "defs":
            in_defs = True
        own_transform = "transform" in node.attrib
        if tag in SHAPE_TAGS and not in_defs and _hidden_reason(node, parents) is None:
            ident = node.get("id", "(无 id)")
            try:
                if transformed or own_transform:
                    raise ValueError("元素或祖先有 transform")
                box = box_of(node)
                if box is None:
                    return
                checked += 1
                m = stroke_margin(node)
                x0, y0, x1, y1 = box[0] - m, box[1] - m, box[2] + m, box[3] + m
                if (x0 < -OVERFLOW_TOL or y0 < -OVERFLOW_TOL
                        or x1 > w + OVERFLOW_TOL or y1 > h + OVERFLOW_TOL):
                    errors.append(
                        "形状 %s 超出画布：外框=(%.1f,%.1f,%.1f,%.1f)，画布=%d×%d"
                        % (ident, x0, y0, x1, y1, w, h))
            except ValueError as exc:
                if "transform" in str(exc):
                    warnings.append("未验证：形状 %s %s，未检查画布边界" % (ident, exc))
                else:
                    errors.append("形状 %s：%s" % (ident, exc))
        for child in node:
            if isinstance(child.tag, str):
                walk(child, in_defs, transformed or own_transform)

    walk(root, False, False)
    return errors, warnings, checked


def check_panels(rows, root):
    """核对显式绑定 panel_id 的元素是否真的落在该面板矩形内。"""
    bindings = [r for r in rows if 'panel_id' in r]
    if not bindings:
        return 0
    nodes = {n.get('id'): n for n in root.iter() if n.get('id')}
    parents = _parents(root)

    errors = []
    for row in bindings:
        ident, panel = row['id'], row['panel_id']
        try:
            if not isinstance(panel, str) or panel not in nodes or panel == ident:
                raise ValueError('panel_id 必须引用另一现有面板矩形')
            b = _shape_bounds(nodes[ident], root, parents, 'bar' in row and float(row['value']) == 0)
            p = _shape_bounds(nodes[panel], root, parents)
            if not (p[0] <= b[0] and p[1] <= b[1] and b[2] <= p[2] and b[3] <= p[3]):
                raise ValueError('越界：元素 %s，面板 %s' % (b, p))
        except ValueError as exc:
            errors.append('%s -> %s: %s' % (ident, panel, exc))
    if errors:
        raise ValueError('；'.join(errors))
    return len(bindings)


def _polygon_points(node):
    """解析 polygon 的点列，返回浮点坐标。"""
    raw = node.get('points', '').strip()
    parts = re.split(r'[\s,]+', raw)
    if len(parts) < 6 or len(parts) % 2:
        raise ValueError('未验证：arrow polygon 至少需要三个 (x,y) 点')
    try:
        points = [(float(parts[i]), float(parts[i + 1])) for i in range(0, len(parts), 2)]
    except ValueError:
        raise ValueError('未验证：arrow polygon 含非数字坐标')
    if not all(math.isfinite(v) for point in points for v in point):
        raise ValueError('未验证：arrow polygon 坐标必须有限')
    return points


def _arrow_tip(points):
    """从三角形 polygon 找尖端（离其余两点中点最远的顶点）。"""
    if len(points) != 3:
        raise ValueError('未验证：arrow head 目前只支持三角形 polygon')
    (x1, y1), (x2, y2), (x3, y3) = points
    if abs((x2 - x1) * (y3 - y1) - (x3 - x1) * (y2 - y1)) < 1e-3:
        raise ValueError('未验证：arrow head 三点共线（退化三角形）')
    candidates = []
    for i, tip in enumerate(points):
        base = [points[j] for j in range(3) if j != i]
        midpoint = ((base[0][0] + base[1][0]) / 2, (base[0][1] + base[1][1]) / 2)
        candidates.append((math.dist(tip, midpoint), tip, midpoint))
    candidates.sort(key=lambda item: item[0], reverse=True)
    if candidates[0][0] - candidates[1][0] < 1e-6:
        raise ValueError('未验证：arrow head 尖端不唯一')
    _, tip, base = candidates[0]
    return tip, base


def check_arrows(rows, root):
    """核对显式绑定的线段终点、箭头尖端与语义目标是否同向。

    只接受三角形 polygon 箭头头，受支持边界之外明确报未验证。
    """
    bindings = [r for r in rows if any(k in r for k in ('target_id','arrow_head_id','source_id'))]
    links, owners = {}, {}
    for r in bindings:
        edge, head = r['id'], r.get('arrow_head_id')
        link = (r.get('source_id'), r.get('target_id'), head)
        if links.setdefault(edge, link) != link or (head and owners.setdefault(head, edge) != edge):
            raise ValueError('同一连线或箭头存在冲突绑定：%s' % edge)
    if any('target_id' not in r for r in bindings):
        raise ValueError('箭头缺少 target_id')
    if not bindings:
        return 0
    nodes = {n.get('id'): n for n in root.iter() if n.get('id')}
    parents = _parents(root)

    errors = []
    for row in bindings:
        ident, target = row['id'], row['target_id']
        try:
            if not isinstance(target, str) or target not in nodes or target == ident:
                raise ValueError('target_id 必须引用另一现有元素')
            node = nodes[ident]
            if localname(node.tag) != 'line':
                raise ValueError('未验证：只支持 line 的端点判定')
            _require_plain(node, root, parents)
            if _hidden_reason(node, parents):
                raise ValueError('未验证：关联线不可见')
            if _hidden_reason(nodes[target], parents):
                raise ValueError('未验证：关联目标不可见')
            sx, sy = _num(node, 'x1'), _num(node, 'y1')
            ex, ey = _num(node, 'x2'), _num(node, 'y2')
            target_box = _shape_bounds(nodes[target], root, parents)
            if not all(map(math.isfinite, (sx, sy, ex, ey))) or (sx, sy) == (ex, ey):
                raise ValueError('连线坐标无效或长度为零')
            if 'source_id' in row:
                origin = nodes.get(row['source_id'])
                if origin is None or origin is nodes[target] or _hidden_reason(origin, parents):
                    raise ValueError('来源实体不存在、不可见或与目标相同')
                box = _shape_bounds(origin, root, parents)
                if _point_to_box_distance(sx, sy, box) > ARROW_TOL or min(sx-box[0],box[2]-sx,sy-box[1],box[3]-sy) > ARROW_TOL:
                    raise ValueError('连线起点偏离来源实体边界')
            endpoint_dist = _point_to_box_distance(ex, ey, target_box)
            if 'arrow_head_id' not in row and endpoint_dist > ARROW_TOL:
                raise ValueError(
                    '线端点 (%.1f, %.1f) 距目标外框 %.1f，超过容差 %.1f；'
                    '连线坐标可能未更新' % (ex, ey, endpoint_dist, ARROW_TOL)
                )
            if 'arrow_head_id' not in row:
                continue
            head_id = row['arrow_head_id']
            if not isinstance(head_id, str) or head_id not in nodes:
                raise ValueError('target_id 检查还必须提供有效 arrow_head_id')
            head = nodes[head_id]
            if localname(head.tag) != 'polygon':
                raise ValueError('未验证：arrow_head_id 必须指向 polygon')
            style = dict(parse_style(head.get("style", "")))
            head_fill = style.get("fill", head.get("fill", ""))
            _require_plain(head, root, parents)
            if _hidden_reason(head, parents) or float(style.get('fill-opacity', head.get('fill-opacity','1'))) <= 0:
                raise ValueError('箭头不可见或无填充')
            if str(head_fill).strip() in ("", "none"):
                raise ValueError('未验证：arrow head 空心（无实色填充）')
            head_points = _polygon_points(head)
            tip, base = _arrow_tip(head_points)
            tx = (target_box[0] + target_box[2]) / 2
            ty = (target_box[1] + target_box[3]) / 2
            arrow_vec = (tip[0] - base[0], tip[1] - base[1])
            target_vec = (tx - sx, ty - sy)
            dot = arrow_vec[0] * target_vec[0] + arrow_vec[1] * target_vec[1]
            head_span = math.dist(*[point for point in head_points if point != tip])
            arrow_len = math.hypot(*arrow_vec)
            alignment = arrow_vec[0]*(ex-sx) + arrow_vec[1]*(ey-sy)
            if dot <= 0 or alignment < math.cos(math.radians(10))*arrow_len*math.hypot(ex-sx,ey-sy):
                raise ValueError('箭头方向与连线或目标不一致')
            tip_projection = (tip[0] - sx) * arrow_vec[0] + (tip[1] - sy) * arrow_vec[1]
            target_projection = (tx - sx) * arrow_vec[0] + (ty - sy) * arrow_vec[1]
            if target_projection <= tip_projection:
                raise ValueError('箭头已越过目标中心或正背离目标')
            if _point_to_box_distance(*tip, target_box) > ARROW_TOL:
                raise ValueError('箭头尖端到目标超过容差')
            # 从尖端向前投射，避免仅凭外接框距离放过擦边或掠过目标的箭头。
            dx, dy = (v / arrow_len for v in arrow_vec)
            if localname(nodes[target].tag) == 'rect':
                low, high = -1.0, ARROW_TOL
                for pos, velocity, lo, hi in zip(tip, (dx,dy), target_box[:2], target_box[2:]):
                    if abs(velocity) < 1e-9:
                        if not lo <= pos <= hi:
                            raise ValueError('箭头方向未命中目标')
                    else:
                        a,b = sorted(((lo-pos)/velocity,(hi-pos)/velocity))
                        low, high = max(low,a), min(high,b)
                if low > high or min(tip[0]-target_box[0],target_box[2]-tip[0],tip[1]-target_box[1],target_box[3]-tip[1]) > 1:
                    raise ValueError('箭头尖端未接触目标边界')
            else:
                rx, ry = tx-target_box[0], ty-target_box[1]
                x,y = (tip[0]-tx)/rx,(tip[1]-ty)/ry
                u,v = dx/rx,dy/ry
                a,b,c = u*u+v*v,x*u+y*v,x*x+y*y-1
                disc = b*b-a*c
                if disc < 0 or not -1 <= (-b-math.sqrt(disc))/a <= ARROW_TOL:
                    raise ValueError('箭头尖端未命中目标曲面')
            if arrow_len > max(ARROW_TOL * 2, head_span * 3):
                raise ValueError('箭头头部长度异常，无法验证与目标的连接')
            if math.dist((ex, ey), base) > max(2.0, head_span * 0.15):
                raise ValueError('线段终点未连接箭头底边附近')
        except ValueError as exc:
            errors.append('%s -> %s: %s' % (ident, target, exc))
    if errors:
        raise ValueError('；'.join(errors))
    return len(bindings)


def _parse_hex_color(value):
    """解析 #rgb / #rrggbb；其他写法返回 None 交给调用方报未验证。"""
    m = re.fullmatch(r'#([0-9a-fA-F]{3}|[0-9a-fA-F]{6})', value.strip())
    if not m:
        return None
    digits = m.group(1)
    if len(digits) == 3:
        digits = ''.join(ch * 2 for ch in digits)
    return tuple(int(digits[i:i + 2], 16) for i in (0, 2, 4))


def _relative_luminance(rgb):
    """WCAG 相对亮度，用于判断灰度下是否可分辨。"""
    def ch(v):
        v = v / 255.0
        return v / 12.92 if v <= 0.03928 else ((v + 0.055) / 1.055) ** 2.4
    return 0.2126 * ch(rgb[0]) + 0.7152 * ch(rgb[1]) + 0.0722 * ch(rgb[2])


# Machado 等 2009 的色觉模拟矩阵（线性 RGB 域），用于判断数据色在色盲下是否仍可分辨
CVD_MATRICES = {
    "protanopia": ((0.152286, 1.052583, -0.204868),
                   (0.114503, 0.786281, 0.099216),
                   (-0.003882, -0.048116, 1.051998)),
    "deuteranopia": ((0.367322, 0.860646, -0.227968),
                     (0.280085, 0.672501, 0.047413),
                     (-0.011820, 0.042940, 0.968881)),
    "tritanopia": ((1.255528, -0.076749, -0.178779),
                   (-0.078411, 0.930809, 0.147602),
                   (0.004733, 0.691367, 0.303900)),
}
CVD_NAMES = {"protanopia": "红色盲（protanopia）",
             "deuteranopia": "绿色盲（deuteranopia）",
             "tritanopia": "蓝色盲（tritanopia）"}


def _cvd_simulate(rgb, kind):
    """按 Machado 矩阵把 sRGB 色模拟为对应色觉下的观感色。"""
    def linearize(v):
        v = v / 255.0
        return v / 12.92 if v <= 0.04045 else ((v + 0.055) / 1.055) ** 2.4
    r, g, b = (linearize(c) for c in rgb)
    out = []
    for row in CVD_MATRICES[kind]:
        lin = row[0] * r + row[1] * g + row[2] * b
        out.append(round(max(0.0, min(1.0, lin)) * 255))
    return tuple(out)


def check_grayscale(rows, root):
    """核对数据编码色在灰度和常见色觉缺陷下是否仍可分辨。

    只检查显式标注 encoding_role 为 data 的元素；返回 (检查对数, 警告列表)。
    灰度与色觉模拟都只是警告——颜色之外保留形状或直标即可接受。
    """
    marked = [r for r in rows if r.get('encoding_role') == 'data']
    if len(marked) < 2:
        return 0, []
    nodes = {n.get('id'): n for n in root.iter() if n.get('id')}
    entries = []
    unverified = []
    for row in marked:
        ident = row['id']
        node = nodes.get(ident)
        if node is None:
            continue
        raw = node.get('fill')
        if raw is None:
            for prop, val in parse_style(node.get('style', '')):
                if prop == 'fill':
                    raw = val
                    break
        if raw is None or raw.strip().lower() == 'none':
            raise ValueError('%s 标记为数据编码，但无实色 fill，灰度可辨性无法核验' % ident)
            continue
        rgb = _parse_hex_color(raw)
        if rgb is None:
            raise ValueError('%s 的填充色 %r 不是 #rgb/#rrggbb，灰度可辨性无法核验'
                             % (ident, raw))
        entries.append((ident, raw.strip(), _relative_luminance(rgb), rgb))

    warnings = list(unverified)
    # 按颜色归并：同一系列会同时出现在条形和图例色块上，同色之间无需比较。
    # 只有"不同颜色"之间才需要判断灰度/色觉缺陷下能否分辨。
    by_color = {}
    for ident, raw, lum, rgb in entries:
        key = raw.lower()
        if key not in by_color:
            by_color[key] = {"ids": [], "lum": lum, "rgb": rgb}
        by_color[key]["ids"].append(ident)
    distinct = sorted(by_color.items())

    pairs = 0
    for i in range(len(distinct)):
        for j in range(i + 1, len(distinct)):
            pairs += 1
            (hex_a, info_a), (hex_b, info_b) = distinct[i], distinct[j]
            delta = abs(info_a["lum"] - info_b["lum"])
            if delta < GRAY_MIN_DELTA:
                warnings.append(
                    '灰度不可分辨：%s(%s) 与 %s(%s) 相对亮度差 %.3f 小于 %.2f，'
                    '黑白打印时两者几乎相同；请改用亮度差更大的配色，'
                    '或额外用形状、纹理、直标区分'
                    % ("/".join(info_a["ids"][:3]), hex_a,
                       "/".join(info_b["ids"][:3]), hex_b, delta, GRAY_MIN_DELTA)
                )
            for kind, name in CVD_NAMES.items():
                lum_a = _relative_luminance(_cvd_simulate(info_a["rgb"], kind))
                lum_b = _relative_luminance(_cvd_simulate(info_b["rgb"], kind))
                if abs(lum_a - lum_b) < GRAY_MIN_DELTA:
                    warnings.append(
                        '色觉模拟不可分辨：%s(%s) 与 %s(%s) 在 %s 下亮度差 %.3f 小于 %.2f；'
                        '请改用蓝橙等对色觉缺陷友好的配色，或额外用形状、纹理、直标区分'
                        % ("/".join(info_a["ids"][:3]), hex_a,
                           "/".join(info_b["ids"][:3]), hex_b, name,
                           abs(lum_a - lum_b), GRAY_MIN_DELTA)
                    )
    return pairs, warnings


def check_evidence(path, ids):
    """证据清单：每条都要有 id、source、locator，且 id 能在图里找到、source 文件存在。"""
    obj = json.loads(path.read_text(encoding="utf-8-sig"))
    rows = obj.get("elements") if isinstance(obj, dict) else None
    if not isinstance(rows, list) or not rows:
        raise ValueError("evidence.json 需要非空的 elements 数组")
    for i, row in enumerate(rows):
        if not isinstance(row, dict):
            raise ValueError("elements[%d] 不是对象" % i)
        for key in ("id", "source", "locator"):
            v = row.get(key)
            if not isinstance(v, str) or not v.strip():
                raise ValueError("elements[%d].%s 缺失或为空" % (i, key))
        if row["id"] not in ids:
            raise ValueError("elements[%d].id=%s 在图稿中找不到对应元素" % (i, row["id"]))
        src = row["source"]
        if re.match(r"^[a-zA-Z][\w+.-]*://", src) or src.replace("\\", "/").startswith("//"):
            raise ValueError("elements[%d].source 必须是本地文件：%s" % (i, src))
        if not (path.parent / src).is_file():
            raise ValueError("elements[%d].source 指向的文件不存在：%s" % (i, src))
    return rows, obj


def check_bindings(path, rows, obj, root, report):
    nodes = {n.get('id'): n for n in root.iter() if n.get('id')}
    parents = _parents(root)
    required = obj.get('required_ids', [])
    if not isinstance(required, list) or not all(isinstance(i, str) for i in required):
        raise ValueError('required_ids 应为图元名称列表')
    missing = set(required) - {r['id'] for r in rows}
    if missing:
        raise ValueError(f'缺少指定图元或证据 {sorted(missing)}')
    report['required_count'] = len(required)
    report['source_sha256'] = {}
    checks = Counter()
    tables = {}

    def fill(n):
        color = dict(parse_style(n.get('style', ''))).get('fill', n.get('fill', ''))
        return _parse_hex_color(color)

    # 共用零轴一致性：绑定到同一轴的柱形必须使用同一比例尺，且 zero_y 与轴线的 y 一致。
    axis_scales = {}
    for row in rows:
        if isinstance(row.get('bar'), dict) and 'axis_id' in row['bar']:
            key = row['bar']['axis_id']
            axis_scales.setdefault(key, []).append((row['id'], float(row['bar']['scale'])))
    for key, items in axis_scales.items():
        scales = [s for _, s in items]
        if max(scales) - min(scales) > 1e-6:
            raise ValueError('轴比例不一致：轴 %s 上 %s 使用不同 scale %s'
                             % (key, [i for i, _ in items], sorted(set(scales))))

    for row in rows:
        ident, src = row['id'], row['source']
        node = nodes[ident]
        source = path.parent / src
        hidden = _hidden_reason(node, parents)
        if hidden is not None:
            raise ValueError('不可见：%s（%s），证据绑定的图元必须在导出件中可见' % (ident, hidden))
        if src not in report['source_sha256']:
            with source.open('rb') as f:
                digest = hashlib.sha256()
                for chunk in iter(lambda: f.read(1048576), b''):
                    digest.update(chunk)
            report['source_sha256'][src] = digest.hexdigest()
        value = str(row.get('value', '')).strip()
        if 'csv_cell' in row:
            cell = row['csv_cell']
            where, col = cell['where'], cell['column']
            if not isinstance(where, dict) or not where or not all(isinstance(v, str) for v in where.values()):
                raise ValueError(f'{ident} 需要非空字符串筛选条件')
            if src not in tables:
                with source.open(encoding='utf-8-sig', newline='') as f:
                    try:
                        reader = csv.DictReader(f, strict=True)
                        names = reader.fieldnames or []
                        if len(names) != len(set(names)) or '' in names:
                            raise ValueError(f'{src} 表头不唯一或为空')
                        tables[src] = names, list(reader)
                    except csv.Error as exc:
                        raise ValueError(f'{src} CSV 格式错误：{exc}') from exc
            names, records = tables[src]
            if col not in names or not set(where).issubset(names):
                raise ValueError(f'{ident} 缺少指定列')
            hits = [r for r in records if all(r[k] == v for k, v in where.items())]
            if len(hits) != 1 or None in hits[0]:
                raise ValueError(f'{ident} 无法唯一定位有效数据行')
            raw = (hits[0][col] or '').strip()
            if raw.lower() in ('', 'na', 'n/a', 'nan', 'null'):
                raise ValueError(f'{ident} 缺测，不得填值')
            try:
                numeric = float(raw)
            except ValueError:
                numeric = None
            if numeric is not None and math.isfinite(numeric) and numeric == 0.0 and raw.startswith('-'):
                raise ValueError(f'{ident} 原始 CSV 值是负零，需先核查来源数据')
            if raw != value:
                raise ValueError(f'{ident} 原值 {raw} 与证据 {value} 不同')
            if 'series_column' in row:
                series = hits[0][row['series_column']]
                unit = row.get('unit','')
                for field, expected in [('series_id',series),('legend_label_id',series),('unit_id',col+(' / '+unit if unit else ''))]:
                    text_node = nodes.get(row.get(field))
                    if text_node is None or localname(text_node.tag)!='text' or _hidden_reason(text_node,parents) or ''.join(text_node.itertext()) != expected:
                        raise ValueError(f'{ident} 系列、图例或单位不符：{field}')
                checks['series'] += 1
            checks['csv_cell'] += 1
        if 'label_id' in row or ('csv_cell' in row and localname(node.tag) == 'text'):
            label = nodes.get(row.get('label_id', ident))
            if label is None or localname(label.tag) != 'text' or not value or _normalize(''.join(label.itertext())) != _normalize(value + row.get('unit', '')):
                raise ValueError(f'{ident} 标签与原值或单位不一致')
            checks['label'] += 1
        if 'legend_id' in row:
            key = nodes.get(row['legend_id'])
            node_fill, key_fill = fill(node), fill(key) if key is not None else None
            if key is None or key is node or node_fill is None or key_fill is None or tuple(node_fill) != tuple(key_fill):
                raise ValueError(f'{ident} 图例引用或填色不匹配')
            checks['legend'] += 1
        if 'bar' in row:
            zero, scale = (float(row['bar'][k]) for k in ('zero_y','scale'))
            end = zero - float(value)*scale
            _require_plain(node, root, parents)
            y, h = _num(node, 'y'), _num(node, 'height')
            if (localname(node.tag) != 'rect' or not all(map(math.isfinite, (zero,scale,end,y,h)))
                    or scale <= 0 or h < 0 or abs(y-min(zero,end)) > .11 or abs(y+h-max(zero,end)) > .11):
                raise ValueError(f'{ident} 柱形位置、方向或高度与映射不符')
            checks['bar'] += 1
            if 'axis_id' in row['bar']:
                axis_id = row['bar']['axis_id']
                if not isinstance(axis_id, str) or axis_id not in nodes or axis_id == ident:
                    raise ValueError(f'{ident} axis_id 必须引用另一现有元素')
                axis = nodes[axis_id]
                _require_plain(axis, root, parents)
                if localname(axis.tag) != 'line':
                    raise ValueError(f'{ident} 轴 {axis_id} 必须是水平 <line>')
                ax1, ay1, ax2, ay2 = (_num(axis, k) for k in ('x1', 'y1', 'x2', 'y2'))
                if abs(ax1 - ax2) <= 0.11 and abs(ay1 - ay2) <= 0.11:
                    raise ValueError(f'{ident} 轴 {axis_id} 是退化点，必须是水平或竖直线段')
                if abs(ax1 - ax2) > 0.11 and abs(ay1 - ay2) > 0.11:
                    raise ValueError(f'{ident} 轴 {axis_id} 必须是水平或竖直线段')
                if abs(ay1 - ay2) <= 0.11:
                    # 水平轴即共用零轴：zero_y 必须落在轴线上。
                    if abs(zero - ay1) > 0.11:
                        raise ValueError(f'{ident} 轴冲突：zero_y {zero} 与轴 {axis_id} 的 y {ay1:.1f} 不一致')
                # 竖直轴视为独立第二轴，不强制 zero_y 一致。
                checks['axis'] += 1
    axes = {r['bar']['axis_id']: r['bar'] for r in rows if 'axis_id' in r.get('bar', {})}
    for tick in obj.get('axis_ticks', []):
        axis = axes[tick['axis_id']]
        label = nodes[tick['id']]
        _require_plain(label, root, parents)
        expected = float(axis['zero_y']) - tick['value']*float(axis['scale']) + tick['baseline_offset']
        if (localname(label.tag) != 'text' or _hidden_reason(label,parents)
                or ''.join(label.itertext()) != format(tick['value'], '.5g')
                or abs(_num(label,'y')-expected) > .11):
            raise ValueError('刻度值或位置与比例尺不符：'+tick['id'])
        checks['ticks'] += 1
    report['mapping_checks'] = dict(checks)
    if not checks['csv_cell'] and any(r['source'].lower().endswith('.csv') for r in rows):
        report['warnings'].append('未绑定 CSV 原值，需另行逐行核对')


def check_edit(record, folder, drawing, report):
    original = record['original_file']
    if original.replace('\\', '/').startswith('//') or '://' in original:
        raise ValueError('原图必须是本地文件')
    before = (folder / original).read_bytes()
    if hashlib.sha256(before).hexdigest() != record['original_sha256']:
        raise ValueError('原图哈希不符')
    declared = record['changed_ids']
    if not isinstance(declared, list) or not declared or not all(isinstance(v,str) and v for v in declared):
        raise ValueError('需要声明变更范围')
    # 逐节点比较自身属性和文本，避免把后代的修改误计入父分组。
    old, new = list(ET.fromstring(before).iter()), list(ET.fromstring(drawing).iter())
    def structure(items):
        return [(n.tag,n.get('id'),len(n)) for n in items]
    if structure(old) != structure(new):
        raise ValueError('变更范围超出定点编辑，节点增删、层级或顺序变化')
    changed = set()
    for a,b in zip(old,new):
        if a.attrib != b.attrib or (a.text or '').strip() != (b.text or '').strip() or (a.tail or '').strip() != (b.tail or '').strip():
            changed.add(a.get('id'))
    if changed != set(declared):
        raise ValueError(f'变更范围不一致，实际 {changed}，声明 {declared}')
    if isinstance(record.get('allowed_fields'), dict):
        changed_fields = {}
        for a, b in zip(old, new):
            fields = {k for k in set(a.attrib) | set(b.attrib)
                      if a.attrib.get(k) != b.attrib.get(k)}
            if (a.text or '').strip() != (b.text or '').strip():
                fields.add('text')
            ident = a.get('id')
            if fields and ident:
                changed_fields[ident] = fields
        for ident, fields in changed_fields.items():
            allowed = set(record['allowed_fields'].get(ident) or [])
            extra = fields - allowed
            if extra:
                raise ValueError('越权修改字段：%s 修改了未授权属性 %s'
                                 % (ident, sorted(extra)))
    report['edit'] = {'original_sha256':record['original_sha256'], 'changed_ids':sorted(changed)}
    regions = record.get('allowed_regions')
    if regions is None:
        report.setdefault('warnings', []).append('未提供 allowed_regions，未核验未改区域像素')
        return
    import pymupdf
    from PIL import Image, ImageChops
    size = check_canvas(ET.fromstring(drawing))
    if check_canvas(ET.fromstring(before)) != size or not isinstance(regions, list) or not regions:
        raise ValueError('原图与新图画布不一致或编辑区域无效')
    collect(ET.fromstring(before))
    def render(data):
        with pymupdf.open(stream=data, filetype='svg') as doc:
            pix = doc[0].get_pixmap(alpha=False)
            if (pix.width, pix.height) != size:
                raise ValueError('编辑像素与画布尺寸不符')
            return Image.frombytes('RGB', size, pix.samples)
    delta = ImageChops.difference(render(before), render(drawing))
    mask = Image.new('1', size, 1)
    for box in regions:
        if not isinstance(box,list) or len(box)!=4 or not all(type(v) is int for v in box) or not (0 <= box[0] < box[2] <= size[0] and 0 <= box[1] < box[3] <= size[1]):
            raise ValueError('编辑区域必须是画布内整数 [左,上,右,下]')
        mask.paste(0, tuple(box))
        delta.paste((0,0,0), tuple(box))
    if not mask.getbbox():
        raise ValueError('编辑区域覆盖整页，无法核验未改区域')
    bounds = delta.getbbox()
    report['edit'].update(allowed_regions=regions, outside_diff_bbox=bounds, pixel_verified=bounds is None)
    if bounds:
        raise ValueError('编辑区域外像素变化：%s' % (bounds,))


def _normalize(s):
    """去掉所有空白，用于比对 SVG 文本与 PDF 提取文本。"""
    return re.sub(r"\s+", "", s)


def _contrast(c1, c2):
    """WCAG 相对亮度对比度。"""
    def lum(c):
        def ch(v):
            v = v / 255.0
            return v / 12.92 if v <= 0.03928 else ((v + 0.055) / 1.055) ** 2.4
        return 0.2126 * ch(c[0]) + 0.7152 * ch(c[1]) + 0.0722 * ch(c[2])
    a, b = lum(c1), lum(c2)
    hi, lo = max(a, b), min(a, b)
    return (hi + 0.05) / (lo + 0.05)


def _median_color(pix, bbox):
    """在给定包围盒内取背景主色（按通道取中位数）。"""
    x0, y0, x1, y1 = (int(round(v)) for v in bbox)
    x0, y0 = max(0, x0), max(0, y0)
    x1, y1 = min(pix.width, x1), min(pix.height, y1)
    if x1 <= x0 or y1 <= y0:
        return None
    n = pix.n
    samples = pix.samples_mv
    chans = [[], [], []]
    for y in range(y0, y1):
        base = y * pix.width * n
        for x in range(x0, x1):
            i = base + x * n
            for c in range(3):
                chans[c].append(samples[i + c])
    if not chans[0]:
        return None
    return tuple(sorted(ch)[len(ch) // 2] for ch in chans)


def check_render(pdf_path, png_path, size, texts, families, report):
    """对导出件做确定性检查：文字保真、越界、叠字、字体替换、对比度。"""
    import pymupdf

    w, h = size
    errors = []
    warnings = []

    with pymupdf.open(str(pdf_path)) as doc:
        if len(doc) != 1:
            errors.append("PDF 页数为 %d，期望 1" % len(doc))
            return errors, warnings
        page = doc[0]
        rect = page.rect
        report["pdf_points"] = [round(rect.width, 3), round(rect.height, 3)]
        if abs(rect.width - w) > 0.5 or abs(rect.height - h) > 0.5:
            errors.append("PDF 页面尺寸 %.1f×%.1f 与画布 %d×%d 不符"
                          % (rect.width, rect.height, w, h))

        # 1) 文字保真：SVG 里的每个文本都必须在 PDF 里能提取到
        pdf_norm = _normalize(page.get_text("text"))
        missing = [t for _, t in texts if _normalize(t) and _normalize(t) not in pdf_norm]
        if missing:
            errors.append("以下文字未出现在导出件中（可能被截断、缺字或字体缺失）：%s"
                          % "；".join(repr(m)[:60] for m in missing[:5]))

        # 2) 提取文字片段，做越界、字号、叠字检查
        spans = []
        for block in page.get_text("dict")["blocks"]:
            for line in block.get("lines", []):
                for span in line.get("spans", []):
                    if span.get("text", "").strip():
                        spans.append(span)
        report["pdf_text_spans"] = len(spans)

        for sp in spans:
            x0, y0, x1, y1 = sp["bbox"]
            if (x0 < -OVERFLOW_TOL or y0 < -OVERFLOW_TOL
                    or x1 > w + OVERFLOW_TOL or y1 > h + OVERFLOW_TOL):
                errors.append("文字 %r 超出画布：bbox=(%.1f,%.1f,%.1f,%.1f)，画布=%d×%d"
                              % (sp["text"][:30], x0, y0, x1, y1, w, h))
            if sp["size"] < MIN_FONT_SIZE - 0.01:
                errors.append("导出件中文字 %r 实际字号 %.2f 小于下限 %.1f"
                              % (sp["text"][:30], sp["size"], MIN_FONT_SIZE))

        for i in range(len(spans)):
            for j in range(i + 1, len(spans)):
                a, b = spans[i]["bbox"], spans[j]["bbox"]
                ix = min(a[2], b[2]) - max(a[0], b[0])
                iy = min(a[3], b[3]) - max(a[1], b[1])
                if ix <= 0 or iy <= 0:
                    continue
                inter = ix * iy
                area_a = (a[2] - a[0]) * (a[3] - a[1])
                area_b = (b[2] - b[0]) * (b[3] - b[1])
                smaller = min(area_a, area_b)
                if smaller > 0 and inter / smaller > OVERLAP_RATIO:
                    errors.append("文字重叠：%r 与 %r 交叠 %.0f%%"
                                  % (spans[i]["text"][:20], spans[j]["text"][:20],
                                     100 * inter / smaller))

        # 3) 字体替换：请求的具体字体是否真的出现在导出件里。
        # 具体字体名缺失意味着排版宽度不可控，属于必须处置的异常；
        # 通用字体族（sans-serif 等）由渲染器选择，不算缺失。
        pdf_fonts = {f[3].lower() for f in page.get_fonts(full=True)}
        report["pdf_fonts"] = sorted({f[3] for f in page.get_fonts(full=True)})
        for fam in families:
            for name in [x.strip().strip("'\"").lower() for x in fam.split(",")]:
                if not name or name in GENERIC_FONTS:
                    continue
                if not any(name in pf for pf in pdf_fonts):
                    errors.append(
                        "字体缺失：请求的字体 %r 未出现在导出件中（实际字体：%s）。"
                        "排版宽度与源图不一致，请改用通用字体族（sans-serif/serif/monospace）"
                        "或改用已确认可用的字体" % (name, report["pdf_fonts"])
                    )

        # 4) 对比度：把文字从源图里去掉渲染成背景，再和文字颜色比。
        # 这里只用标准库，避免 lxml 缺失时整段检查失效。
        bg_pix = None
        try:
            import xml.etree.ElementTree as ET
            ET.register_namespace("", SVG_NS)
            bg_root = ET.fromstring(Path(report["_svg_path"]).read_bytes())
            for parent in bg_root.iter():
                for child in list(parent):
                    if localname(child.tag) == "text":
                        parent.remove(child)
            bg_data = ET.tostring(bg_root, encoding="utf-8")
            with pymupdf.open(stream=bg_data, filetype="svg") as bgdoc:
                bg_pix = bgdoc[0].get_pixmap(alpha=False)
        except Exception as exc:  # noqa: BLE001
            warnings.append("对比度检查未执行：%s" % exc)

        if bg_pix is not None:
            hard, weak = [], []
            contrast_rows = []
            for sp in spans:
                color = sp.get("color", 0)
                fg = ((color >> 16) & 255, (color >> 8) & 255, color & 255)
                bg = _median_color(bg_pix, sp["bbox"])
                if bg is None:
                    continue
                ratio = _contrast(fg, bg)
                contrast_rows.append({"text": sp["text"][:80], "font_size": round(sp["size"], 2),
                                      "foreground_rgb": list(fg), "background_rgb": list(bg),
                                      "ratio": round(ratio, 3)})
                need = CONTRAST_HARD if sp["size"] >= LARGE_FONT else CONTRAST_NORMAL
                if ratio < CONTRAST_HARD:
                    hard.append("%r 对比度 %.2f（低于 %.1f，疑似被图元压住或与底色接近）"
                                % (sp["text"][:20], ratio, CONTRAST_HARD))
                elif ratio < need:
                    weak.append("%r 对比度 %.2f（建议 ≥ %.1f）" % (sp["text"][:20], ratio, need))
            report["contrast_checks"] = contrast_rows
            if hard:
                errors.append("文字不可读：%s" % "；".join(hard[:5]))
            if weak:
                warnings.append("对比度偏低：%s" % "；".join(weak[:5]))

    # 5) PNG 尺寸与非空检查
    from PIL import Image
    with Image.open(png_path) as im:
        report["png_pixels"] = list(im.size)
        if im.format != "PNG":
            errors.append("PNG 导出件格式为 %s" % im.format)
        if list(im.size) != [w, h]:
            errors.append("PNG 尺寸 %s 与画布 %d×%d 不符" % (list(im.size), w, h))
        if not any(lo != hi for lo, hi in im.convert("RGB").getextrema()):
            errors.append("PNG 为纯色，判定为空白图")

    return errors, warnings


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("drawing", type=Path)
    ap.add_argument("evidence", type=Path)
    ap.add_argument("outdir", type=Path)
    args = ap.parse_args()

    out = args.outdir
    report = {
        "ok": False, "errors": [], "warnings": [],
        "svg": args.drawing.name, "evidence": args.evidence.name,
        "checker_version": "2.5",
    }
    report["_svg_path"] = str(args.drawing)
    try:
        out.mkdir(parents=True, exist_ok=True)
        targets = [out / n for n in ("drawing.pdf", "drawing.png", "audit.json")]
        if {p.resolve() for p in targets} & {p.resolve() for p in (args.drawing, args.evidence)}:
            raise ValueError("输入路径与输出路径冲突")
        # 失败运行绝不保留上一次的导出件，避免把旧预览误认为本次结果。
        for t in targets[:2]:
            if t.exists():
                t.unlink()

        with TemporaryDirectory(dir=out) as tmp:
            stage = Path(tmp)
            try:
                try:
                    from lxml import etree
                    parser = etree.XMLParser(resolve_entities=False, load_dtd=False,
                                             no_network=True, remove_comments=True)
                    root = etree.fromstring(args.drawing.read_bytes(), parser)
                    if root.getroottree().docinfo.doctype:
                        raise ValueError("不接受带 DTD 的 SVG")
                    if root.xpath("//processing-instruction()"):
                        raise ValueError("不接受含处理指令的 SVG")
                    data = etree.tostring(root)
                except ImportError:
                    import xml.etree.ElementTree as ET
                    root = ET.fromstring(args.drawing.read_bytes())
                    data = ET.tostring(root)

                if localname(root.tag) != "svg":
                    raise ValueError("根元素必须是 <svg>")

                size = check_canvas(root)
                ids, refs, texts, font_sizes, families, layers, text_count = collect(root)
                report["editable_texts"] = text_count
                report["named_layers"] = layers
                if not text_count:
                    raise ValueError("图稿中没有可编辑文字（需使用 <text>）")
                if not layers:
                    raise ValueError("图稿中没有带 id 的图层分组（需使用具名 <g>）")
                dup = [k for k, c in ids.items() if c > 1]
                if dup:
                    raise ValueError("存在重复 id：%s" % dup)
                dangling = sorted(refs - set(ids))
                if dangling:
                    raise ValueError("引用了不存在的 id：%s" % dangling)

                check_typography(texts, font_sizes)
                shape_errors, shape_warnings, shape_count = check_shape_bounds(root, size)
                report["shape_bounds_checked"] = shape_count
                report["errors"].extend(shape_errors)
                report["warnings"].extend(shape_warnings)
                rows, obj = check_evidence(args.evidence, ids)
                drawing = args.drawing.read_bytes()
                report['drawing_sha256'] = hashlib.sha256(drawing).hexdigest()
                check_bindings(args.evidence, rows, obj, root, report)
                if 'edit_record' in obj:
                    check_edit(obj['edit_record'], args.evidence.parent, drawing, report)
                if any('edit_record' in row for row in rows):
                    raise ValueError('edit_record 必须置于证据顶层')
                report["evidence_rows"] = len(rows)
                report["verified_panel_bindings"] = check_panels(rows, root)
                report["verified_arrow_bindings"] = check_arrows(rows, root)
                report['arrow_heads_checked'] = sum('arrow_head_id' in r for r in rows)
                gray_pairs, gray_warnings = check_grayscale(rows, root)
                report["grayscale_pairs_checked"] = gray_pairs
                report["colorblind_pairs_checked"] = gray_pairs
                report["warnings"].extend(gray_warnings)

                import pymupdf
                report["versions"] = {"PyMuPDF": version("PyMuPDF")}
                for opt in ("pypdfium2", "Pillow", "lxml"):
                    try:
                        report["versions"][opt] = version(opt)
                    except Exception:  # noqa: BLE001
                        report["versions"][opt] = "未安装"

                pdf = stage / "drawing.pdf"
                png = stage / "drawing.png"
                with pymupdf.open(stream=data, filetype="svg") as doc:
                    pdf.write_bytes(doc.convert_to_pdf())
                    doc[0].get_pixmap(alpha=False).save(str(png))

                # 独立读回：优先用 pypdfium2（不同渲染实现），缺失时退回 PyMuPDF 复读
                try:
                    import pypdfium2 as pdfium
                    with pdfium.PdfDocument(str(pdf)) as d:
                        report["pdf_pages"] = len(d)
                        if len(d) != 1:
                            raise ValueError("PDF 页数为 %d，期望 1" % len(d))
                        report["pdf_readback"] = "pypdfium2"
                except ImportError:
                    with pymupdf.open(str(pdf)) as d:
                        report["pdf_pages"] = len(d)
                        if len(d) != 1:
                            raise ValueError("PDF 页数为 %d，期望 1" % len(d))
                        report["pdf_readback"] = "PyMuPDF（未安装 pypdfium2）"

                errs, warns = check_render(pdf, png, size, texts, families, report)
                report["errors"].extend(errs)
                report["warnings"].extend(warns)

                if not report["errors"]:
                    report['artifact_sha256'] = {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in (png,pdf)}
                    for t in targets[:2]:
                        (stage / t.name).replace(t)
                    report["ok"] = True
            except Exception as exc:  # noqa: BLE001
                report["errors"].append("%s: %s" % (type(exc).__name__, exc))

            report.pop("_svg_path", None)
            audit = stage / "audit.json"
            audit.write_text(json.dumps(report, ensure_ascii=False, indent=2), encoding="utf-8")
            audit.replace(targets[2])
    except Exception as exc:  # noqa: BLE001
        print(str(exc), file=sys.stderr)
        return 1

    if report["errors"]:
        print("错误：" + "；".join(report["errors"]), file=sys.stderr)
    if report["warnings"]:
        print("警告：" + "；".join(report["warnings"]), file=sys.stderr)
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
