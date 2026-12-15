"""离线只读交付检查。退出码 0 通过，1 失败，2 部分可判定。"""
import argparse
import hashlib
import json
import xml.etree.ElementTree as ET
from pathlib import Path, PureWindowsPath

import pymupdf
from PIL import Image

KINDS = ('svg', 'png', 'pdf')
TYPES = {'object': (dict,), 'array': (list,), 'string': (str,), 'integer': (int,),
         'number': (int, float), 'boolean': (bool,), 'null': (type(None),)}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def equal(a, b):
    # JSON 布尔值与数值不同，包括嵌套的 enum / const。
    if isinstance(a, dict) and isinstance(b, dict):
        return a.keys() == b.keys() and all(equal(a[k], b[k]) for k in a)
    if isinstance(a, list) and isinstance(b, list):
        return len(a) == len(b) and all(equal(x, y) for x, y in zip(a, b))
    return isinstance(a, bool) == isinstance(b, bool) and a == b


def validate(value, schema, notes, path='result'):
    if not isinstance(schema, dict) or not schema:
        notes.append(path + ': unknown contract')
        return
    known = {'required', 'required_fields', 'type', 'properties', 'items', 'enum', 'const'}
    if path == 'result':
        known.update(('files', 'editable', 'pages'))
    notes.extend(f'{path}: unsupported {key}' for key in sorted(schema.keys() - known))
    if 'type' in schema:
        kinds = schema['type']
        kinds = kinds if isinstance(kinds, list) else [kinds]
        if not kinds or any(not isinstance(k, str) or k not in TYPES for k in kinds):
            notes.append(path + ': unknown type')
        else:
            require(any(type(value) in TYPES[k] for k in kinds), path + ': type')
    if 'const' in schema:
        require(equal(value, schema['const']), path + ': const')
    if 'enum' in schema:
        if isinstance(schema['enum'], list):
            require(any(equal(value, x) for x in schema['enum']), path + ': enum')
        else:
            notes.append(path + ': invalid enum')
    for key in ('required', 'required_fields'):
        fields = schema.get(key, [])
        if not isinstance(fields, list) or not all(isinstance(k, str) for k in fields):
            notes.append(path + ': invalid ' + key)
            continue
        for k in fields:
            require(isinstance(value, dict) and k in value, f'{path}.{k}: missing')
    props = schema.get('properties', {})
    if not isinstance(props, dict):
        notes.append(path + ': invalid properties')
    elif props:
        require(isinstance(value, dict), path + ': expected object')
        for k, sub in props.items():
            if k in value:
                validate(value[k], sub, notes, f'{path}.{k}')
    if 'items' in schema:
        require(isinstance(value, list), path + ': expected array')
        for i, item in enumerate(value):
            validate(item, schema['items'], notes, f'{path}[{i}]')


def sha(path):
    with path.open('rb') as stream:
        digest = hashlib.sha256()
        for chunk in iter(lambda: stream.read(1048576), b''):
            digest.update(chunk)
        return digest.hexdigest()


def local(out, name, source=False):
    require(isinstance(name, str) and name.strip() and ':' not in name
            and not PureWindowsPath(name).anchor, f'invalid relative path: {name}')
    if not source:
        require(PureWindowsPath(name).name == name, f'expected filename: {name}')
    path = out / name
    require(path.is_file() and (source or path.resolve().parent == out), f'invalid file: {name}')
    return path


def inspect_svg(path, audit):
    root = ET.parse(path).getroot()
    ns = '{http://www.w3.org/2000/svg}' if root.tag.startswith('{') else ''
    require(root.tag == ns + 'svg', 'invalid SVG')
    ids = set()
    texts = 0
    stack = [root]
    while stack:
        node = stack.pop()
        if node.tag in (ns + 'defs', ns + 'symbol', ns + 'metadata'):
            continue
        style = ''.join(node.get('style', '').split()).lower()
        if (node.get('display') == 'none' or node.get('visibility') == 'hidden'
                or 'display:none' in style or 'visibility:hidden' in style):
            continue
        if 'id' in node.attrib:
            ident = node.get('id')
            require(ident.strip() and ident not in ids, 'invalid SVG id')
            ids.add(ident)
        if node.tag == ns + 'text' and ''.join(node.itertext()).strip():
            texts += 1
        stack.extend(node)
    require(texts and equal(texts, audit['editable_texts']), 'SVG editable_texts')
    return ids


def verify(args, notes):
    out = args.outdir.resolve()
    case = json.loads(args.case.read_text(encoding='utf-8-sig'))
    result, audit, evidence = [json.loads(local(out, name + '.json').read_text(encoding='utf-8-sig'))
                               for name in ('result', 'audit', 'evidence')]
    cid = case['case_id']
    require(cid is not None and cid != '' and equal(cid, result['case_id']), 'case_id')
    for obj in (audit, evidence):
        require(equal(obj.get('case_id', cid), cid), 'case_id')
    require(audit['ok'] is True and not audit.get('errors'), 'audit failed')
    require(result.get('status') not in ('fail', 'failed', 'error'), 'result failed')
    if result.get('status') == 'partial':
        notes.append('result.status: partial')
    contract = case.get('output_contract')
    if isinstance(contract, list):
        contract = {'required': contract}
    validate(result, contract, notes)
    if not isinstance(contract, dict):
        contract = {}
    files = contract.get('files', {})
    if not isinstance(files, dict):
        notes.append('unsupported files')
        files = {}
    if files.keys() - set(KINDS) or type(contract.get('editable', True)) is not bool:
        notes.append('unsupported files or editable')
    artifacts = result.get('artifacts', {})
    require(isinstance(artifacts, dict), 'result.artifacts')
    selected = {}
    for kind in KINDS:
        names = [obj[kind] for obj in (files, artifacts) if kind in obj]
        if getattr(args, kind) is not None:
            names.append(getattr(args, kind))
        if not names:
            names = [p.name for p in out.iterdir() if p.suffix.lower() == '.' + kind and p.is_file()]
            require(names, 'missing ' + kind)
            if len(names) > 1:
                notes.append('ambiguous: specify --' + kind)
                continue
        path = local(out, names[0])
        require(len(set(names)) == 1 and path.suffix.lower() == '.' + kind, 'filename: ' + kind)
        selected[kind] = path

    hashes = audit.get('artifact_sha256', {})
    require(isinstance(hashes, dict), 'artifact_sha256')
    for name, digest in hashes.items():
        require(sha(local(out, name)) == digest, 'artifact_sha256: ' + name)
    ids = None
    if 'svg' in selected:
        svg = selected['svg']
        require(sha(svg) == audit['drawing_sha256'], 'drawing_sha256')
        ids = inspect_svg(svg, audit)
    if 'png' in selected:
        with Image.open(selected['png'], formats=['PNG']) as image:
            image.load()
            require(image.n_frames == 1 and equal(list(image.size), audit['png_pixels']), 'png_pixels')
    if 'pdf' in selected:
        with pymupdf.open(selected['pdf']) as doc:
            require(doc.is_pdf and len(doc) == 1 and equal(audit['pdf_pages'], 1)
                    and equal(contract.get('pages', 1), 1), 'pdf_pages')
            rect = doc[0].rect
            require(equal([round(rect.width, 3), round(rect.height, 3)], audit['pdf_points']), 'pdf_points')

    rows = evidence['elements']
    require(isinstance(rows, list) and rows, 'evidence.elements')
    sources = set()
    for row in rows:
        require(isinstance(row['locator'], str) and row['locator'].strip(), 'locator')
        require(ids is None or row['id'] in ids, 'missing SVG evidence id')
        sources.add(row['source'])
    require(sources == audit['source_sha256'].keys(), 'source_sha256 keys')
    for name in sources:
        require(sha(local(out, name, source=True)) == audit['source_sha256'][name], 'source_sha256: ' + name)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('case', type=Path)
    parser.add_argument('outdir', type=Path)
    for kind in KINDS:
        parser.add_argument('--' + kind, metavar='FILENAME')
    args = parser.parse_args()
    notes, errors = [], []
    try:
        verify(args, notes)
    except Exception as exc:
        errors.append(str(exc) or type(exc).__name__)
    code = 1 if errors else 2 if notes else 0
    print(json.dumps(dict(status=('pass', 'fail', 'partial')[code], partial=code == 2,
                          errors=errors, warnings=notes)))
    return code


if __name__ == '__main__':
    raise SystemExit(main())
