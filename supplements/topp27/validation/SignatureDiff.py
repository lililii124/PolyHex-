#!/usr/bin/env python3
"""Compare PolyHex 4.14 and staged 4.35 Lean sources without running Lean.

    python -B validation/SignatureDiff.py --out work/sig-test/signatures.json

This checks the project's unindented top-level commands, not arbitrary Lean
syntax. It compares theorem/lemma/example headers and complete declarations
of definitions, instances, structures and inductives, including modifiers.
Comments are masked, blank lines and trailing whitespace ignored. Inline
comment edits that change source columns can therefore still be reported.
String literals are retained (including notation). Context commands are
compared in order.

Exit 1 on a source or binding change, missing module, or unsupported syntax.
Added helper theorems, import/open edits, the exact proof-field edits and
the single derived cycle instance below require review (exit 1 with --strict).
Even exact source equality does not establish equality of elaborated terms
across Lean/Mathlib versions. This does not inspect theorem proof
bodies, implicit parameters inferred by Lean, generated declarations, or the
effects of imported definitions, notation, coercions and instance search.
Use the separate Lean application, axiom checks and kernel replay as well.
"""

import argparse
from collections import Counter
from dataclasses import dataclass
from difflib import SequenceMatcher, unified_diff
from hashlib import sha256
import json
from pathlib import Path
import re
import sys


ROOT = Path(__file__).resolve().parents[1]
PORT = ROOT / "work/port435/src"
PROOFS = {"theorem", "lemma", "example"}
DEFS = {"def", "abbrev", "instance", "structure", "class", "inductive"}
DECLARATIONS = PROOFS | DEFS
KEYWORDS = re.compile(r"\b(?:" + "|".join(sorted(DECLARATIONS)) + r")\b")
CONTEXT = {"import", "open", "namespace", "end", "section", "universe",
           "variable", "include", "omit", "set_option", "local", "#print"}
MODIFIERS = r"(?:@\[[^\]\n]+\]|private|protected|noncomputable|scoped|local)"
START = re.compile(rf"^(?:{MODIFIERS}[ \t]+)*(?P<kind>\w+|#print)\b")
NAMED = re.compile(r"[\w'.!?]+")
SPECIAL = re.compile(r'/-|--|"')
BLOCK = re.compile(r"/-|-/")
STRING = r'"(?:[^"\\\n]|\\.)*"'
PAIRS = dict(zip("([{⟨⦃⟪", ")]}⟩⦄⟫"))
TOKEN = re.compile(
    STRING + r"|[()[\]{}⟨⟩⦃⦄⟪⟫]|:=|:|^[ \t]+\|(?=[ \t])"
    r"|(?<![\w'.!?])(?:let|have|where|match|suffices)(?![\w'!?])", re.M)

# Proof fields include closedness, extremality and continuity of a map.
# Pin BOTH complete normalized declarations, not a pattern matching a field
# name. Any further change (including corner/body/cell) must fail. All
# diffs are still printed and included in JSON, even in non-strict mode.
PROOF_FIELDS = {
    ("TilePack.lean", "slot"): (
        "Subtype.property",
        "e689535a8591be02b31197b6811d07c6b069a2fa53538b8b2191a47a31d194b6",
        "78c77576828b86b61656a289af197bf4aa4a5b29eb64477c6c47d6f35c59a650"),
    ("SingularChains.lean", "toSimplex"): (
        "Simplex.cont",
        "47e660dfd3c5c5dd9478e82bf5378a090bfd617a6a098837e1f217b4404d78e7",
        "56fc0d6bb1946fb551fdb2100b68baf931e6abffa153b462a8dae59318fc10ca"),
    ("HexLattice.lean", "cell"): (
        "Cubical.HexCell.closed",
        "6cc94d9bdccb00c874fdc73ca9bd9f276e9fc67bda1cdc2e6d101881baeb9494",
        "57c18012bff126860bbfd6b898fe8c851961d6cfad71e322785371af86a61780"),
    ("ProjectionMesh.lean", "mapCell"): (
        "Cubical.HexCell.closed",
        "0a9e58a1d34a85157a6b46589f9846cbc89379e6bcea99fc495db4a531650708",
        "7a8f1424cd3a77c73acbe33a4e712f9dcb445932835ead08a84c0c9158b37203"),
    ("ProjectionMesh.lean", "mapMesh"): (
        "Cubical.Mesh.meet",
        "7606af59a05a01bb13654f3fd4d26f086d491470474ca0ef0c3751ce5a6f606b",
        "2e34bd1e25b83c0d88e2ae123b7cbbf3b82116044f9f45ee00e587813051ad44"),
}


def uncomment(s):
    """Mask nested comments, preserving columns, line numbers and ordinary strings."""
    chunks = []
    pos = 0
    while (m := SPECIAL.search(s, pos)):
        i = m.start()
        chunks.append(s[pos:i])
        if m[0] == '"':
            lit = re.compile(STRING).match(s, i)
            if not lit or (i and s[i - 1] in "!#"):
                raise ValueError(f"unsupported string on line {1 + s.count(chr(10), 0, i)}")
            chunks.append(lit[0])
            pos = lit.end()
            continue
        if m[0] == "--":
            pos = s.find("\n", m.end())
            if pos < 0:
                pos = len(s)
        else:
            depth = 1
            for b in BLOCK.finditer(s, m.end()):
                depth += 1 if b[0] == "/-" else -1
                if not depth:
                    pos = b.end()
                    break
            else:
                raise ValueError("unterminated block comment")
        chunks.append(re.sub(r"[^\n]", " ", s[i:pos]))
    return "".join(chunks) + s[pos:]


def header(s):
    """Skip named arguments and let/have assignments within a theorem type."""
    stack = []
    pending = bindings = 0
    typed = False
    for m in TOKEN.finditer(s):
        t = m[0].strip()
        if t in PAIRS:
            stack.append(PAIRS[t])
        elif t in PAIRS.values():
            if not stack or stack.pop() != t:
                raise ValueError(f"unbalanced {t!r} in type")
        elif not stack:
            if t == ":":
                typed = True
            elif t in {"let", "have"}:
                pending += 1
                bindings += 1
            elif t in {"match", "suffices"}:
                raise ValueError(f"ambiguous top-level {t} in type")
            elif t == ":=" and pending:
                pending -= 1
            elif t in {":=", "where", "|"}:
                if pending or not typed or (t == "|" and "=>" not in s[m.end():]):
                    raise ValueError("ambiguous theorem proof delimiter")
                return s[:m.start()].rstrip(), t, bindings
    raise ValueError("missing theorem proof delimiter")


@dataclass(frozen=True)
class Command:
    line: int
    kind: str
    name: str
    text: str
    form: str = ""
    bindings: int = 0

    def key(self):
        # Match named declarations independently of header edits. Anonymous
        # instances and examples are paired in source order within each file.
        return self.kind, self.name if self.kind not in CONTEXT else self.text


def commands(s):
    blocks = []
    visible = uncomment(s)
    for line, raw in enumerate(visible.split("\n"), 1):
        t = raw.rstrip()
        if not t:
            continue
        m = START.match(t.lstrip())
        if t[0].isspace():
            if not blocks or (m and m["kind"] in DECLARATIONS):
                raise ValueError(f"{line}: unsupported indented command {t[:70]}")
            blocks[-1][2].append(t)
        elif m and m["kind"] in {"termination_by", "decreasing_by"}:
            if not blocks or blocks[-1][1]["kind"] not in DEFS | PROOFS:
                raise ValueError(f"{line}: orphan termination clause")
            blocks[-1][2].append(t)
        elif m and m["kind"] in PROOFS | DEFS | CONTEXT:
            blocks.append((line, m, [t]))
        elif t.startswith("local "):  # local infixl in the fixed sources
            blocks.append((line, START.match("local"), [t]))
        else:
            raise ValueError(f"{line}: unknown top-level command {t[:70]}")
    if not blocks:
        raise ValueError("empty module")
    # Do not silently drop indented or compound declarations. This independent
    # keyword census also fails on unsupported uses of a keyword in this corpus.
    tokens = Counter(KEYWORDS.findall(re.sub(STRING, "", visible)))
    heads = Counter(m["kind"] for _, m, _ in blocks if m["kind"] in DECLARATIONS)
    if tokens != heads:
        raise ValueError(f"unaccounted declaration keywords: {dict(tokens - heads)}")
    for line, m, lines in blocks:
        text = "\n".join(lines)
        kind = m["kind"]
        name = form = ""
        bindings = 0
        if kind in DEFS | PROOFS and kind != "example":
            ident = NAMED.match(text[m.end():].lstrip())
            if ident:
                name = ident[0]
            elif kind != "instance":
                raise ValueError(f"{line}: unnamed {kind}")
        if kind in PROOFS:
            try:
                text, form, bindings = header(text)
            except ValueError as exc:
                raise ValueError(f"{line}: {kind} {name}: {exc}") from exc
        yield Command(line, kind, name, text, form, bindings)


def compare(original, staged, filename=""):
    """Compare commands in order so a moved include/omit cannot go unnoticed."""
    def difference(a, b):
        item = a or b
        change = "added" if not a else "removed" if not b else "changed"
        review = item.kind in {"import", "open"} or (
            change == "added" and item.kind in {"theorem", "lemma"})
        # This specialization is checked by definitional equality in the
        # independent 4.35 application. No arbitrary instance is permitted.
        if (filename == "SingularHomology.lean" and item.kind == "instance"
                and change == "added" and item.line == 104
                and item.text == "local instance cycleAdd (K : Set X) : AddCommGroup ↥(cycles K) := inferInstance"):
            review = True
        # Only the elaboration budget for the compound Decidable instance.
        if (filename == "MirrorBandIncidence.lean" and item.kind == "set_option"
                and change == "added" and item.line == 31
                and item.text == "set_option synthInstance.maxSize 512"):
            review = True
        field = None
        known = PROOF_FIELDS.get((filename, item.name))
        if known and a and b and a.kind == b.kind == "def":
            if tuple(sha256(c.text.encode()).hexdigest() for c in (a, b)) == known[1:]:
                field = known[0]
                review = True
        left, right = (x.text.splitlines() if x else [] for x in (a, b))
        return {"change": change, "kind": item.kind, "name": item.name,
                "level": "review" if review else "error",
                **({"proof_field": field} if field else {}),
                "original_line": a.line if a else None,
                "port_line": b.line if b else None,
                "diff": list(unified_diff(left, right, n=1, lineterm=""))[2:]}

    matcher = SequenceMatcher(None, [x.key() for x in original],
                              [x.key() for x in staged], autojunk=False)
    for op, i, j, u, v in matcher.get_opcodes():
        if op == "equal":
            for a, b in zip(original[i:j], staged[u:v]):
                if a.text != b.text:
                    yield difference(a, b)
        elif op == "replace" and j - i == v - u == 1 and original[i].kind == staged[u].kind:
            yield difference(original[i], staged[u])
        else:
            for a in original[i:j]:
                yield difference(a, None)
            for b in staged[u:v]:
                yield difference(None, b)


def originals():
    sources = {}
    for folder, pattern in [("baseline/formal", "*.lean"), ("lean", "*.lean"),
                            ("core/formal", "Topp*.lean")]:
        group = sorted((ROOT / folder).glob(pattern))
        if not group:
            raise ValueError(f"empty source group: {folder}/{pattern}")
        for f in group:
            if folder == "lean" and f.stem == "Quick":
                continue
            if f.name in sources:
                raise ValueError(f"duplicate source: {f.name}")
            sources[f.name] = f
    return sources


def record(counts, items):
    for item in items:
        counts[item.kind] += 1
        if item.kind in PROOFS:
            counts["proof_headers"] += 1
            counts["delimiter_" + item.form] += 1
            counts["headers_with_top_level_let_or_have"] += int(item.bindings > 0)
        elif item.kind in DEFS:
            counts["definition_bodies"] += 1


def audit(port, strict):
    if not port.is_dir():
        raise ValueError("missing staged source directory")
    base = originals()
    target = {p.relative_to(port).as_posix(): p for p in port.rglob("*.lean")}
    issues, changes = [], []
    totals = [Counter(), Counter()]
    roots = [sha256(), sha256()]
    checked = 0
    for name in sorted(base.keys() | target.keys()):
        if name not in base or name not in target:
            issues.append({"module": name, "error": "added file" if name in target else "missing file"})
            continue
        try:
            entries = []
            for side, f in enumerate((base[name], target[name])):
                raw = f.read_bytes()
                roots[side].update(name.encode() + b"\0" + sha256(raw).digest())
                if side == 1 and raw == first:
                    items = entries[0]
                else:
                    text = raw.decode("utf-8-sig").replace("\r\n", "\n")
                    items = list(commands(text))
                if not side:
                    first = raw
                entries.append(items)
                record(totals[side], items)
            delta = list(compare(*entries, filename=name))
            checked += 1
            if delta:
                changes.append({"module": name, "source": base[name].relative_to(ROOT).as_posix(),
                                "changes": delta})
        except (ValueError, OSError) as exc:
            issues.append({"module": name, "side": ("source", "port")[side], "error": str(exc)})
    levels = Counter(d["level"] for group in changes for d in group["changes"])
    summary = Counter(f"{d['change']} {d['kind']}" for group in changes for d in group["changes"])
    blocking = len(issues) + levels["error"] + (levels["review"] if strict else 0)
    return {
        "status": "FAIL" if blocking else "REVIEW" if changes else "EXACT",
        "strict": strict, "ok": not blocking, "blocking": blocking,
        "scope": "Source text only. Headers of theorem/lemma/example, complete definitions, ordered context.",
        "limitations": "No elaboration, proof-body or imported API verification. See SignatureDiff.py.",
        "original_files": len(base), "port_files": len(target), "compared_files": checked,
        "original_counts": dict(sorted(totals[0].items())), "port_counts": dict(sorted(totals[1].items())),
        "digest_rule": "SHA256 over sorted paired UTF-8 filenames, each followed by NUL and SHA256(raw file) bytes",
        "original_sha256": roots[0].hexdigest(), "port_sha256": roots[1].hexdigest(),
        "change_counts": dict(sorted(summary.items())),
        "errors": len(issues) + levels["error"], "review": levels["review"],
        "issues": issues, "differences": changes,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--port", type=Path, default=PORT, help="staged ungrouped .lean directory")
    parser.add_argument("--out", type=Path, help="write a UTF-8 JSON report")
    parser.add_argument("--strict", action="store_true", help="also fail on review items")
    args = parser.parse_args()
    if args.out and args.out.suffix.lower() != ".json":
        parser.error("--out requires a .json filename")
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    try:
        report = audit(args.port, args.strict)
    except (OSError, ValueError) as exc:
        report = {"status": "FAIL", "ok": False, "error": str(exc)}
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_bytes((json.dumps(report, ensure_ascii=False, indent=2) + "\n").encode())
    if "error" in report:
        print("FAIL:", report["error"])
        return 1
    c = report["original_counts"]
    print(f"{report['status']}: {report['compared_files']}/{report['original_files']} files,"
          f" {c.get('proof_headers', 0)} headers, {c.get('definition_bodies', 0)} definitions,"
          f" {report['errors']} errors, {report['review']} review items,"
          f" {report['blocking']} blocking (static source check).")
    for issue in report["issues"]:
        print(issue)
    for group in report["differences"]:
        for d in group["changes"]:
            loc = f"{group['module']}:{d['original_line'] or '-'}->{d['port_line'] or '-'}"
            print(loc, d["level"], d["change"], d["kind"], d["name"], d.get("proof_field", ""))
            print(*d["diff"], sep="\n")
    return int(not report["ok"])


if __name__ == "__main__":
    sys.exit(main())
