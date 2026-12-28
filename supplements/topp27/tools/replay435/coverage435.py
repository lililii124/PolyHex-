"""Check a grouped Lean 4.35 build against the source inventory and compilation ledger."""
from hashlib import sha256
from pathlib import Path
import json
import re


def require(ok, what):
    if not ok:
        raise ValueError(str(what))


def digest(data):
    return sha256(data).hexdigest()


def read_object(path):
    def unique(items):
        obj = dict(items)
        require(len(obj) == len(items), f"Repeated JSON key in {path.name}")
        return obj
    return json.loads(path.read_bytes(), object_pairs_hook=unique)


def sources(root, plan, port, src, names):
    expected = {p.stem for p in (root / "baseline/formal").glob("*.lean")}
    extra = {p.stem for p in (root / "core/formal").glob("Topp*.lean")}
    extra |= {p.stem for p in (root / "lean").glob("*.lean") if p.stem != "Quick"}
    require(len(expected) == 519 and len(extra) == 24 and not expected & extra, "Source inventory")
    groups = read_object(plan)
    exposed={}
    allowed=read_object(root/'tools/public435.json') if plan.name=='compact435.json' else {}
    spans = read_object(src.parent / "lines.json")
    require(names == list(groups) == list(spans), "Incomplete or reordered compilation units")
    owners = {n: g for g, ns in groups.items() for n in ns}
    require(set(owners) == expected | extra and sum(map(len, groups.values())) == 543,
            "Group map must cover each of the 543 sources exactly once")
    seen = set()
    parents = {}
    individual = {}
    same = {}
    for g, files in groups.items():
        require(files and files == [r[0] for r in spans[g]], f"Wrong source map for {g}")
        unit = (src / (g + ".lean")).read_bytes()
        lines = unit.decode("utf8").splitlines()
        public = lines[0] == 'module'
        require(public==(plan.name=='compact435.json'),f'Wrong module format in {g}')
        imports = []
        last = 0
        for n, first, end in spans[g]:
            data = (port / (n + ".lean")).read_bytes()
            individual[n] = digest(data)
            if n in ("TOPP27", "TOPP27Geometry", "CheckTOPP27", "CheckScope"):
                same[n] = data == (root / "lean" / (n + ".lean")).read_bytes()
            parts = data.decode("utf8").splitlines()
            if public and n in allowed:
                edits=[]
                for ix,line in enumerate(parts):
                    hit=re.match(r"^((?:noncomputable )?)private ((?:noncomputable )?(?:def|abbrev|structure|inductive|theorem|lemma) ([\w.?!']+)(?:\s.*)?)$",line)
                    if hit and hit[3] in allowed[n]:
                        parts[ix]=hit[1]+hit[2]
                        edits.append(hit[3])
                require(sorted(edits)==sorted(allowed[n]),f'Unexpected visibility edits in {n}')
                exposed[n]=sorted(edits)
            body = []
            for line in parts:
                imp = re.fullmatch(r"import (\S+)[ \t]*", line)
                if imp is None:
                    body.append(line)
                    continue
                body.append("")
                dep = imp[1]
                if dep in owners:
                    require(dep in seen, f"Unordered import {dep} from {n}")
                    dep = owners[dep]
                    if dep == g:
                        continue
                if dep not in imports:
                    imports.append(dep)
            seen.add(n)
            if files == [g]:
                require(data == unit and (first, end) == (1, len(lines)), f"Redefined seed {n}")
                last = len(lines)
                continue
            require(lines[first - 1:end] == body, f"Source body mismatch {g} {n}")
            if last == 0:
                if public: last=1
                while last < len(lines) and lines[last].startswith("public import " if public else "import "):
                    last += 1
                if public: last+=1
            require(lines[last:first - 1] == ["", f"/- {n}.lean -/", f"section Unit{n}"],
                    f"Unexpected wrapper or gap around {n}")
            require(end < len(lines) and lines[end] == "end Unit" + n, f"Scope leakage from {n}")
            last = end + 1
        if files != [g]:
            header=(["module",*("public import "+d for d in imports),"@[expose] public section"]
                    if public else ["import " + d for d in imports])
            require(lines[:len(header)] == header and lines[len(header)] == "", f"Wrong imports in {g}")
        require(last == len(lines), f"Extra statements at end of {g}")
        parents[g] = [d for d in imports if d in groups]
    require(same["CheckTOPP27"], "External signature checker changed in port")
    require(set(allowed)==set(exposed),'Unexpected entries in helper visibility manifest')
    return dict(group_sha256=digest(plan.read_bytes()), map_sha256=digest((src.parent / "lines.json").read_bytes()),
                source_count=len(individual), source_sha256=individual, entry_files_identical=same,
                parents=parents, signature_unit=owners["CheckTOPP27"],
                theorem_unit=owners["TOPP27"], geometry_unit=owners["TOPP27Geometry"],
                helper_exports=exposed)


def audit(root, plan, port, src, names, objects, targets):
    coverage = sources(root, plan, port, src, names)
    ledger = src.parent / "ledger.json"
    rows = read_object(ledger)
    require(set(rows) == set(names), "Incomplete clean-build ledger")
    reports={}
    for g, parent in coverage["parents"].items():
        log = src.parent / "logs" / (g + ".txt")
        raw = log.read_bytes()
        text = raw.decode("utf8")
        require("sorryAx" not in text and not re.search(r"uses .sorry.|(^|\s)error[:(]", text, re.M),
                f"Compiler error or missing proof in {g}")
        imports = {d: objects[d][d + ".olean"] for d in parent}
        expected = dict(source=objects[g][g + ".lean"], imports=imports)
        require(rows[g]["record"] == expected and rows[g]["object"] == objects[g][g + ".olean"]
                and rows[g]["log"] == digest(raw), f"Build ledger mismatch for {g}")
        if (src/(g+'.lean')).read_bytes().startswith(b'module\n'):
            parts=rows[g]['parts']
            require(set(parts)=={g+s for s in ('.olean','.olean.private','.olean.server','.ir','.ir.sig')},
                    f'Missing module parts in build ledger for {g}')
            require(all(parts[g+s]==objects[g][g+s] for s in ('.olean','.olean.server','.olean.private')),
                    f'Kernel objects differ from build ledger for {g}')
            require(all(parts[g+s]==digest((src.parent/'olean'/(g+s)).read_bytes())
                        for s in ('.ir.sig','.ir')),f'IR files changed for {g}')
        if g in (coverage["signature_unit"],coverage["theorem_unit"],coverage["geometry_unit"]):
            claims = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]+)\]", text)
            for n, claim in claims:
                if n in targets:
                    deps=sorted(s.strip() for s in claim.split(","))
                    require(deps==["Classical.choice","Quot.sound","propext"],(n,deps))
                    reports.setdefault(n,{})[g]=deps
    for target in targets:
        src_unit=coverage["geometry_unit" if target.endswith(".topp27_explicit_geometry") else "theorem_unit"]
        require(src_unit in reports.get(target,{}),f"Missing axiom report in defining module for {target}")
        if not target.endswith(".alternates_of_simply_connected"):
            require(coverage["signature_unit"] in reports[target],
                    f"Missing independent signature report for {target}")
    coverage["axiom_reports"]=reports
    coverage["ledger_sha256"] = digest(ledger.read_bytes())
    return coverage
