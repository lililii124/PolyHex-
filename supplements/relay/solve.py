"""Optimize a small boundary by testing exact multiplicative constraints.

No output cells are expanded while choosing a schedule.
"""

import argparse
import json
from pathlib import Path
from collections import Counter

import prism
import relay
import axis


def matchings(faces, remaining):
    if not remaining:
        yield []
        return
    i = min(remaining)
    for j in sorted(remaining - {i}):
        if len(set(faces[i]) & set(faces[j])) == 2:
            for tail in matchings(faces, remaining - {i, j}):
                yield [[i, j], *tail]


def shell_check(data):
    """Audit every quadrilateral on each predicted block boundary."""
    x, faces, _, _, _ = prism.coordinates(data)
    raw = Counter(frozenset(x[j] for j in f) for f in faces)
    shell = Counter()
    total = 0
    for block in prism.build(data):
        total += block.count
        shell.update(frozenset(q) for q in block.boundary())
    prism.need(all(shell[q] == 1 for q in raw), "changed exterior facet")
    prism.need(all(n == (1 if q in raw else 2) for q, n in shell.items()), "unmatched block trace")
    return total


def optimize(source, legacy=False):
    src = {
        k: v
        for k, v in source.items()
        if k not in ("pairs", "modes", "swap_colors", "simple", "relay", "_cells", "axis")
    }
    x, faces, colors, _, first = prism.coordinates(src)
    count = len(faces)
    plans = matchings(faces, set(range(count))) if count <= 12 else [[list(p) for p in first]]
    checked = feasible = 0
    best = None
    for pairs in plans:
        checked += 1
        choices = (
            [(n, swap, None) for n, swap in relay.options(x, faces, colors, pairs)]
            if legacy
            else axis.options(x, faces, colors, pairs)
        )
        for n, swap, policy in choices:
            feasible += 1
            candidate = (n, pairs, swap, policy)
            if best is None or candidate < best:
                best = candidate
    cells, pairs, swap, policy = best
    data = (
        dict(src, relay=True, pairs=pairs, swap_colors=swap)
        if legacy
        else dict(src, axis=policy, pairs=pairs, swap_colors=swap)
    )
    prism.need(shell_check(data) == cells, "prediction does not match selected blocks")
    return data, dict(
        matchings=checked,
        feasible_colored_matchings=feasible,
        swap_colors=swap,
        cells=cells,
        weighting=policy or "legacy",
        pairs=pairs,
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source", type=Path, nargs="?", default=prism.ROOT / "warped.json")
    p.add_argument("-o", type=Path)
    p.add_argument("--legacy", action="store_true", help="reproduce the original Relay family")
    args = p.parse_args()
    data, stats = optimize(json.loads(args.source.read_bytes()), args.legacy)
    if args.o:
        prism.need(args.o.resolve() != args.source.resolve(), "choose a separate output path")
        args.o.write_bytes((json.dumps(data, indent=2) + "\n").encode())
    print(json.dumps(stats))
