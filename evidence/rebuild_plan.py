"""Rebuild the reduced residual complex from the original example and the printed lists."""
import json
import sys
from collections import defaultdict, Counter
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'checks'))
from verify_tables import read_table

def correspondence(rows, old, coarse):
    for flip in [False, True]:
        promote = dict(enumerate(coarse))
        valid = True
        for local, global_t in zip(rows, old):
            target = [global_t[1], global_t[0], *global_t[2:]] if flip else global_t
            for a, b in zip(local, target):
                if promote.setdefault(a, b) != b:
                    valid = False
                    break
            if not valid:
                break
        if valid and len(set(promote.values())) == len(promote):
            return promote, flip
    raise ValueError('No common oriented identification of the reference vertices')

def rebuild():
    if not __debug__:
        raise RuntimeError('Enable Python assertions.')
    reference = json.loads((HERE/'data/paired-plan.json').read_text(encoding='utf-8'))
    tex = ''.join((HERE.parent/'paper'/f).read_text(encoding='utf-8-sig')
                  for f in ('tables.tex', 'newtables.tex'))
    lists = {key:read_table(tex,key) for key in ('P0','T0','PA','TA','TB')}
    topology = reference['relative_topology']
    graph = defaultdict(list)
    for a,b,p in topology['parity']:
        graph[a].append((b,p))
        graph[b].append((a,p))
    labels = {0:0}
    queue = [0]
    for a in queue:
        for b,p in graph[a]:
            if b not in labels:
                queue.append(b)
            assert labels.setdefault(b,labels[a]^p) == labels[a]^p
    original = reference['relative']['tetrahedra']
    tubes = reference['channels']['tubes']
    pos = len(tubes)*2
    new = original[:pos]
    counts = Counter()
    for tube in tubes:
        assert len(tube['charts']) == 4
        for chart,name in zip(tube['charts'], ('PA','TA','TB','PA')):
            rows = lists[chart['chart']]
            old = original[pos:pos+len(rows)]
            pos += len(rows)
            convert,flip = correspondence(rows, old, chart['coarse'])
            bits = ''.join(str(labels[k]) for k in chart['coarse'])
            assert bits == {'PA':'01010','TA':'0010','TB':'0001'}[name]
            for tet in lists[name]:
                a,b,c,d = [convert[k] for k in tet]
                new.append([b,a,c,d] if flip else [a,b,c,d])
            counts[name] += 1
            chart['chart'] = name
    assert pos == len(original)
    assert len(new) == 1080
    assert Counter(abs(sum(labels[x] for x in t)-2) for t in new) == {0:780,1:300}
    reference['relative']['tetrahedra'] = new
    reference['construction'].update(charts=dict(counts), residual_tetrahedra=len(new))
    edges = sorted({edge for t in new for edge in combinations(sorted(t),2)})
    topology['parity'] = [[i,j,labels[i]^labels[j]] for i,j in edges]
    return reference

if __name__ == '__main__':
    plan = rebuild()
    print(json.dumps(plan['construction'], indent=2))
    if len(sys.argv)>1:
        Path(sys.argv[1]).write_text(json.dumps(plan,separators=(',',':')),encoding='utf-8')
