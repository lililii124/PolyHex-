"""Cross-check the saved records against each other without running Lean.

This is an archive consistency test. Run check414.py and check435.py to
independently reconstruct the proof objects and check the proofs.
"""
import argparse
import json
import sys
from hashlib import sha256
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from audit_diff import require
from validation.check_prisms import summary as prism_summary

EVIDENCE = ROOT / 'evidence'
AXIOMS = ['Classical.choice', 'Quot.sound', 'propext']
TARGETS = {'PolyHex.Prescribed.Unnumbered.' + n for n in (
    'alternates_of_simply_connected', 'all_boundary_cycles_even',
    'boundary_parity_of_simply_connected', 'cycles_iff_even_of_simply_connected',
    'topp27', 'topp27_sufficiency', 'topp27_simultaneous', 'topp27_explicit_geometry')}


def digest(p):
    return sha256(p.read_bytes()).hexdigest()


def read(p):
    return json.loads(p.read_bytes())


def verify_prisms(version):
    location=EVIDENCE / ('prisms'+version)
    certificate=read(location/'result.json')
    obj=certificate.pop('object')
    if version=='435':
        parts=certificate.pop('extra_parts')
        require(len(parts)==2 and all(len(bytes.fromhex(p))==32 for p in parts),'prism private objects')
    label={'414':'4.14.0','435':'4.35.0'}[version]
    require(len(bytes.fromhex(obj))==32 and certificate==prism_summary(label,location),
            'independent scope replay '+version)


def verify_raw(directory, version, obj):
    info = read(directory / 'raw.json')
    require(info['status'] == 'PASS' and info['Lean'] == version, 'external test version')
    require(info['import_sha256'] == obj, 'external test import')
    require(info['compiled_sha256'] == digest(directory / 'RawSignature.lean'), 'test source')
    for name, key in [('RawSignature','example'), ('ScopeExamples','scope')]:
        require(info[key+'_sha256'] == digest(ROOT / 'validation' / (name+'.lean')), name)
    text = (directory / 'raw.log').read_text('utf8').strip()
    require(info['output'] == text and 'sorryAx' not in text, 'external test output')
    require('topp27_explicit_geometry' in text, 'external test theorem')


def verify414(d):
    require((d/'PASS.txt').is_file(), 'clean 4.14 receipt')
    base = read(d/'baseline-objects.json')
    ext = read(d/'hashes.json')
    require(len(base) == 519 and len(ext) == 23, '4.14 counts')
    require(base == read(EVIDENCE/'checkpoint.json')['lean414']['object_sha256'], 'baseline ledger')
    require(ext == read(EVIDENCE/'extension/hashes.json'), 'extension ledger')
    joint = base | {k:v['object'] for k,v in ext.items()}
    require(joint == read(EVIDENCE/'combined/objects.json') and len(joint)==542, 'combined ledger')
    require(read(d/'source-diff.json') == read(EVIDENCE/'source-diff.json'), 'source report')
    for key, prior, names in [('baseline', ROOT/'baseline/kernel-replay.txt', base),
                               ('extension', EVIDENCE/'extension/extension.txt', ext),
                               ('combined', EVIDENCE/'combined/combined.txt', joint)]:
        log = d/('baseline-replay.txt' if key=='baseline' else key+'.txt')
        require(log.read_text('utf8') == prior.read_text('utf8'), key+' replay')
        trace = (d/(key+'-trace.txt')).read_text('utf8').splitlines()
        order = [r.split()[0] for r in trace]
        require(len(order) == len(names) and set(order)==names.keys(), key+' trace')
        if key!='baseline':
            require((d/(key+'-modules.txt')).read_text('utf8').splitlines()==order, key+' order')
    for f in ['TOPP27.txt', 'TOPP27Geometry.txt', 'CheckTOPP27.txt']:
        require((d/f).read_text('utf8')==(EVIDENCE/'extension'/f).read_text('utf8'), f)
    verify_raw(d/'raw', '4.14.0', joint['TOPP27Geometry'])
    print('4.14.0 records agree for 519 original objects, 23 downstream objects and all three replays.')


def verify435(d):
    r = d/'replay'
    require((r/'PASS.txt').is_file(), 'clean 4.35 receipt')
    groups = ROOT/'tools/compact435.json'
    plan = read(groups)
    ledger = read(d/'ledger.json')
    recorded = read(EVIDENCE/'checkpoint.json')['lean435']
    a = read(r/'group-coverage.json')
    i = read(r/'inputs.json')
    require(a['group_sha256'] == digest(groups) and a['map_sha256'] == digest(d/'lines.json'), 'plan')
    require(a['ledger_sha256'] == digest(d/'ledger.json') and recorded['ledger']==ledger, '4.35 ledger')
    require(i['scope']=='grouped' and i['require_topp27'] is True, 'scope')
    require(i['runner_sha256'] == digest(ROOT/'tools/replay435/KernelReplay435.lean'), 'runner')
    require(i['modules_sha256'] == digest(r/'modules.txt'), 'modules')
    names = (r/'modules.txt').read_text('utf8').splitlines()
    require(len(names)==58 and list(plan)==names and set(names)==ledger.keys()==i['inventory'].keys(), 'units')
    require(recorded['files']==543 and a['source_count']==543, 'source count')
    for g, src in plan.items():
        require(recorded['source_sha256'][g]=={n:a['source_sha256'][n] for n in src}, g+' sources')
        obj = i['inventory'][g]
        require(obj[g+'.lean']==ledger[g]['record']['source'], g+' input')
        require(digest(d/'logs'/(g+'.txt'))==ledger[g]['log'],g+' log')
        for suffix in ('.olean','.olean.server','.olean.private'):
            require(obj[g+suffix] == ledger[g]['parts'][g+suffix], g+suffix)
        require(ledger[g]['record']['imports']=={k:ledger[k]['object'] for k in a['parents'][g]},g+' imports')
    require(a['axiom_reports'].keys()==TARGETS, 'axiom reports')
    for n, reports in a['axiom_reports'].items():
        expected = {a['geometry_unit'] if n.endswith('.topp27_explicit_geometry') else a['theorem_unit']}
        if not n.endswith('.alternates_of_simply_connected'):
            expected.add(a['signature_unit'])
        require(expected<=reports.keys() and all(v==AXIOMS for v in reports.values()), n)
    trace = [line.split() for line in (r/'trace.txt').read_text('utf8').splitlines()]
    require([row[0] for row in trace]==names, 'trace')
    out = (r/'replay.txt').read_text('utf8').strip().splitlines()
    require(out[-1]=='Kernel replay passed' and 'Project modules 58' in out and
            'Modules with private parts 58' in out and 'Axioms ['+', '.join(AXIOMS)+']' in out, 'replay')
    require('Distinct project declarations '+str(sum(int(t[1]) for t in trace)) in out, 'declarations')
    require({line[17:] for line in out if line.startswith('Replayed theorem ')}==TARGETS, 'targets')
    verify_raw(r/'raw','4.35.0',ledger[a['geometry_unit']]['object'])
    raw = read(r/'raw/raw.json')
    unit, = [g for g,src in plan.items() if 'SingularHomology' in src]
    require(raw['cycle_module_sha256']==ledger[unit]['object'], 'cycle module')
    slot, = [g for g,src in plan.items() if 'TilePack' in src]
    require(raw['slot_module_sha256']==ledger[slot]['object'], 'list indexing module')
    for n,k in [('Cycle','cycle'), ('API','api'), ('Slot','slot')]:
        require(raw[k+'_check_sha256']==digest(ROOT/'validation'/('Check435'+n+'.lean')), n)
    require(read(d/'source-review/signatures.json')['blocking']==0, '4.35 changes')
    diff=read(d/'source-review/changes.json')
    require(len(diff['protected_declarations'])==58 and
            diff['full_diff_sha256']==digest(d/'source-review/port.diff'), '4.35 source diff')
    print('4.35.0 records agree for 543 files, 58 complete modules and eight theorem targets.')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--only', choices=['414','435'])
    options=parser.parse_args()
    if options.only!='435':
        verify414(EVIDENCE/'clean414')
        verify_prisms('414')
    if options.only!='414':
        verify435(EVIDENCE/'clean435')
        verify_prisms('435')
