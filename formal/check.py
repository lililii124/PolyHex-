"""Check the PolyHex modules from source with a clean Lean search path."""
from ast import literal_eval
from pathlib import Path
import argparse
import os
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
MODULES = {'Parity': 7, 'Boundary': 5, 'Gluing': 17, 'Turns': 11, 'Projective': 12, 'Weights': 9}

def compare_tables():
    digits = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZa"
    tex = (HERE.parent/'paper/newtables.tex').read_text(encoding='utf-8-sig')
    lean = (HERE/'Gluing.lean').read_text(encoding='utf-8-sig')
    for name in ('PA','TA','TB'):
        block = tex.split('% BEGIN '+name)[1].split('% END '+name)[0]
        words = block.split(r'\begin{verbatim}')[1].split(r'\end{verbatim}')[0].split()
        decoded = [tuple(digits.index(c) for c in w) for w in words]
        match = re.search(r'def '+name+r' : List Tet :=\s*(\[.*?\])',lean,re.S)
        if match is None or literal_eval(match.group(1)) != decoded:
            raise ValueError('Table mismatch for '+name)
        print(name,len(decoded),'entries match the manuscript.')

def check(lean,verbose):
    compare_tables()
    print(subprocess.check_output([lean,'--version'],text=True).strip())
    with tempfile.TemporaryDirectory(prefix='polyhex-lean-') as d:
        env = dict(os.environ,LEAN_PATH=d)
        for name,n in MODULES.items():
            code = (HERE/(name+'.lean')).read_text(encoding='utf-8-sig')
            if re.search(r'\b(?:sorry|admit|axiom|native_decide|unsafe)\b',code):
                raise ValueError('Inspect untrusted declaration in '+name)
            result = subprocess.run([lean,'-o',str(Path(d)/(name+'.olean')),name+'.lean'],
                cwd=HERE,env=env,encoding='utf-8',capture_output=True)
            report = result.stdout+result.stderr
            hits = [line for line in report.splitlines() if 'does not depend on any axioms' in line]
            if verbose or result.returncode or len(hits)!=n:
                print(report)
            if result.returncode or len(hits)!=n or 'depends on axioms' in report:
                raise SystemExit('Failed: '+name)
            print(name,n,'declarations checked without axiom dependencies.',flush=True)
    print('Total:',sum(MODULES.values()),'selected declarations. The complete meshing theorem remains informal.')

if __name__=='__main__':
    args=argparse.ArgumentParser(description=__doc__)
    args.add_argument('--lean',default='lean')
    args.add_argument('--verbose',action='store_true')
    options=args.parse_args()
    check(options.lean,options.verbose)
