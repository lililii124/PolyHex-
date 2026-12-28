"""Use Lean's standard module setup for public imports.

Only the compiler uses these lookup paths. Kernel replay always reads all
three olean parts and the full project proof terms in a fresh process.
"""
from pathlib import Path
from hashlib import sha256
import json, os, subprocess, re, importlib.util, inspect

PARTS=('.olean','.olean.server','.olean.private','.ir.sig','.ir')

def client_body(body):
    """Use the same visibility and import modes for standalone audit clients."""
    # Only in the proof of simple connectedness of the sample prisms.
    body=body.replace('Set.mem_setOf_eq','Set.mem_ofPred_eq')
    body=body.replace('letI : ContractibleSpace','let : ContractibleSpace')
    lines=body.splitlines(keepends=True)
    imports=[]
    while lines and lines[0].startswith('import '):
        imports.append('public '+lines.pop(0))
    if not imports:raise ValueError('client has no initial imports')
    return 'module\n'+''.join(imports)+'@[expose] public section\n'+''.join(lines)

def client(lean,env,source,*,label,project=None,names=()):
    """Elaborate an external client against the public module interfaces."""
    from tools.serial import run435
    name=source.stem
    wd=source.parent
    local=wd if project is None else project
    env=dict(env,LEAN_PATH=os.pathsep.join([str(local),env['LEAN_PATH']]),
             LEAN_SYSROOT=str(lean.parents[1]))
    index=setup(lean,env)
    for n in names:
        if n in index:raise ValueError('external module shadowing '+n)
        index[n]=[[(local/(n+'.olean')).as_posix()],
                  [(local/(n+ext)).as_posix() for ext in ['.ir.sig','.ir']]]
    header=wd/(name+'.setup.json')
    header.write_bytes(json.dumps(dict(name=name,isModule=True,importArts=index,options={},
                                      dynlibs=[],plugins=[])).encode())
    try:
        cmd=[lean,'-j1','-DwarningAsError=true','--setup',header.name]
        if project is None:
            cmd.extend(['-o',name+'.olean'])
        return run435([*cmd,source.name],label=label,cwd=wd,env=env)
    finally:
        header.unlink(missing_ok=True)

def expose(source, names):
    """Export only listed helpers used inside exposed declarations."""
    for n in names:
        source,k=re.subn(r'(?m)^((?:noncomputable )?)private ((?:noncomputable )?(?:def|abbrev|structure|inductive|theorem|lemma) '+re.escape(n)+r'(?=\s|$))',r'\1\2',source)
        if k!=1: raise ValueError(('ambiguous visibility edit',n,k))
    return source

def parts(folder,n):
    result={}
    for ext in PARTS:
        p=folder/(n+ext)
        if not p.is_file():return {}
        result[p.name]=sha256(p.read_bytes()).hexdigest()
    return result

def setup(lean,env):
    result={}
    # The first LEAN_PATH entry is the local object directory.
    for directory in [*map(Path,env['LEAN_PATH'].split(os.pathsep)[1:]),lean.parents[1]/'lib/lean']:
        for p in directory.rglob('*.olean'):
            name='.'.join(p.relative_to(directory).with_suffix('').parts)
            if name in result: raise ValueError('Duplicate library module '+name)
            ir=[f.as_posix() for f in (p.with_suffix('.ir.sig'),p.with_suffix('.ir')) if f.is_file()]
            result[name]=[[p.as_posix()],ir]
    return result

def run(lean,env,cwd,source,output,log,arts,parents):
    name=source.stem
    index=arts.copy()
    for n in parents:
        if n in index: raise ValueError('External module shadowing '+n)
        index[n]=[[(output.parent/(n+'.olean')).as_posix()],
                  [(output.parent/(n+ext)).as_posix() for ext in ['.ir.sig','.ir']]]
    header=cwd/(name+'.setup.json')
    header.write_bytes(json.dumps(dict(name=name,isModule=True,importArts=index,options={},
                                      dynlibs=[],plugins=[])).encode())
    cmd=[lean,'-j1','--setup',header.name,'-o',output,source.name]
    gate=os.environ.get('TOPP_MEMORY_GATE')
    opts=dict(cwd=cwd,env=env,stdout=log,stderr=subprocess.STDOUT)
    try:
        if gate:
            spec=importlib.util.spec_from_file_location('shared_memory_gate',gate)
            q=importlib.util.module_from_spec(spec)
            spec.loader.exec_module(q)
            if hasattr(q,'guarded_run') and 'strict' in inspect.signature(q.guarded_run).parameters:
                cap=float(os.environ.get('TOPP_MODULE_LIMIT',2.5))
                if name=='PolyHexPrelude001':cap=min(cap,1.25)
                return q.guarded_run(cmd,name=os.environ.get('TOPP_JOB','geometry')+'-module',
                                    light=False,cap=cap,strict=True,**opts)
        from serial import turn
        with turn(8192):
            return subprocess.run(cmd,**opts)
    finally:
        header.unlink(missing_ok=True)
