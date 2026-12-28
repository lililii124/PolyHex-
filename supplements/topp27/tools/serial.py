"""Serialize Lean processes on this machine and leave headroom for other work."""
import os,time,ctypes,importlib.util
from contextlib import contextmanager
if os.name == 'nt':
    from ctypes import wintypes as w
    win=ctypes.WinDLL('kernel32',use_last_error=True)
    win.CreateMutexW.restype=w.HANDLE
    win.CreateMutexW.argtypes=[w.LPVOID,w.BOOL,w.LPCWSTR]
    win.WaitForSingleObject.argtypes=[w.HANDLE,w.DWORD]
    win.WaitForSingleObject.restype=w.DWORD
    win.ReleaseMutex.argtypes=[w.HANDLE]
    win.CloseHandle.argtypes=[w.HANDLE]
    class Stats(ctypes.Structure):
        _fields_=[('size',w.DWORD),('load',w.DWORD)]+[(n,ctypes.c_ulonglong) for n in 'abcdefg']
def memory():
    if os.name !='nt':return 100000
    info=Stats()
    info.size=ctypes.sizeof(info)
    if not win.GlobalMemoryStatusEx(ctypes.byref(info)):raise ctypes.WinError(ctypes.get_last_error())
    return min(info.b,info.d)/(1024**2)
@contextmanager
def local_turn(limit=2400):
    if os.name!='nt':
        yield
        return
    h=win.CreateMutexW(None,False,'Local\\PolyHexTOPP27Lean')
    if not h:raise ctypes.WinError(ctypes.get_last_error())
    try:
        while True:
            while memory()<limit:time.sleep(4)
            r=win.WaitForSingleObject(h,0xffffffff)
            if r not in (0,128):raise RuntimeError(r)
            if memory()>=limit:break
            win.ReleaseMutex(h)
        try: yield
        finally: win.ReleaseMutex(h)
    finally: win.CloseHandle(h)

@contextmanager
def turn(limit=2400):
    gate=os.environ.get('TOPP_MEMORY_GATE')
    if not gate:
        with local_turn(limit):
            yield
        return
    spec=importlib.util.spec_from_file_location('shared_memory_gate',gate)
    q=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(q)
    # Only this operator-supplied path activates the shared workstation queue.
    light=limit<=2500
    cost=.65 if light else max(6.25,limit/1024-1.75)
    with q.slot(os.environ.get('TOPP_JOB','local-geometry'),cost,light=light):
        with local_turn(limit):
            yield

def run414(argv, *, replay=False, **kwargs):
    """Run a single 4.14 step, optionally inside the operator's Windows job."""
    import subprocess
    gate=os.environ.get('TOPP_MEMORY_GATE')
    cap=os.environ.get('TOPP_BASE_LIMIT')
    if gate and cap:
        single=os.environ.get('TOPP_LEAN414_FILE_GATE')
        if single and not replay and '-o' in argv:
            gate=single
        spec=importlib.util.spec_from_file_location('shared_memory_gate',gate)
        q=importlib.util.module_from_spec(spec)
        spec.loader.exec_module(q)
        label=os.environ.get('TOPP_JOB','geometry')+('-replay414' if replay else '-base')
        if replay:
            cap=os.environ.get('TOPP_REPLAY414_LIMIT','1.4')
        if kwargs.get('stdout') == subprocess.PIPE:
            if kwargs.get('stderr')!=subprocess.STDOUT:raise ValueError('use merged diagnostics')
            kwargs.pop('stdout')
            kwargs.pop('stderr')
            kwargs['capture_output']=True
            result=q.guarded_run(argv,name=label,light=not replay,cap=float(cap),strict=True,**kwargs)
            result.stdout+=result.stderr
            return result
        return q.guarded_run(argv,name=label,light=not replay,cap=float(cap),strict=True,**kwargs)
    with turn(8192 if replay else 2400):
        return subprocess.run(argv,**kwargs)

def run435(argv, *, label, cwd, env, full=False):
    """Run a single 4.35 check or replay. Keep all diagnostics for verification."""
    import subprocess
    gate=os.environ.get('TOPP_MEMORY_GATE')
    if gate:
        spec=importlib.util.spec_from_file_location('shared_memory_gate',gate)
        q=importlib.util.module_from_spec(spec)
        spec.loader.exec_module(q)
        cap=float(os.environ.get('TOPP_REPLAY435_LIMIT','6.25') if full
                  else os.environ.get('TOPP_MODULE_LIMIT','2.5'))
        # Large Windows jobs reserve the full commit estimate. The queue's
        # reduced-commit mode is limited to jobs capped at 2.5 GiB or less.
        result=q.guarded_run(argv,name=os.environ.get('TOPP_JOB','geometry')+'-'+label,
                             cap=cap,light=False,strict=cap<=2.5,guard_ram=5.25,guard_commit=5.25,
                             cwd=cwd,env=env,capture_output=True)
        result.stdout+=result.stderr
        return result
    with turn(9216 if full else 8192):
        return subprocess.run(argv,cwd=cwd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
