"""Validate the completed subset of two local builds and emit a portable snapshot.

The full-build receipts are generated separately. Zero skipped entries in this
snapshot means the files on disk matched both ledgers, not that replay passed.
"""
import argparse, json, sys
from pathlib import Path
from hashlib import sha256
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from tools.replay435.coverage435 import sources, read_object as read, require

def digest(path):
    h=sha256()
    with path.open("rb") as f:
        for b in iter(lambda:f.read(1<<16),b""):
            h.update(b)
    return h.hexdigest()

def snapshot(v14,v35,port):
    objects=read(ROOT/'evidence/combined/objects.json')
    source={row['name']:row['sha256'] for row in read(ROOT/'baseline/formal/audit-report.json')['modules']}
    ledger=read(v14/'ledger.json')
    require(ledger.keys()<=source.keys() and len(source)==519,'baseline module inventory')
    for n,h in ledger.items():
        require(h==objects[n]==digest(v14/'olean'/(n+'.olean')),n+' 4.14 object')
        require(source[n]==digest(v14/'src'/(n+'.lean'))==digest(ROOT/'baseline/formal'/(n+'.lean')),n+' source')
    plan=ROOT/'tools/compact435.json'
    groups=read(plan)
    check=sources(ROOT,plan,port,v35/'src',list(groups))
    rows=read(v35/'ledger.json')
    require(rows.keys()<=groups.keys(),'unexpected 4.35 module')
    files={}
    for n,row in rows.items():
        require(row['record']['source']==digest(v35/'src'/(n+'.lean')),n+' source')
        log=v35/'logs'/(n+'.txt')
        require(row['log']==digest(log),n+' log')
        text=log.read_text('utf8')
        require('sorryAx' not in text and ': error' not in text,n+' diagnostics')
        require(row['record']['imports']=={k:rows[k]['object'] for k in check['parents'][n]},n+' imports')
        names={n+ext for ext in ('.olean','.olean.private','.olean.server','.ir','.ir.sig')}
        require(set(row['parts'])==names and row['parts'][n+'.olean']==row['object'],n+' object list')
        for part in names:
            require(row['parts'][part]==digest(v35/'olean'/part),part)
        files[n]={f:check['source_sha256'][f] for f in groups[n]}
    return {'status':'Checkpoint hashes only. See independent kernel logs for replay status.',
            'original_version':'8fe17ddfab4b0023354323992360499fb28b931d',
            'lean414':{'matched_replayed_objects':len(ledger),'total':519,'object_sha256':ledger},
            'lean435':{'files':sum(map(len,files.values())),'total':543,'units':len(rows),
                       'source_sha256':files,'ledger':rows}}

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--v14',type=Path,default=ROOT/'work/v414')
    p.add_argument('--v35',type=Path,default=ROOT/'work/mod435')
    p.add_argument('--port',type=Path,default=ROOT/'work/port435/src')
    p.add_argument('--out',required=True,type=Path)
    a=p.parse_args()
    obj=snapshot(a.v14,a.v35,a.port)
    a.out.write_bytes((json.dumps(obj,indent=2,sort_keys=True)+'\n').encode())
    print('4.14 matched',obj['lean414']['matched_replayed_objects'],'of 519. 4.35 verified',
          obj['lean435']['files'],'source hashes in',obj['lean435']['units'],'compiled units.')
