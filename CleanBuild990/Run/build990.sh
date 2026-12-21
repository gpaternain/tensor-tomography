#!/bin/bash
set -eu -o pipefail
umask 077
echo "UTC start $(date -u '+%Y-%m-%dT%H:%M:%SZ')"
uname -sm
python3 --version
git --version
python3 -I -u - <<'PY'
import os, hashlib, zipfile, subprocess, sys
from pathlib import Path
def check(ok,why):
    if not ok: sys.exit(why)
def digest(b): return hashlib.sha256(b).hexdigest()
def cmd(*args): return subprocess.check_output(args,cwd='mathlib',text=True).strip()
root=Path.cwd()
for lib,h,d,cnt in [('local-AB','cee0dbf2fe741011b2babf0eeba0932e5aeecb3638610582770542e3cb03314a','LocalAB',990),('all-ranks','0550a5bf6e508c00dd9167d93ad39c26239a43d57ca410f72e756d715ec9ee1f','tensor-tomography-all-ranks',967)]:
    arc=Path('tensor-tomography-'+lib+'.zip')
    check(digest(arc.read_bytes())==h,'Archive digest mismatch')
    print(f'{arc}  SHA-256 {h}')
    project=Path(d)
    check(not project.exists(),'Extraction dir not empty')
    with zipfile.ZipFile(arc) as z:
        for p in z.namelist():
            check(p.startswith(d+'/') and '..' not in Path(p).parts and not p.endswith(('.olean','.ilean','.o','.so','.dylib','.a')),'Invalid or compiled input')
        z.extractall()
    check(not (project/'Certificates').exists() and not any(project.rglob('*.olean')), 'Prebuilt project files')
    names=(project/'modules.txt').read_text().splitlines()
    check(len(names)==len(set(names))==cnt,'Module count')
    listed={}
    for line in (project/'SHA256SUMS').read_text().splitlines():
        sha,name=line.split('  ',1)
        check(digest((project/name).read_bytes())==sha,'Hash mismatch: '+name)
        listed[name]=sha
    check(set(listed)=={str(i.relative_to(project)) for i in project.rglob('*') if i.is_file()}-{'SHA256SUMS'}, 'Manifest coverage')
    print(d,'fresh extraction,',cnt,'modules,',len(listed),'files verified, zero compiled files.')
local=Path('LocalAB')
globalproof=Path('tensor-tomography-all-ranks')
allnames=(local/'modules.txt').read_text().splitlines()
check(allnames[:967]==(globalproof/'modules.txt').read_text().splitlines(),'Module order')
check(all((local/'src'/(n+'.lean')).read_bytes()==(globalproof/'src'/(n+'.lean')).read_bytes() for n in allnames[:967]),'Global sources mismatch')
print('First 967 sources identical to all-ranks release, 23 additional local modules.')
check(cmd('git','rev-parse','HEAD')=='c44e0c8ee63ca166450922a373c7409c5d26b00b','Mathlib revision')
check(cmd('git','status','--porcelain','--untracked-files=no')=='','Mathlib checkout modified')
check('LEAN_PATH' not in os.environ,'Unexpected inherited Lean path')
locations=[(root/'mathlib'/p).resolve() for p in cmd('lake','env','printenv','LEAN_PATH').split(os.pathsep)]
for loc in locations:
    check((root/'mathlib') in loc.parents or (root/'.elan') in loc.parents,'Unexpected external environment')
    print('External path:',loc.relative_to(root))
    check(not any((loc/(n+'.olean')).exists() for n in allnames),'Prebuilt TT module in Lean path')
print('No project modules found on the external import path.')
PY
cd LocalAB
python3 -I -u verify.py prereqs
test ! -e Certificates
echo "Starting unmodified verify.py build $(date -u '+%Y-%m-%dT%H:%M:%SZ')"
python3 -I -u verify.py build
echo "Archive build finished $(date -u '+%Y-%m-%dT%H:%M:%SZ')"

