#!/usr/bin/env python3
"""Rerun the 967-module global report using only objects from a completed 990-module build."""
import hashlib, os, shutil, subprocess, sys, datetime, re, zipfile
from pathlib import Path

def check(condition, why):
    if not condition:
        sys.exit(why)
def now():
    return datetime.datetime.now(datetime.timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ')
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def check_archive(p):
    for line in (p/'SHA256SUMS').read_text().splitlines():
        digest, name = line.split('  ', 1)
        check(sha(p/name)==digest, 'File differs from archive manifest: '+name)
def compare(p,num):
    verify=p/'Verification'
    cert=p/'Certificates'
    names=(p/'modules.txt').read_text().splitlines()
    objs={f.stem for f in cert.glob('*.olean') if f.is_file() and not f.is_symlink() and f.stat().st_size}
    check(len(objs)==len(names)==num and objs==set(names),'Compiled object list mismatch')
    for name,msg in [('dependencies.log','PASS. All project dependencies checked.'),
                     ('replay.log','PASS. Lean kernel replay completed.')] + ([('local-dependencies.log','PASS. Local proof dependencies verified.')] if num==990 else []):
        check((cert/name).read_text().splitlines()[-1:]==[msg], 'Missing result '+name)
    check(re.findall(r'^Input (\w+) ', (cert/'replay.log').read_text(), re.M)==names,'Incomplete replay')
    check_archive(p)
    reports=sorted(f.name for f in verify.iterdir() if f.is_file())
    check(len(reports)==(6 if num==990 else 5),'Unexpected number of reports')
    matched=True
    for name in reports:
        ok=sha(cert/name)==sha(verify/name)
        matched=matched and ok
        print(num,name,'IDENTICAL' if ok else 'DIFFERS',sha(cert/name),flush=True)
    print('Reports match byte for byte.' if matched else 'Review report differences.',flush=True)
    return matched

def main():
    if len(sys.argv)!=3:
        sys.exit('Usage: python3 -I -u replay-global.py /path/to/built/LocalAB /path/to/tensor-tomography-all-ranks.zip')
    project=Path(sys.argv[1]).resolve()
    archive=Path(sys.argv[2]).resolve()
    print('Global verification begins',now())
    check(sha(archive)=='0550a5bf6e508c00dd9167d93ad39c26239a43d57ca410f72e756d715ec9ee1f','Expected the pinned global ZIP')
    localmatch=compare(project,990)
    dest=project.parent/'global-replay'
    dest.mkdir(exist_ok=False)
    with zipfile.ZipFile(archive) as z:
        z.extractall(dest)
    globalp=dest/'tensor-tomography-all-ranks'
    check_archive(globalp)
    names=(globalp/'modules.txt').read_text().splitlines()
    check(names==(project/'modules.txt').read_text().splitlines()[:967], 'Global module order mismatch')
    check(not (globalp/'Certificates').exists() and not any(globalp.rglob('*.olean')), 'Expected a fresh global archive')
    for n in names:
        f=Path('src')/(n+'.lean')
        check(sha(project/f)==sha(globalp/f),'Global source mismatch '+n)
    print('Confirmed identical global source files and order. Copying the first 967 freshly built objects.',flush=True)
    c=globalp/'Certificates'
    c.mkdir()
    for n in names:
        obj=project/'Certificates'/(n+'.olean')
        new=c/obj.name
        shutil.copyfile(obj,new)
        check(sha(obj)==sha(new),'Object mismatch '+n)
    env=os.environ.copy()
    env['MATHLIB_DIR']=str(Path(env.get('MATHLIB_DIR',project.parent/'mathlib')).expanduser().resolve())
    for variable in ('LEAN_PATH','LEAN_SYSROOT','LEAN_SRC_PATH','ELAN_TOOLCHAIN','LAKE_HOME','LAKE_PACKAGES_DIR'):
        env.pop(variable,None)
    subprocess.run([sys.executable,'-I','-u','verify.py','replay'],cwd=globalp,check=True,env=env)
    globalmatch=compare(globalp,967)
    check(localmatch and globalmatch, 'Review differences in the archived and regenerated reports.')
    print('All 11 regenerated reports match the archive reports byte for byte.')
    print('Global verification completed',now())
if __name__=='__main__':
    main()

