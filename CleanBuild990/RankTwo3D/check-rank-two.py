#!/usr/bin/env python3
"""Check the two three-dimensional rank-two specializations after a clean build."""
import os
from pathlib import Path
import subprocess
import sys

if len(sys.argv)!=2:
    sys.exit("Usage: python3 -I check-rank-two.py /path/to/built/LocalAB")
p=Path(sys.argv[1]).resolve()
here=Path(__file__).resolve().parent
sys.path.insert(0,str(p))
import verify
if verify.HERE!=p:
    sys.exit("Expected LocalAB verifier")
verify.check_files()
modules,external=verify.graph()
if len(modules)!=990 or not all((p/'Certificates'/(n+'.olean')).is_file() for n in modules):
    sys.exit("Complete the clean build first.")
settings=verify.environment(external)
subprocess.run(['lean','-j3','-DwarningAsError=true',str(here/'RankTwo3D.lean')],check=True,**settings)
print('PASS. Both specializations compiled.')
