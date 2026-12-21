# Rebuild the 990 tensor tomography modules on a Mac

Keep `tensor-tomography-local-AB.zip` zipped beside `clean-build.sh`.
In Terminal, change to that folder. Use Python 3.9 or newer. The build
also needs Git and the macOS command line tools. If the ZIP is elsewhere,
append its path to the command.

## Inspect the archive

```sh
bash clean-build.sh --inspect
```

This verifies the ZIP, source manifest, import order and saved reports.
The final line begins with `INSPECTION ONLY`. The PASS messages in
this mode come from earlier checks.

## Choose one build

For an independent run on a second Mac, use

```sh
bash clean-build.sh --build
```

This downloads a private copy of Elan and Lean 4.19.0, checks out
Mathlib and fetches the external library cache. It needs internet access.
Leave Terminal open and the computer awake.

If you already have Lean 4.19.0 and a built Mathlib checkout, replace
the example path below with that checkout's directory and use

```sh
MATHLIB_DIR="/path/to/mathlib" bash clean-build.sh --local
```

Both modes require Mathlib commit
`c44e0c8ee63ca166450922a373c7409c5d26b00b`. Both start from a new
extraction without project objects, check the Lean search path and run
the archive's own `verify.py build`. The first 967 modules cover the
global development. The final 23 add the local theorems.

## Confirm the result

Look for `CLEAN BUILD PASSED` at the end. This requires 990 new module
objects, the project dependency audit, the separate checks of Theorems A
and B and a successful Lean kernel replay. The replay covers safe
declarations and counts skipped unsafe or partial entries separately.

Each invocation prints a fresh run directory under your home directory.
Keep its `build.log` and `LocalAB/Certificates/` for the new results.
`LocalAB/Verification/` holds the saved reports shipped with the ZIP.
If a run stops early, see `build.log`. A new invocation starts over.

The local results cover all ranks in Riemannian coordinates for
dimensions at least two. The global result concerns smooth tensors of
all ranks in ball coordinates for dimensions at least three. For the
precise scope and the names of the Lean declarations, see the archive's
`LocalAB/README.md` and Section 8 of the companion manuscript.

The expected SHA-256 of the original ZIP is
`cee0dbf2fe741011b2babf0eeba0932e5aeecb3638610582770542e3cb03314a`.
Recompressing the files can change this value.

## Check the global declarations separately

The 990-module replay already includes all global modules. For a fresh
copy of the three printed global statements and a second replay, keep
the older all-ranks ZIP beside the helper. From the directory containing
`replay-global.py`, replace the path in the first command with the
run directory printed by the successful build.

```sh
run="$HOME/TT-990.XXXXXXXX"
python3 -I -u replay-global.py "$run/LocalAB" tensor-tomography-all-ranks.zip
```

For a build made with `--local`, first export the same `MATHLIB_DIR`
that you used for that build. Otherwise the script uses the Mathlib
installation inside the run directory.

The script checks the global source ZIP, compares the 967 shared source
files and their order, and copies their newly generated objects to a
fresh extraction. The original global verifier checks its examples,
prints the kernel equivalence and the tensor and scalar injectivity
statements, audits dependencies and replays those modules in Lean.
This uses the same fresh compilation for both replays. The script
compares all six local and five global reports with those in the ZIPs.
If the text differs, inspect the comparison and logs before interpreting
the difference. The comparison is separate from the kernel verdict.

Find the global statements in
`$run/global-replay/tensor-tomography-all-ranks/Certificates/statements.txt`.
The script expects a new `global-replay` directory for each run. The
all-ranks ZIP has SHA-256
`0550a5bf6e508c00dd9167d93ad39c26239a43d57ca410f72e756d715ec9ee1f`.
