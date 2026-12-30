"""Clean build, goal checks and kernel replay with the bundled Lean tools."""
import os
import hashlib
import subprocess
import sys
import tempfile
import time
from pathlib import Path

modules = "Basic Enum Ring Layout Cuts Hitting Trees Degree Glue Cert Assembly FamilySix Specification Linial6".split()
root = Path(__file__).resolve().parent
lean = sys.argv[1] if len(sys.argv) > 1 else "lean"
if Path(lean).is_file():
    lean = str(Path(lean).resolve())
subprocess.run([lean, "--version"], cwd=root, check=True)
version = subprocess.check_output([lean, "--short-version"], cwd=root, text=True).strip()
if version != "4.19.0":
    sys.exit(f"Expected Lean 4.19.0, got {version}")

flags = ["-t", "0", "-DwarningAsError=true"]
print("Lean options:", *flags, flush=True)


def archived_graphs(env):
    """Compare Lean's relation with both original graph.edges files (CRLF)."""
    baseline = {
        15: '310e8443dafcbf40d0f6a8484ba18e72f80f7bea0b38e97597ed24ea49162f33',
        21: 'ba31f555b5d107db562e06d1f7234ac00da5c98d700490c7fd355310368b6c47',
    }
    raw = subprocess.check_output([lean, *flags, '--run', 'audit/Export.lean'],
                                  cwd=root, env=env)
    graphs = {m: [] for m in baseline}
    for line in raw.decode('ascii').splitlines():
        m, u, v = map(int, line.split())
        if m not in graphs or not 0 <= u < v < 37*m:
            raise ValueError('Unexpected edge ' + line)
        graphs[m].append((u, v))
    for m, edges in graphs.items():
        data = ''.join(f'{u} {v}\r\n' for u, v in edges).encode('ascii')
        digest = hashlib.sha256(data).hexdigest()
        if digest != baseline[m] or len(edges) != 111*m or edges != sorted(set(edges)):
            raise ValueError(f'Graph mismatch for m={m}')
        print(f'Archive match: m={m}, n={37*m}, edges={len(edges)}, SHA256={digest}', flush=True)


def run(env, label, *args):
    print(f"Checking {label}", flush=True)
    start = time.monotonic()
    proc = subprocess.run([lean, *flags, *args], cwd=root, env=env)
    print(f"  exit={proc.returncode} elapsed={time.monotonic()-start:.2f}s", flush=True)
    if proc.returncode:
        sys.exit(proc.returncode)


with tempfile.TemporaryDirectory(prefix="linial6-") as output:
    env = dict(os.environ, LEAN_PATH=output)
    for name in modules:
        run(env, name, "-o", str(Path(output) / (name + ".olean")), name + ".lean")
    run(env, "degree-six targets, boundary cases and leaf definition", "audit/Targets.lean")
    run(env, "kernel replay and axiom allowlist", "--run", "audit/Replay.lean", *modules)
    archived_graphs(env)
    subprocess.run([sys.executable, "-I", "-B", "make_block.py", "--check"], cwd=root, check=True)
print("All modules, target checks, kernel replay and axiom checks passed.")
