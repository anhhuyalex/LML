"""Apply the folder split to a checkout: python3 apply_moves.py CHECKOUT [--names-only]

Without --names-only it also moves the files (git mv; a file that is already moved is skipped).
With --names-only it only rewrites the module names and paths in the text files, for a branch
that has merged the moves but still has its own new files with old import lines.
"""
import pathlib, re, subprocess, sys
root = pathlib.Path(sys.argv[1]).resolve()
table = [l.split('\t') for l in (pathlib.Path(__file__).parent/'moves.tsv').read_text().splitlines()]
path = lambda m: m.replace('.', '/')
if '--names-only' not in sys.argv:
    for a, b in table:
        src, dst = root/(path(a)+'.lean'), root/(path(b)+'.lean')
        if not src.exists():
            print('skipped (not there):', a); continue
        dst.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(['git', '-C', str(root), 'mv', str(src), str(dst)], check=True)
new = {}
for a, b in table:
    new[a] = b
    pa, pb = path(a), path(b)
    for cut in ('', 'LeanMachineLearning/', 'LeanMachineLearning/ForMathlib/'):
        new[pa[len(cut):]+'.lean'] = pb[len(cut):]+'.lean'
# a module name must not be followed by a further name part; a path must not be preceded by one
rx = re.compile(r"(?<![\w./])(LeanMachineLearning\.ForMathlib(?:\.\w+)+)(?![\w])|(?<!\w)((?:\w+/)+\w+\.lean)\b")
def sub(m):
    if m.group(1): return new.get(m.group(1), m.group(0))
    before = m.string[max(0, m.start()-30):m.start()]
    if re.search(r"(Tau ?Ceti|Statlib|Mathlib)\b[^.;]*$", before): return m.group(0)   # their own files
    p = m.group(2)
    if p in new: return new[p]
    for i in range(len(p)):              # a longer path that ends in a known one, e.g. LML/Lean...
        if p[i] == '/' and p[i+1:].startswith('LeanMachineLearning/') and p[i+1:] in new:
            return p[:i+1]+new[p[i+1:]]
    return p
def sort_imports(text):                  # the root module: keep its import block sorted
    ls = text.split('\n'); ix = [i for i, l in enumerate(ls) if re.match(r'(public )?import ', l)]
    if ix and ix == list(range(ix[0], ix[-1]+1)):
        ls[ix[0]:ix[-1]+1] = sorted(ls[ix[0]:ix[-1]+1])
    return '\n'.join(ls)
files = subprocess.run(['git', '-C', str(root), 'ls-files', '-co', '--exclude-standard'], capture_output=True, text=True, check=True).stdout.splitlines()
n = 0
for f in files:
    p = root/f
    if p.suffix not in {'.lean', '.md', '.tex', '.txt', '.py', '.sh', '.yml', '.toml', '.json', '.typ'} or p.is_symlink() or not p.is_file(): continue
    if '/literature/' in f or 'source_text' in f: continue
    try: t = p.read_text()
    except UnicodeDecodeError: continue
    u = rx.sub(sub, t)
    if f == 'LeanMachineLearning.lean' and u != t: u = sort_imports(u)
    if u != t: p.write_text(u); n += 1
print(n, 'files with rewritten names')
