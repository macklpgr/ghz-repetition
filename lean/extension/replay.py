"""Build the proof modules offline, including only the prerequisite modules that are used."""
import sys, os, pathlib, re, subprocess, tempfile
P=pathlib.Path
here=P(__file__).resolve().parent
pkgs=P(sys.argv[1]).resolve()
dep=here.parent/'supplement'
lean=os.environ.get('LEAN_BIN',str(P.home()/'.elan/toolchains/leanprover--lean4---v4.37.1/bin/lean'))
version=subprocess.check_output([lean,'--version'],text=True).strip()
if not version.startswith('Lean (version 4.37.1,'):raise RuntimeError(version)
print(version,flush=True)
libs=sorted(p for p in pkgs.glob('*/.lake/build/lib/lean') if p.is_dir())
if not (pkgs/'mathlib/.lake/build/lib/lean').is_dir():raise ValueError('provide a built .lake/packages directory')
if not (dep/'GHZCrossing.lean').is_file():
 raise RuntimeError("Missing the sibling crossing supplement")
if not all((here/name).is_file() for name in ('MainRate.lean','GameCompletion.lean','LossLimit.lean')):
 raise RuntimeError("Incomplete GHZ extension")
revision=subprocess.check_output(['git','-C',str(pkgs/'mathlib'),'rev-parse','HEAD'],text=True).strip()
if revision!='58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf':
 raise RuntimeError('Expected mathlib 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf')
seen=set()
def check(p):
 if p in seen:return
 seen.add(p)
 if not re.fullmatch('[A-Za-z][A-Za-z0-9_]*',p.stem):raise ValueError(p)
 dependencies=[]
 for m in re.findall(r'^\s*(?:public\s+)?import\s+([A-Za-z]\w*)\s*$',p.read_text(),re.M):
  for d in (here,dep):
   q=d/(m+'.lean')
   if q.is_file():
    check(q);dependencies.append(build/(q.stem+'.olean'));break
 out=build/(p.stem+'.olean')
 if out.exists() and all(x.stat().st_mtime_ns<out.stat().st_mtime_ns for x in dependencies+[p]):return
 print('Checking',p.parent.name+'/'+p.name,flush=True)
 subprocess.run([lean,'-j1','-DwarningAsError=true','-o',str(out),p.name],cwd=p.parent,check=True)
with tempfile.TemporaryDirectory() as tmp:
 build=P(tmp)
 os.environ.update(LEAN_PATH=os.pathsep.join(map(str,[build]+libs)),LEAN_NUM_THREADS='1')
 for p in sorted(here.glob('*.lean')):check(p)
 export=build/'ghz.export'
 names=['TaggedGame.repetition','TaggedGame.success_bound','TaggedGame.with_shared_randomness',
        'TaggedGame.optimum','GHZCross.twoLosses','GHZCross.Cert.threeLetter','GHZCross.auxiliaryLoss','GHZCross.vanishingLosses']
 bin_dir=P(subprocess.check_output([lean,'--print-prefix'],text=True).strip())/'bin'
 print('Exporting',*names,flush=True)
 with export.open('wb') as f:
  subprocess.run([str(bin_dir/'leanexport'),'MainRate','--',*names],check=True,stdout=f)
 subprocess.run([str(bin_dir/'leanchecker'),'--from-export',str(export)],check=True)
