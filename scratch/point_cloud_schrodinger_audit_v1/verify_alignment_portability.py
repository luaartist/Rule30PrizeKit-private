#!/usr/bin/env python3
"""Independent Python reproduction of the bounded Wolfram alignment controls."""
from __future__ import annotations
import cmath,json,math,random
from pathlib import Path
ROOT=Path(__file__).resolve().parent
TOL=2e-12

def matvec(m,v):return [sum(a*b for a,b in zip(row,v)) for row in m]
def dotc(a,b):return sum(x.conjugate()*y for x,y in zip(a,b))
def projection(v):x,y,z,w=v;return [x+w/2,y+w/2,z+w/2]
def minors(a,b):return [a[i]*b[j]-a[j]*b[i] for i in range(len(a)) for j in range(i+1,len(a))]
def close(a,b,tol=TOL):return abs(a-b)<=tol*max(1,abs(a),abs(b))
def allclose(a,b):return len(a)==len(b) and all(close(x,y) for x,y in zip(a,b))
def rotation(i,j,angle):
 m=[[float(r==c) for c in range(4)] for r in range(4)];c=math.cos(angle);s=math.sin(angle)
 m[i][i]=c;m[j][j]=c;m[i][j]=-s;m[j][i]=s;return m
def matmul(a,b):return [[sum(a[i][k]*b[k][j] for k in range(len(b))) for j in range(len(b[0]))] for i in range(len(a))]

rng=random.Random(20261103);samples=[]
for _ in range(1000):
 p=[rng.uniform(-3,3) for _ in range(4)];theta=rng.uniform(-math.pi,math.pi);d=rng.uniform(1,5)
 if abs(d-p[3])<.1:d+=.5
 samples.append((p,theta,d))

checks={}
checks['rotation_norm_1000']=all(close(dotc(matvec(matmul(rotation(0,1,t),rotation(2,3,2*t)),p),matvec(matmul(rotation(0,1,t),rotation(2,3,2*t)),p)).real,dotc(p,p).real) for p,t,d in samples)
checks['linear_projection_formula_1000']=all(allclose(projection(p),[p[0]+p[3]/2,p[1]+p[3]/2,p[2]+p[3]/2]) for p,t,d in samples)
checks['central_ray_collinearity_1000']=all(max(map(abs,minors([d*x/(d-p[3]) for x in p[:3]],p[:3])))<TOL for p,t,d in samples)


for_scalar=[]
for p,t,d in samples:
 lam=rng.uniform(-4,4);time=rng.uniform(-4,4);phase=cmath.exp(-1j*lam*time)
 evolved=[phase*x for x in p]
 for_scalar.append(close(dotc(evolved,evolved),dotc(p,p)) and allclose(projection(evolved),[phase*x for x in projection(p)]))
checks['scalar_hamiltonian_norm_and_projection_1000']=all(for_scalar)

p=[1,1,1,1];energies=[0,1,2,3];time=math.pi/2
evolved=[cmath.exp(-1j*h*time)*x for h,x in zip(energies,p)]
basep=projection(p);evolvedp=projection(evolved);counter_minors=minors(basep,evolvedp)
checks['non_scalar_counterexample_not_collinear']=any(abs(x)>1e-12 for x in counter_minors)
checks['non_scalar_counterexample_norm_preserved']=close(dotc(evolved,evolved),dotc(p,p))

wolfram=json.loads((ROOT/'wolfram_alignment_results.json').read_text(encoding='utf-8'))
checks['wolfram_all_checks_passed']=wolfram['all_checks_passed'] is True
checks['wolfram_reports_no_source_bridge']=wolfram['source_defined_schrodinger_bridge'] is False
result={'python_version':__import__('sys').version,'sample_seed':20261103,'sample_count':len(samples),'checks':checks,'all_checks_passed':all(checks.values()),'counterexample':{'base_projected':[str(x) for x in basep],'evolved_projected':[str(x) for x in evolvedp],'minors':[str(x) for x in counter_minors]}}
(ROOT/'python_portability_results.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
print(json.dumps(result,indent=2))
raise SystemExit(0 if result['all_checks_passed'] else 1)
