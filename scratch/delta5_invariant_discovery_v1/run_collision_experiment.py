#!/usr/bin/env python3
"""Finite collision analysis for candidate Rule-30 certificate summaries."""
from __future__ import annotations
import csv,json,math,re
from collections import defaultdict
from pathlib import Path

ROOT=Path(r"C:\Users\walla\source\repos\Rule30PrizeKit-private")
OUT=ROOT/'scratch'/'delta5_invariant_discovery_v1'
LEAN=ROOT/'Rule30DeltaSliceCertificateChecker.lean'
CSV=ROOT/'certificates'/'delta5_stage0_to_13_full_tree_wl.csv'

def tokens(text): return re.findall(r"\.(?:leaf|step1|split2|split4|oddProbe|gmCollision)|\d+",text)
def parse(ts,i=0):
 k=ts[i];i+=1
 if k=='.leaf':
  s,M,r=map(int,ts[i:i+3]);return {'kind':'leaf','stage':s,'modulus':M,'residue':r,'reason':ts[i+3][1:]},i+4
 s,M,r=map(int,ts[i:i+3]);i+=3; n={'.step1':1,'.split2':2,'.split4':4}[k];children=[]
 for _ in range(n):
  c,i=parse(ts,i);children.append(c)
 return {'kind':k[1:],'stage':s,'modulus':M,'residue':r,'children':children},i
def trees(source):
 pat=re.compile(r"def delta5Tree([0-7]) : CertTree :=\s*(.*?)(?=\ndef delta5Tree[0-7] : CertTree|\n/-- Exact verification)",re.S)
 result={}
 for m in pat.finditer(source):
  ts=tokens(m.group(2));tree,end=parse(ts);assert end==len(ts);result[int(m.group(1))]=tree
 assert set(result)==set(range(8));return result
def flatten(node,root,out):
 label=f"leaf:{node['reason']}" if node['kind']=='leaf' else node['kind']
 out.append({'root':root,'stage':node['stage'],'modulus':node['modulus'],'residue':node['residue'],'action':label})
 for c in node.get('children',[]):flatten(c,root,out)
def analyze(nodes,name,keyfn):
 groups=defaultdict(list)
 for n in nodes:groups[tuple(keyfn(n))].append(n)
 def conflict(field):
  bad=[]
  for key,rows in groups.items():
   vals={r[field] for r in rows}
   if len(vals)>1:
    bad.append({'summary_key':list(key),'labels':sorted(vals),'nodes':[{'root':r['root'],'stage':r['stage'],'modulus':r['modulus'],'residue':r['residue'],'action':r['action'],'status':r['status'],'prefix':r['prefix']} for r in rows]})
  return bad
 action=conflict('action');status=conflict('status')
 return {'name':name,'distinct_summary_keys':len(groups),'max_group_size':max(map(len,groups.values())),'action_conflict_groups':len(action),'status_conflict_groups':len(status),'action_conflict_examples':action[:5],'status_conflict_examples':status[:5],'finite_result':'falsified' if action or status else 'not_falsified_on_116_nodes'}
def main():
 source=LEAN.read_text(encoding='utf-8');allnodes=[]
 for root,tree in trees(source).items():flatten(tree,root,allnodes)
 with CSV.open(newline='',encoding='utf-8') as f: rows=list(csv.DictReader(f))
 table={(int(r['stage']),int(r['n_modulus']),int(r['n_residue'])):r for r in rows}
 assert len(allnodes)==len(rows)==116
 for n in allnodes:
  row=table[(n['stage'],n['modulus'],n['residue'])]
  n['prefix']=row['u_prefix'];n['status']=row['status'];n['log2modulus']=int(math.log2(n['modulus']))
 results=[]
 results.append(analyze(allnodes,'stage',lambda n:[n['stage']]))
 for k in range(15):results.append(analyze(allnodes,f'stage+r_mod_2^{k}',lambda n,k=k:[n['stage'],n['residue']%(2**k)]))
 for q in range(9):results.append(analyze(allnodes,f'stage+prefix_suffix_{q}',lambda n,q=q:[n['stage'],n['prefix'][-q:] if q else '']))
 for k in range(15):results.append(analyze(allnodes,f'stage+log2M+r_mod_2^{k}',lambda n,k=k:[n['stage'],n['log2modulus'],n['residue']%(2**k)]))
 results.append(analyze(allnodes,'full_stage_M_r',lambda n:[n['stage'],n['modulus'],n['residue']]))
 report={'experiment':'delta5-finite-summary-collision-v1','scope':'116 Delta=5 certificate nodes only','claims_limit':'A finite non-collision is a proof candidate, not an induction theorem. A collision falsifies only the tested summary/label relation on this corpus.','node_count':len(allnodes),'families':results}
 OUT.mkdir(parents=True,exist_ok=True)
 (OUT/'summary_collision_results.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8')
 # Compact table for human inspection.
 lines=['# Finite Summary-Collision Results','','| Summary | Keys | Action conflicts | Status conflicts | Finite result |','|---|---:|---:|---:|---|']
 for r in results:lines.append(f"| `{r['name']}` | {r['distinct_summary_keys']} | {r['action_conflict_groups']} | {r['status_conflict_groups']} | {r['finite_result']} |")
 (OUT/'SUMMARY_RESULTS.md').write_text('\n'.join(lines)+'\n',encoding='utf-8')
 print(json.dumps({'nodes':len(allnodes),'not_falsified':[r['name'] for r in results if r['finite_result'].startswith('not')],'falsified_count':sum(r['finite_result']=='falsified' for r in results)},indent=2))
if __name__=='__main__':main()
