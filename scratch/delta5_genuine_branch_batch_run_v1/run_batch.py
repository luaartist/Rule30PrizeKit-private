#!/usr/bin/env python3
"""Execute the frozen 20-candidate direct-split witness/closure batch exactly once."""
from __future__ import annotations
import hashlib,json,os,subprocess,time
from collections import Counter,defaultdict
from pathlib import Path
from typing import Any
REPO=Path(r"C:\Users\walla\source\repos\Rule30PrizeKit-private")
OUT=REPO/'scratch'/'delta5_genuine_branch_batch_run_v1'
CONFIG=OUT/'run_config.json'
PLAN=REPO/'scratch'/'delta5_genuine_branch_batch_proposal_v1'/'batch_plan.json'
TRAIN=REPO/'scratch'/'delta5_proof_attempt_dataset_v1'/'train_proof_attempts.jsonl'
LEAN=Path(r"C:\Users\walla\.elan\toolchains\leanprover--lean4---v4.35.0\bin\lean.exe")
MODULE=OUT/'LeanSource'
def h(p:Path)->str:return hashlib.sha256(p.read_bytes()).hexdigest()
def wt(p:Path,s:str):p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s,encoding='utf-8',newline='\n')
def invoke(p:Path,limit:float,env:dict[str,str])->dict[str,Any]:
 start=time.monotonic()
 try:
  x=subprocess.run([str(LEAN),str(p)],cwd=REPO,env=env,text=True,capture_output=True,timeout=max(.1,limit),encoding='utf-8',errors='replace')
  return {'exit_code':x.returncode,'timed_out':False,'elapsed_ms':round((time.monotonic()-start)*1000),'stdout':x.stdout,'stderr':x.stderr}
 except subprocess.TimeoutExpired as e:
  so=e.stdout.decode('utf-8','replace') if isinstance(e.stdout,bytes) else (e.stdout or '')
  se=e.stderr.decode('utf-8','replace') if isinstance(e.stderr,bytes) else (e.stderr or '')
  return {'exit_code':None,'timed_out':True,'elapsed_ms':round((time.monotonic()-start)*1000),'stdout':so,'stderr':se}
def code(name:str,tree:str,M:int,r:int,expected:str|None=None)->str:
 s=f'''import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Frozen direct-split witness/closure candidate; no assumptions or added axioms. -/
def candidateTree : CertTree := {tree}

#eval checkCertTree checkLeafSem candidateTree {M} {r}
'''
 if expected is not None:
  s+=f'''\n/-- Exact semantic checker Boolean with no hypotheses. -/
theorem {name}_result :
    checkCertTree checkLeafSem candidateTree {M} {r} = {expected} := by
  decide

#print axioms {name}_result
'''
 return s+'\nend WolframRule30CertificateSoundness\n'
def observed(r):return next(c for c in r['candidate_actions'] if c['candidate_id']==r['observed_action_id'])
def run_candidate(index:int,parent_plan:dict[str,Any],pair:list[str],canonical:dict[str,Any],source_hashes:dict[str,str],per_ms:int,total_left_ms:int,env:dict[str,str])->dict[str,Any]:
 p=parent_plan['parent'];s,M,r=p['stage'],p['modulus'],p['residue'];left,right=pair
 name=f"c{index:03d}_r{parent_plan['root']}_s{s}_M{M}_n{r}_{left}_{right}"
 tree=f".split2 {s} {M} {r} (.leaf {s+1} {2*M} {r} .{left}) (.leaf {s+1} {2*M} {r+M} .{right})"
 serial={'kind':'split2','stage':s,'modulus':M,'residue':r,'children':[{'kind':'leaf','stage':s+1,'modulus':2*M,'residue':r,'reason':left},{'kind':'leaf','stage':s+1,'modulus':2*M,'residue':r+M,'reason':right}]}
 stem=OUT/'artifacts'/name; evp=stem.with_suffix('.eval.lean');wt(evp,code(name,tree,M,r));ev=invoke(evp,min(per_ms,total_left_ms)/1000,env)
 evo,eve=stem.with_suffix('.eval.stdout.txt'),stem.with_suffix('.eval.stderr.txt');wt(evo,ev['stdout']);wt(eve,ev['stderr'])
 x={'candidate_id':name,'generation_index':index,'parent_record_id':parent_plan['record_id'],'root':parent_plan['root'],'parent':p,'candidate_generation_work':{'parent_order':None,'pair':pair,'pair_order':parent_plan['include_witness_pairs'].index(pair)+1,'generation_rule':'frozen_direct_split2_two_terminal_children','canonical_duplicate_excluded':False},'serialized_tree':serial,'lean_tree_expression':tree,'certificate_size':{'node_count':3,'leaf_count':2,'max_stage':s+1,'stage_delta':1},'canonical_continuation':{'action':canonical['action']['kind'],'certificate_size':canonical['measured_cost']['subtree'],'semantic_evidence':'frozen v1 canonical continuation; forest-level source theorem delta5_forest_sem_valid was not rerun here'},'checker_signature':'checkCertTree checkLeafSem candidateTree expectedM expectedR','checking_expression':f'checkCertTree checkLeafSem candidateTree {M} {r}','source_hashes':source_hashes,'diagnostics':{'eval_harness':str(evp.relative_to(OUT)),'eval_stdout':str(evo.relative_to(OUT)),'eval_stderr':str(eve.relative_to(OUT))},'evaluation':{k:ev[k] for k in ('exit_code','timed_out','elapsed_ms')},'verification_cost':{'evaluation_ms':ev['elapsed_ms'],'theorem_ms':None,'total_ms':ev['elapsed_ms']}}
 vals=[line.strip() for line in ev['stdout'].splitlines() if line.strip() in {'true','false'}]
 if ev['timed_out']:x.update(status='timeout',detail='Exact checker evaluation exceeded the fixed candidate deadline; no theorem attempted.');return x
 if ev['exit_code']!=0 or len(vals)!=1:x.update(status='unresolved',detail='Evaluation did not yield one definitive checker Boolean.');return x
 expected=vals[0];x['checker_boolean']=expected;remain=per_ms-ev['elapsed_ms']
 if remain<=0:x.update(status='timeout',detail='Checker Boolean observed but no candidate time remained for named theorem.');return x
 thp=stem.with_suffix('.theorem.lean');wt(thp,code(name,tree,M,r,expected));th=invoke(thp,min(remain,total_left_ms-ev['elapsed_ms'])/1000,env)
 tho,the=stem.with_suffix('.theorem.stdout.txt'),stem.with_suffix('.theorem.stderr.txt');wt(tho,th['stdout']);wt(the,th['stderr']);x['diagnostics'].update({'theorem_harness':str(thp.relative_to(OUT)),'theorem_stdout':str(tho.relative_to(OUT)),'theorem_stderr':str(the.relative_to(OUT))});x['theorem']={k:th[k] for k in ('exit_code','timed_out','elapsed_ms')};x['verification_cost']['theorem_ms']=th['elapsed_ms'];x['verification_cost']['total_ms']+=th['elapsed_ms']
 if th['timed_out']:x.update(status='timeout',detail='Named exact theorem exceeded fixed candidate deadline.')
 elif th['exit_code']!=0:x.update(status='unresolved',detail='Checker Boolean observed but named exact theorem failed.')
 else:
  x.update(status='accepted' if expected=='true' else 'checker_rejected',detail='Named exact semantic acceptance theorem proved by decide.' if expected=='true' else 'Named exact false checker theorem proved by decide; this rejects only this constructed continuation.',axiom_report=str(tho.relative_to(OUT)))
 return x
def main():
 config=json.loads(CONFIG.read_text());plan=json.loads(PLAN.read_text())
 assert h(PLAN)==config['approved_plan']['sha256'];assert h(TRAIN)==config['immutable_inputs']['train_v1']['sha256'];source=Path(config['immutable_inputs']['lean_source']['path']);assert h(source)==config['immutable_inputs']['lean_source']['sha256'];assert h(MODULE/'Rule30DeltaSliceCertificateChecker.lean')==h(source)
 for label,meta in config['immutable_inputs']['recovered_exports'].items():assert h(Path(meta['path']))==meta['sha256'],label
 records=[json.loads(line) for line in TRAIN.read_text().splitlines() if line];by_id={r['record_id']:r for r in records}
 env=os.environ.copy();env['LEAN_PATH']=str(MODULE)+os.pathsep+env.get('LEAN_PATH','');caps=config['runtime_caps_before_execution'];per_ms=int(caps['per_candidate_aggregate_deadline_seconds']*1000);total_ms=int(caps['total_wall_clock_deadline_seconds_including_setup']*1000);started=time.monotonic();rows=[];index=0;stopped=False
 source_hashes={'approved_plan_sha256':config['approved_plan']['sha256'],'lean_source_sha256':config['immutable_inputs']['lean_source']['sha256'],'train_v1_sha256':config['immutable_inputs']['train_v1']['sha256'],'paired_smoke_sha256':config['immutable_inputs']['paired_semantic_smoke']['sha256']}
 for parent_plan in plan['selected_parents_in_fixed_order']:
  record=by_id[parent_plan['record_id']]
  canonical=observed(record)
  for pair in parent_plan['include_witness_pairs']:
   if index>=config['approved_plan']['candidate_count'] or round((time.monotonic()-started)*1000)>=total_ms:stopped=True;break
   index+=1
   x=run_candidate(index,parent_plan,pair,canonical,source_hashes,per_ms,total_ms-round((time.monotonic()-started)*1000),env);x['candidate_generation_work']['parent_order']=plan['selected_parents_in_fixed_order'].index(parent_plan)+1;rows.append(x)
  if stopped:break
 with (OUT/'candidate_results.jsonl').open('w',encoding='utf-8',newline='\n') as f:
  for x in rows:f.write(json.dumps(x,sort_keys=True)+'\n')
 groups=defaultdict(list)
 for x in rows:groups[x['parent_record_id']].append(x)
 parent_reports=[]
 for pp in plan['selected_parents_in_fixed_order']:
  g=groups[pp['record_id']];record=by_id[pp['record_id']];can=observed(record)['measured_cost']['subtree'];accepted=[x for x in g if x['status']=='accepted'];alt={'node_count':3,'leaf_count':2,'max_stage':pp['parent']['stage']+1}
  parent_reports.append({'parent_record_id':pp['record_id'],'parent':pp['parent'],'canonical_cost':can,'candidate_generation_work':{'planned':len(pp['include_witness_pairs']),'executed':len(g),'fixed_pairs':pp['include_witness_pairs']},'semantic_status_counts':dict(Counter(x['status'] for x in g)),'accepted_candidate_ids':[x['candidate_id'] for x in accepted],'ties_among_proposed_three_node_candidates':{'accepted_count':len(accepted),'all_accepted_same_size':len(accepted)>1,'note':'All proposed candidates are 3-node/2-leaf stage-(s+1) constructions; multiple accepted candidates are size ties, not a preference.'},'cost_difference_vs_canonical':{'alternative_cost':alt,'delta_nodes':alt['node_count']-can['node_count'],'delta_leaves':alt['leaf_count']-can['leaf_count'],'delta_max_stage':alt['max_stage']-can['max_stage']},'newly_shorter_accepted_candidate_ids':[x['candidate_id'] for x in accepted if alt['node_count']<can['node_count']],'bounded_search_summary':'accepted_continuations_present' if accepted else 'bounded_search_found_no_accepted_continuation'})
 wt(OUT/'parent_reports.json',json.dumps(parent_reports,indent=2,sort_keys=True)+'\n')
 summary={'run_id':config['run_id'],'generated_candidates':len(rows),'planned_candidates':20,'status_counts':dict(Counter(x['status'] for x in rows)),'elapsed_ms':round((time.monotonic()-started)*1000),'stopped_for_cap':stopped,'source_hash_before':config['immutable_inputs']['lean_source']['sha256'],'source_hash_after':h(source),'train_hash_before':config['immutable_inputs']['train_v1']['sha256'],'train_hash_after':h(TRAIN),'smoke_hash_before':config['immutable_inputs']['paired_semantic_smoke']['sha256'],'smoke_hash_after':h(REPO/config['immutable_inputs']['paired_semantic_smoke']['path']),'export_hashes_after':{k:h(Path(v['path'])) for k,v in config['immutable_inputs']['recovered_exports'].items()},'holdout_access':False,'training_or_fitting_performed':False,'followup_batch_started':False,'parent_states_with_multiple_accepted_actions':sum(len(r['accepted_candidate_ids'])>=2 for r in parent_reports)}
 wt(OUT/'run_summary.json',json.dumps(summary,indent=2,sort_keys=True)+'\n');print(json.dumps(summary,indent=2,sort_keys=True))
if __name__=='__main__':main()
