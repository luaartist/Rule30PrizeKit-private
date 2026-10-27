#!/usr/bin/env python3
"""One bounded branching smoke test. No training, retries, source edits, or holdout access."""
from __future__ import annotations
import hashlib, json, os, subprocess, time
from pathlib import Path
from typing import Any

REPO=Path(r"C:\Users\walla\source\repos\Rule30PrizeKit-private")
OUT=REPO/'scratch'/'delta5_branching_smoke_r2_s7_v1'
PLAN_PATH=OUT/'execution_plan.json'
LEAN=Path(r"C:\Users\walla\.elan\toolchains\leanprover--lean4---v4.35.0\bin\lean.exe")
MODULE=OUT/'LeanSource'

def h(p:Path)->str: return hashlib.sha256(p.read_bytes()).hexdigest()
def text(p:Path,s:str)->None: p.parent.mkdir(parents=True,exist_ok=True); p.write_text(s,encoding='utf-8',newline='\n')
def run(path:Path, deadline:float, env:dict[str,str])->dict[str,Any]:
    started=time.monotonic()
    try:
        x=subprocess.run([str(LEAN),str(path)],cwd=REPO,env=env,text=True,capture_output=True,timeout=max(.1,deadline),encoding='utf-8',errors='replace')
        return {'exit_code':x.returncode,'timed_out':False,'elapsed_ms':round((time.monotonic()-started)*1000),'stdout':x.stdout,'stderr':x.stderr}
    except subprocess.TimeoutExpired as e:
        so=e.stdout.decode('utf-8','replace') if isinstance(e.stdout,bytes) else (e.stdout or '')
        se=e.stderr.decode('utf-8','replace') if isinstance(e.stderr,bytes) else (e.stderr or '')
        return {'exit_code':None,'timed_out':True,'elapsed_ms':round((time.monotonic()-started)*1000),'stdout':so,'stderr':se}
def harness(name:str, tree:str, M:int, r:int, expected:str|None=None)->str:
    s=f'''import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Smoke-test tree; no assumptions and no added axioms. -/
def smokeTree : CertTree := {tree}

#eval checkCertTree checkLeafSem smokeTree {M} {r}
'''
    if expected is not None:
        s+=f'''\n/-- Exact Boolean result of the semantic checker. -/
theorem {name}_checker_result :
    checkCertTree checkLeafSem smokeTree {M} {r} = {expected} := by
  decide

#print axioms {name}_checker_result
'''
    return s+'\nend WolframRule30CertificateSoundness\n'
def case(name:str, kind:str, tree:str, M:int, r:int, structural_cost:dict[str,int], deadline_ms:int, total_left_ms:int, env:dict[str,str])->dict[str,Any]:
    stem=OUT/'artifacts'/name
    ev_lean=stem.with_suffix('.eval.lean'); text(ev_lean,harness(name,tree,M,r))
    ev=run(ev_lean,min(deadline_ms,total_left_ms)/1000,env)
    ev_out,ev_err=stem.with_suffix('.eval.stdout.txt'),stem.with_suffix('.eval.stderr.txt')
    text(ev_out,ev['stdout']); text(ev_err,ev['stderr'])
    result={'id':name,'kind':kind,'tree_expression':tree,'serialized_tree':None,'checker_signature':'checkCertTree checkLeafSem smokeTree expectedM expectedR','checking_expression':f'checkCertTree checkLeafSem smokeTree {M} {r}','expected_root':{'modulus':M,'residue':r},'structural_cost':structural_cost,'diagnostics':{'eval_harness':str(ev_lean.relative_to(OUT)),'eval_stdout':str(ev_out.relative_to(OUT)),'eval_stderr':str(ev_err.relative_to(OUT))},'evaluation':{k:ev[k] for k in ('exit_code','timed_out','elapsed_ms')},'verification_cost':{'eval_ms':ev['elapsed_ms'],'theorem_ms':None,'total_ms':ev['elapsed_ms']}}
    bools=[v.strip() for v in ev['stdout'].splitlines() if v.strip() in {'true','false'}]
    if ev['timed_out']:
        result.update(status='timeout',detail='Exact checker evaluation exceeded this item deadline; no theorem attempted.'); return result
    if ev['exit_code']!=0 or len(bools)!=1:
        result.update(status='unresolved',detail='No unique checker Boolean was obtained.'); return result
    expected=bools[0]; result['checker_boolean']=expected
    remaining=deadline_ms-ev['elapsed_ms']
    if remaining<=0:
        result.update(status='timeout',detail='Boolean was observed but no item time remained for the no-hypothesis theorem.'); return result
    th_lean=stem.with_suffix('.theorem.lean'); text(th_lean,harness(name,tree,M,r,expected))
    th=run(th_lean,min(remaining,total_left_ms-ev['elapsed_ms'])/1000,env)
    th_out,th_err=stem.with_suffix('.theorem.stdout.txt'),stem.with_suffix('.theorem.stderr.txt')
    text(th_out,th['stdout']); text(th_err,th['stderr'])
    result['diagnostics'].update({'theorem_harness':str(th_lean.relative_to(OUT)),'theorem_stdout':str(th_out.relative_to(OUT)),'theorem_stderr':str(th_err.relative_to(OUT))})
    result['theorem']={k:th[k] for k in ('exit_code','timed_out','elapsed_ms')}; result['verification_cost']['theorem_ms']=th['elapsed_ms']; result['verification_cost']['total_ms']+=th['elapsed_ms']
    if th['timed_out']: result.update(status='timeout',detail='Exact checker theorem exceeded this item deadline.')
    elif th['exit_code']!=0: result.update(status='unresolved',detail='Boolean was observed but the exact no-hypothesis theorem failed.')
    else:
        result.update(status='accepted' if expected=='true' else 'checker_rejected',detail='Exact semantic acceptance theorem proved by decide.' if expected=='true' else 'Exact checker rejection theorem proved by decide; this is not a mathematical-impossibility proof.',axiom_report=str(th_out.relative_to(OUT)))
    return result
def main()->None:
    plan=json.loads(PLAN_PATH.read_text())
    inputs=plan['immutable_inputs']; source=Path(inputs['lean_source']['path'])
    assert h(source)==inputs['lean_source']['sha256']
    assert h(REPO/'scratch'/'delta5_proof_attempt_dataset_v1'/'train_proof_attempts.jsonl')==inputs['train_dataset_record']['train_jsonl_sha256']
    assert h(REPO/'scratch'/'delta5_semantic_candidate_extension_v1'/'candidate_results.jsonl')==inputs['direct_terminal_sanity_run']['sha256']
    assert h(MODULE/'Rule30DeltaSliceCertificateChecker.lean')==inputs['lean_source']['sha256']
    limits=plan['runtime_limits_before_execution']; per_probe=int(limits['per_child_probe_aggregate_deadline_seconds']*1000); base_deadline=int(limits['baseline_aggregate_deadline_seconds']*1000); assembly_deadline=int(limits['assembled_alternative_aggregate_deadline_seconds']*1000); total=int(limits['total_wall_clock_deadline_seconds']*1000)
    env=os.environ.copy(); env['LEAN_PATH']=str(MODULE)+os.pathsep+env.get('LEAN_PATH','')
    started=time.monotonic(); all_results=[]
    b=plan['canonical_baseline']; p=b['parent']
    baseline=case('baseline_canonical_step1','baseline',b['lean_tree_expression'],p['modulus'],p['residue'],b['structural_cost'],base_deadline,total,env); baseline['serialized_tree']=b['serialized_tree']; all_results.append(baseline)
    probes=[]
    for probe in plan['fixed_child_probe_order']:
        elapsed=round((time.monotonic()-started)*1000)
        if elapsed>=total:
            x={'id':probe['id'],'kind':'child_terminal_probe','status':'timeout','detail':'Total smoke-test limit reached before probe start.','parent':plan['scope']['parent'],'child':probe}; probes.append(x); all_results.append(x); continue
        tree=f".leaf {probe['stage']} {probe['modulus']} {probe['residue']} .{probe['reason']}"
        x=case(probe['id'],'child_terminal_probe',tree,probe['modulus'],probe['residue'],{'node_count':1,'leaf_count':1,'max_stage':probe['stage'],'stage_delta':1},per_probe,total-elapsed,env)
        x['child']=probe; x['serialized_tree']={'kind':'leaf','stage':probe['stage'],'modulus':probe['modulus'],'residue':probe['residue'],'reason':probe['reason']}; probes.append(x); all_results.append(x)
    selected={}
    for child_key in ('child0','child1'):
        matches=[x for x in probes if x['id'].startswith(child_key+'_') and x.get('status')=='accepted']
        if matches: selected[child_key]=matches[0]
    assembly=None
    if len(selected)==2 and round((time.monotonic()-started)*1000)<total:
        c0,c1=selected['child0']['child'],selected['child1']['child']; parent=plan['scope']['parent']
        tree=f".split2 {parent['stage']} {parent['modulus']} {parent['residue']} (.leaf {c0['stage']} {c0['modulus']} {c0['residue']} .{c0['reason']}) (.leaf {c1['stage']} {c1['modulus']} {c1['residue']} .{c1['reason']})"
        assembly=case('assembled_split2_alternative','assembled_split2',tree,parent['modulus'],parent['residue'],{'node_count':3,'leaf_count':2,'max_stage':8,'stage_delta':1},assembly_deadline,total-round((time.monotonic()-started)*1000),env)
        assembly['selected_child_witnesses']={'child0':selected['child0']['id'],'child1':selected['child1']['id']}; assembly['serialized_tree']={'kind':'split2','stage':7,'modulus':1024,'residue':962,'children':[selected['child0']['serialized_tree'],selected['child1']['serialized_tree']]}; all_results.append(assembly)
    else:
        assembly={'id':'assembled_split2_alternative','kind':'assembled_split2','status':'unresolved','detail':'Not assembled: at least one child coordinate had no accepted terminal witness in the fixed four-probe set. No retry or alternate expansion was performed.','selected_child_witnesses':{k:v['id'] for k,v in selected.items()}}
        all_results.append(assembly)
    with (OUT/'smoke_results.jsonl').open('w',encoding='utf-8',newline='\n') as f:
        for x in all_results: f.write(json.dumps(x,sort_keys=True)+'\n')
    summary={'smoke_test_id':plan['smoke_test_id'],'baseline_status':baseline['status'],'child_probe_statuses':{x['id']:x['status'] for x in probes},'assembly_status':assembly['status'],'assembly_attempted':'checking_expression' in assembly,'counts':{'baseline_checks':1,'child_terminal_probes':len(probes),'assembled_split2_alternatives':1 if 'checking_expression' in assembly else 0},'elapsed_ms':round((time.monotonic()-started)*1000),'source_hash_before':inputs['lean_source']['sha256'],'source_hash_after':h(source),'train_dataset_hash_before':inputs['train_dataset_record']['train_jsonl_sha256'],'train_dataset_hash_after':h(REPO/'scratch'/'delta5_proof_attempt_dataset_v1'/'train_proof_attempts.jsonl'),'direct_terminal_run_hash_before':inputs['direct_terminal_sanity_run']['sha256'],'direct_terminal_run_hash_after':h(REPO/'scratch'/'delta5_semantic_candidate_extension_v1'/'candidate_results.jsonl'),'training_or_fitting_performed':False,'holdout_access':False}
    text(OUT/'smoke_summary.json',json.dumps(summary,indent=2,sort_keys=True)+'\n'); print(json.dumps(summary,indent=2,sort_keys=True))
if __name__=='__main__': main()
