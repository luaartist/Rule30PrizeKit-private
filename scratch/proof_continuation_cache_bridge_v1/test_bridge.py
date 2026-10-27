#!/usr/bin/env python3
from __future__ import annotations
import base64,json,tempfile,unittest
from dataclasses import replace
from pathlib import Path
from proof_continuation_cache import EvidenceFile, ExactStateKey, ProofContinuationCache, SourceMismatchError, StructuralCost, VerificationCost, file_hash, resolve_portable_path, verify_evidence_files
import seed_cache

HERE=Path(__file__).resolve().parent;REPO=HERE.parents[1]
CACHE_PATH=HERE/'portable_continuation_cache.json';CHECKER=REPO/'Rule30DeltaSliceCertificateChecker.lean';MODULE=REPO/'scratch'/'delta5_branching_smoke_r2_s7_v1'/'LeanSource'/'Rule30DeltaSliceCertificateChecker.olean'
VERSION='4.35.0';COMMIT='eb6cafb7290e8bd5f2937522d8d804f58f02bafc'

class Tests(unittest.TestCase):
 @classmethod
 def setUpClass(cls):
  seed_cache.main();cls.sh=file_hash(CHECKER);cls.mh=file_hash(MODULE);cls.key=ExactStateKey('rule30-delta5',7,1024,962,'checkCertTree/checkLeafSem',cls.sh,cls.mh,VERSION,COMMIT,'none')
 def current(self):return {'current_checker_source_path':CHECKER,'current_checker_module_path':MODULE,'lean_version':VERSION,'lean_commit':COMMIT}
 def load(self):return ProofContinuationCache.load(CACHE_PATH,evidence_base=REPO)
 def test_round_trip_exact_lookup(self):
  c=self.load();self.assertEqual([x.candidate_name for x in c.lookup(self.key,**self.current())],['baseline_canonical_step1','assembled_split2_alternative']);self.assertEqual((c.entry_count(),c.group_count()),(2,1))
 def test_cost_ranking(self):self.assertEqual(self.load().best(self.key,**self.current()).candidate_name,'baseline_canonical_step1')
 def test_evidence_hashes(self):
  for x in self.load().lookup(self.key,**self.current()):self.assertEqual(verify_evidence_files(x,base=REPO),[])
 def test_source_or_module_or_toolchain_change_invalidates(self):
  c=self.load()
  with tempfile.TemporaryDirectory() as d:
   altered=Path(d)/'checker.lean';altered.write_bytes(CHECKER.read_bytes()+b'\n')
   with self.assertRaises(SourceMismatchError):c.lookup(self.key,current_checker_source_path=altered,current_checker_module_path=MODULE,lean_version=VERSION,lean_commit=COMMIT)
  with self.assertRaises(SourceMismatchError):c.lookup(self.key,current_checker_source_path=CHECKER,current_checker_module_path=CHECKER,lean_version=VERSION,lean_commit=COMMIT)
  with self.assertRaises(SourceMismatchError):c.lookup(self.key,current_checker_source_path=CHECKER,current_checker_module_path=MODULE,lean_version='other',lean_commit=COMMIT)
 def test_alias_summary_miss(self):
  c=self.load();alias=ExactStateKey('rule30-delta5',7,8192,5058,'checkCertTree/checkLeafSem',self.sh,self.mh,VERSION,COMMIT,'none');self.assertEqual(962%4096,5058%4096);self.assertEqual(c.lookup(alias,**self.current()),[])
 def test_wrong_key_insertion_rejected(self):
  c=self.load();item=c.lookup(self.key,**self.current())[0];wrong=ExactStateKey('rule30-delta5',7,1024,963,'checkCertTree/checkLeafSem',self.sh,self.mh,VERSION,COMMIT,'none')
  with self.assertRaisesRegex(ValueError,'different exact state'):c.put(wrong,item,evidence_base=REPO)
 def test_proof_is_bound_to_full_serialized_tree(self):
  c=self.load();good=c.lookup(self.key,**self.current())[0];bad_tree=json.loads(json.dumps(good.tree));bad_tree['children'][0]['reason']='oddProbe'
  with self.assertRaisesRegex(ValueError,'definition does not match'):c.put(self.key,replace(good,tree=bad_tree),evidence_base=REPO)
 def test_nonaccepted_rejected(self):
  c=self.load();good=c.lookup(self.key,**self.current())[0]
  with self.assertRaises(ValueError):c.put(self.key,replace(good,status='checker_rejected',checker_boolean=False),evidence_base=REPO)
 def test_structural_cost_recomputed(self):
  c=self.load();good=c.lookup(self.key,**self.current())[1]
  with self.assertRaisesRegex(ValueError,'differs from tree'):c.put(self.key,replace(good,structural_cost=StructuralCost(1,1,8)),evidence_base=REPO)
 def test_embedded_evidence_hashed(self):
  c=self.load();good=c.lookup(self.key,**self.current())[0];bad=dict(good.embedded_evidence_b64);bad['lean_theorem']=base64.b64encode(b'fabricated').decode()
  with self.assertRaisesRegex(ValueError,'embedded evidence hash mismatch'):c.put(self.key,replace(good,embedded_evidence_b64=bad),evidence_base=REPO)
 def test_source_and_module_roles_cross_bound(self):
  c=self.load();good=c.lookup(self.key,**self.current())[0];tool=dict(good.toolchain);tool['checker_module_sha256']='0'*64
  with self.assertRaisesRegex(ValueError,'module hash mismatch'):c.put(self.key,replace(good,toolchain=tool),evidence_base=REPO)
  evidence=list(good.evidence);idx=next(i for i,e in enumerate(evidence) if e.role=='checker_source_snapshot');evidence[idx]=next(e for e in evidence if e.role=='lean_theorem')
  evidence[idx]=EvidenceFile('checker_source_snapshot',evidence[idx].path,evidence[idx].sha256)
  with self.assertRaisesRegex(ValueError,'source snapshot'):c.put(self.key,replace(good,evidence=tuple(evidence)),evidence_base=REPO)
 def test_duplicate_first_observation_wins(self):
  c=self.load();item=c.lookup(self.key,**self.current())[0];before=item.verification_cost;c.put(self.key,replace(item,verification_cost=VerificationCost(9999,9999)),evidence_base=REPO);after=next(x for x in c.lookup(self.key,**self.current()) if x.continuation_id==item.continuation_id).verification_cost;self.assertEqual(after,before)
 def test_tie_ranking_insertion_independent(self):
  original=self.load().lookup(self.key,**self.current())[1];a=replace(original,candidate_name='tie-a');b=replace(original,candidate_name='tie-b');c1=ProofContinuationCache(self.sh,self.mh,VERSION,COMMIT);c2=ProofContinuationCache(self.sh,self.mh,VERSION,COMMIT)
  for x in (a,b):c1.put(self.key,x,evidence_base=REPO)
  for x in (b,a):c2.put(self.key,x,evidence_base=REPO)
  self.assertEqual([x.continuation_id for x in c1.lookup(self.key,**self.current())],[x.continuation_id for x in c2.lookup(self.key,**self.current())])
 def test_payload_tamper(self):
  raw=json.loads(CACHE_PATH.read_text());raw['checker_source_sha256']='f'*64
  with tempfile.TemporaryDirectory() as d:
   p=Path(d)/'x.json';p.write_text(json.dumps(raw))
   with self.assertRaisesRegex(ValueError,'payload hash mismatch'):ProofContinuationCache.load(p)
 def test_paths_confined_and_adapters_complete(self):
  item=self.load().lookup(self.key,**self.current())[0];self.assertTrue(all('\\' not in e.path for e in item.evidence));self.assertTrue(resolve_portable_path(REPO,item.evidence[0].path).is_file())
  for bad in ('../outside','/absolute','C:/drive','a\\b'):
   with self.assertRaises(ValueError):resolve_portable_path(REPO,bad)
  fields=item.recurrent_metadata['external_state_adapters']['trans_planckian_state_machine']['required_resume_fields'];self.assertIn('numpy_rng_state',fields);self.assertIn('state_payload_sha256',fields)
 def test_strict_tree_schema_rejects_hidden_or_unknown_fields(self):
  c=self.load();good=c.lookup(self.key,**self.current())[0]
  hidden=json.loads(json.dumps(good.tree));hidden['children'][0]['children']=[{'kind':'leaf','stage':999,'modulus':1,'residue':0,'reason':'oddProbe'}]
  with self.assertRaisesRegex(ValueError,'leaf must contain exactly'):c.put(self.key,replace(good,tree=hidden),evidence_base=REPO)
  unknown=json.loads(json.dumps(good.tree));unknown['unexpected']='hidden'
  with self.assertRaisesRegex(ValueError,'internal node must contain exactly'):c.put(self.key,replace(good,tree=unknown),evidence_base=REPO)

if __name__=='__main__':unittest.main(verbosity=2)
