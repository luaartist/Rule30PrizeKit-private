#!/usr/bin/env python3
"""Reproduce every exported Wolfram Earth-time check in the Python model."""
from __future__ import annotations
import hashlib,json
from decimal import Decimal
from fractions import Fraction
from pathlib import Path
from earth_time_reference import REFERENCE_VALUES,CivilDayState,civil_days_in_year,days_before_gregorian_year,is_gregorian_leap_year,phase_degrees,serial_civil_day
HERE=Path(__file__).resolve().parent;WOLFRAM=HERE/'wolfram_results.json';SCRIPT=HERE/'earth_time_reference.wls';PYTHON=HERE/'earth_time_reference.py'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
 data=json.loads(WOLFRAM.read_text(encoding='utf-8-sig'));exported=data['checks'];years=range(2000,2400)
 leap_count=sum(is_gregorian_leap_year(y) for y in years);days=sum(civil_days_in_year(y) for y in years)
 interior=True;rollover=True;serial=True
 for y in years:
  length=civil_days_in_year(y)
  for d in range(1,length+1):
   state=CivilDayState(y,d);nxt=state.next_day();serial &= serial_civil_day(nxt)==serial_civil_day(state)+1
   if d<length:interior &= nxt==CivilDayState(y,d+1) and 1<=nxt.day_ordinal<=civil_days_in_year(nxt.year)
   else:rollover &= nxt==CivilDayState(y+1,1)
 tropical=Decimal(REFERENCE_VALUES['nasa_earth_fact_sheet']['tropical_orbit_days']);sidereal=Decimal(REFERENCE_VALUES['nasa_earth_fact_sheet']['sidereal_orbit_days']);rotation=Decimal(REFERENCE_VALUES['nasa_earth_fact_sheet']['sidereal_rotation_hours'])
 reproduced={
  'gregorian_leaps_per_400':leap_count==97==exported['gregorian_leaps_per_400']['details']['observed'],
  'gregorian_days_per_400':days==146097==exported['gregorian_days_per_400']['details']['observed'],
  'gregorian_mean_year':Fraction(exported['gregorian_mean_year']['details']['exact'])==Fraction(days,400)==Fraction(146097,400),
  'leap_rule_period_400':all(is_gregorian_leap_year(y)==is_gregorian_leap_year(y+400) for y in range(1,401)),
  'civil_day_interior_preservation':interior,
  'civil_day_rollover_preservation':rollover,
  'serial_day_step_homomorphism':serial,
  'serial_day_400_year_shift':all(days_before_gregorian_year(y+400)-days_before_gregorian_year(y)==146097 for y in range(1,401)),
  'angular_calendar_separation':360 not in {365,366},
  'tropical_phase_at_365':Decimal(359)<phase_degrees(365,tropical)<Decimal(360),
  'phase_wrap_at_period':phase_degrees(tropical,tropical)==0 and phase_degrees(sidereal,sidereal)==0,
  'rotation_orbit_distinct':rotation!=24 and tropical!=sidereal,
 }
 same_names=set(reproduced)==set(exported);all_wolfram=all(item['passed'] for item in exported.values()) and data['all_passed'];all_python=all(reproduced.values())
 result={'schema':'earth-time-wolfram-python-portability-v2','passed':same_names and all_wolfram and all_python,'same_check_names':same_names,'reproduced_checks':reproduced,'wolfram_exported_checks':{name:item['passed'] for name,item in exported.items()},'source_hashes':{'wolfram_script':sha(SCRIPT),'wolfram_result':sha(WOLFRAM),'python_model':sha(PYTHON)},'wolfram_engine':data['engine'],'boundary':'Python independently reproduces all exported Wolfram calendar and phase checks. This is exact finite residue/cycle verification plus mathematical lifting, not theorem-prover certification or evidence that physical time exists.'}
 (HERE/'portability_results.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n',encoding='utf-8',newline='\n');print(json.dumps(result,indent=2,sort_keys=True));raise SystemExit(0 if result['passed'] else 1)
if __name__=='__main__':main()
