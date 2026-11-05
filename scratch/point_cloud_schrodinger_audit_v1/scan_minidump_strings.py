#!/usr/bin/env python3
"""Single-pass bounded keyword-context scan of supplied Windows minidumps."""
from __future__ import annotations
import json,time
from pathlib import Path
DUMPS=[Path(r'C:\ColdVault\WolframNBPointCloudStudy.DMP'),Path(r'C:\ColdVault\WolframNBRender5dto6d.DMP')]
TERMS=['Point3DBox','project4Dto3D','rotationMatrix4D','ViewPoint','Graphics3D','Schrodinger','Hamiltonian','wavefunction','observer','camera','5dshape','NCache','pointclouddata','WolframNB']
CHUNK=32*1024*1024;OVERLAP=4096;MAX_PER_TERM=20

def printable_ascii(data):return ''.join(chr(b) if 32<=b<=126 or b in (9,10,13) else ' ' for b in data)
def scan(path):
 patterns=[]
 for term in TERMS:
  patterns.append((term,'ascii',term.lower().encode()))
  patterns.append((term,'utf16le',term.lower().encode('utf-16le')))
 found={term:[] for term in TERMS};start=time.monotonic();offset=0;tail=b''
 with path.open('rb') as f:
  while True:
   block=f.read(CHUNK)
   if not block:break
   data=tail+block;low=data.lower();base=offset-len(tail)
   for term,enc,pattern in patterns:
    if len(found[term])>=MAX_PER_TERM:continue
    pos=0
    while len(found[term])<MAX_PER_TERM:
     idx=low.find(pattern,pos)
     if idx<0:break
     lo=max(0,idx-256);hi=min(len(data),idx+len(pattern)+512);raw=data[lo:hi]
     if enc=='utf16le':
      if lo%2:lo+=1;raw=data[lo:hi-(hi-lo)%2]
      context=raw.decode('utf-16le','replace').replace('\x00',' ')
     else:context=printable_ascii(raw)
     found[term].append({'offset':base+idx,'encoding':enc,'context':' '.join(context.split())[:1200]})
     pos=idx+len(pattern)
   offset+=len(block);tail=data[-OVERLAP:]
 return {'path':str(path),'bytes':path.stat().st_size,'elapsed_s':round(time.monotonic()-start,3),'matches':{k:v for k,v in found.items() if v}}

def main():
 results=[scan(path) for path in DUMPS]
 out=Path(__file__).resolve().parent/'minidump_keyword_contexts.json';out.write_text(json.dumps(results,indent=2)+'\n',encoding='utf-8')
 print(json.dumps([{'path':r['path'],'bytes':r['bytes'],'elapsed_s':r['elapsed_s'],'match_counts':{k:len(v) for k,v in r['matches'].items()}} for r in results],indent=2))
if __name__=='__main__':main()
