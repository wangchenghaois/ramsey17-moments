"""Day 1 counting core. Writes a fresh reproduction outside the archive."""
from pathlib import Path
import csv,json,hashlib,time
from itertools import combinations
EXPECTED="462AF1C0DB52C4E1D7EE0DD4214AEDFA7353E722A9E76A81D1CC9ED6A9FA8C32"
GROUPS=[[0,2,5,7],[1,3,4,6],[8,10,13,15],[9,11,12,14]]
FULL=(1<<16)-1

def sha(b): return hashlib.sha256(b).hexdigest().upper()
def W(p,o): p.parent.mkdir(parents=True,exist_ok=True); p.write_text(json.dumps(o,ensure_ascii=False,indent=2,sort_keys=True),encoding='utf-8')
def load(p):
    with p.open(newline='',encoding='utf-8') as f: return [(int(x['i']),int(x['j']),x['A'],x['B']) for x in csv.DictReader(f)]
def color(e,v,c): return [(i,j) for i,j,a,b in e if (a if v=='A' else b)==c]
def table(e,v,c):
    a=[0]*16
    for i,j in e:
        a[i]|=1<<j; a[j]|=1<<i
    t=[0]*65536
    for m in range(1,65536):
        q=m&-m; u=q.bit_length()-1; z=m^q; t[m]=t[z]+(a[u]&z).bit_count()
    return t
def triangles(e,v,c):
    s={tuple(sorted(x)) for x in color(e,v,c)}; out=[]
    for i,j,k in combinations(range(16),3):
        if {(i,j),(i,k),(j,k)}<=s: out.append((i,j,k))
    return out
def reconstruct(v):
    where={x:(g,GROUPS[g].index(x)) for g in range(4) for x in GROUPS[g]}; o={}
    for i in range(16):
      for j in range(i+1,16):
        gi,ci=where[i]; gj,cj=where[j]; x=ci^cj
        if gi==gj: c={1:'R',2:'B',3:'G'}[x]
        else:
          d=gi^gj
          if d==1: c='R' if x&1==0 else 'G'
          elif d==2: c='R' if x.bit_count()%2==0 else 'B'
          else:
            c='B' if x&2==0 else 'G'
            if v=='B' and {gi,gj}=={0,3}: c={'B':'G','G':'B'}[c]
        o[(i,j)]=c
    return o
def enumerate_graph(e,v,out,checkpoint_every=512):
    T={c:table([(i,j) for i,j,a,b in e if (a if v=='A' else b)==c],v,c) for c in 'RGB'}; bits=[m.bit_count() for m in range(65536)]
    p3=[3**k for k in range(17)]; p2=[2**k for k in range(17)]
    d=[0]*121; f=[0]*121; s=[0]*7; start_r=0
    ck=out/'checkpoints'/f'{v}.json'; ck.parent.mkdir(parents=True,exist_ok=True)
    edge_hash=sha((out.parent/'input'/'edges.csv').read_bytes())
    if ck.exists():
        state=json.loads(ck.read_text(encoding='utf-8'))
        if state.get('version')==v and state.get('edge_sha256')==edge_hash:
            start_r=state['next_r']; d=state['weighted']; f=state['unweighted']; s=state['moments']
    t0=time.time(); tr,tg,tb=T['R'],T['G'],T['B']
    for r in range(start_r,65536):
      rest=FULL^r; g=rest
      while True:
        b=rest^g; n=tr[r]+tg[g]+tb[b]; w=p3[bits[r]]*p2[bits[g]]
        d[n]+=w; f[n]+=1
        for k in range(1,7): s[k]+=w*n**k
        if g==0: break
        g=(g-1)&rest
      if (r+1)%checkpoint_every==0:
        W(ck,{'version':v,'edge_sha256':edge_hash,'next_r':r+1,'weighted':d,'unweighted':f,'moments':s})
    if ck.exists(): ck.unlink()
    q=out/'direct'/f'{v}_distribution.csv'; q.parent.mkdir(parents=True,exist_ok=True)
    q.write_text('N,weighted,unweighted\n'+'\n'.join(f'{n},{d[n]},{f[n]}' for n in range(121))+'\n',encoding='utf-8')
    return {'version':v,'weighted_distribution':d,'unweighted_distribution':f,'moment_numerators':s[1:],'moment_denominator':6**16,'total_weight':sum(d),'total_assignments':sum(f),'elapsed_sec':time.time()-t0,'checkpoint_every':checkpoint_every}

def run(base):
    base=Path(base); inp=base/'input'/'edges.csv'; out=base/'results'; out.mkdir(exist_ok=True)
    e=load(inp); raw=inp.read_bytes(); norm=raw.replace(b'\r\n',b'\n').replace(b'\r',b'\n')
    h={'path':'input/edges.csv','bytes':len(raw),'sha256_actual':sha(raw),'sha256_normalized_lf':sha(norm),'expected_sha256':EXPECTED,'actual_matches_expected':sha(raw)==EXPECTED,'normalized_matches_expected':sha(norm)==EXPECTED}
    W(out/'metadata'/'input_hashes.json',h)
    gc={'edge_count':len(e),'edge_count_pass':len(e)==120,'versions':{},'difference_edges':[[i,j,a,b] for i,j,a,b in e if a!=b]}
    for v in 'AB':
      deg={c:[sum(1 for i,j,a,b in e if (a if v=='A' else b)==c and x in (i,j)) for x in range(16)] for c in 'RGB'}
      tris={c:[list(x) for x in triangles(e,v,c)] for c in 'RGB'}
      gc['versions'][v]={'color_edge_counts':{c:len(color(e,v,c)) for c in 'RGB'},'degree_vectors':deg,'degree_5_pass':all(all(x==5 for x in deg[c]) for c in 'RGB'),'monochromatic_triangles':tris,'no_monochromatic_triangle_pass':all(not x for x in tris.values())}
    gc['difference_count']=len(gc['difference_edges']); gc['difference_count_pass']=len(gc['difference_edges'])==16
    rec={}
    for v in 'AB':
      exp=reconstruct(v); act={(i,j):(a if v=='A' else b) for i,j,a,b in e}; mm=[{'edge':list(k),'expected':exp[k],'actual':act[k]} for k in exp if exp[k]!=act[k]]
      rec[v]={'matched':120-len(mm),'mismatches':mm}
    gc['appendix_reconstruction']=rec; gc['appendix_pass']=all(x['matched']==120 and not x['mismatches'] for x in rec.values()); W(out/'metadata'/'graph_checks.json',gc)
    t0=time.time(); A=enumerate_graph(e,'A',out); B=enumerate_graph(e,'B',out)
    mr=[]
    for k in range(1,7): mr.append({'k':k,'denominator':6**16,'A_numerator':A['moment_numerators'][k-1],'B_numerator':B['moment_numerators'][k-1],'B_minus_A_numerator':B['moment_numerators'][k-1]-A['moment_numerators'][k-1]})
    (out/'direct'/'moment_table.csv').write_text('k,denominator,A_numerator,B_numerator,B_minus_A_numerator\n'+'\n'.join(f"{x['k']},{x['denominator']},{x['A_numerator']},{x['B_numerator']},{x['B_minus_A_numerator']}" for x in mr)+'\n',encoding='utf-8')
    W(out/'direct'/'enumeration_A.json',A); W(out/'direct'/'enumeration_B.json',B)
    return mr


if __name__ == "__main__":
    from tempfile import mkdtemp
    from shutil import copyfile

    archived = Path(__file__).resolve().parents[1]
    base = Path(mkdtemp(prefix="ramsey17-"))
    print("Recomputation directory:", base, flush=True)
    (base / "input").mkdir()
    copyfile(archived / "input/edges.csv", base / "input/edges.csv")
    run(base)
    for name in ("A_distribution.csv", "B_distribution.csv", "moment_table.csv"):
        rel = Path("results/direct") / name
        def rows(path):
            with path.open(encoding="utf-8-sig", newline="") as stream:
                return list(csv.reader(stream))
        if rows(base / rel) != rows(archived / rel):
            raise ValueError(f"Mismatch: {name}")
        print("Matched:", name)
