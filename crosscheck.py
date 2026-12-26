"""Independent recursive enumeration and controlled mutations. Python 3.10+."""
import argparse
import csv, hashlib, json, platform
from datetime import datetime, timezone
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from pathlib import Path

RGB = range(3)
weights = (3, 2, 1)
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()

def save(path, data):
    temp = path.with_suffix('.tmp')
    temp.write_text(json.dumps(data, ensure_ascii=False, indent=2), encoding='utf8')
    temp.replace(path)

def empty(n):
    return dict(count=0, fixed=[0]*3, colors=[[0]*3 for _ in range(2)],
                hist=[[0]*121 for _ in range(2)], freq=[[0]*121 for _ in range(2)])

def record(a, first, w, A, B):
    a['count'] += 1
    a['fixed'][first] += w
    for i, values in enumerate((A, B)):
        t = sum(values)
        a['hist'][i][t] += w
        a['freq'][i][t] += 1
        v = a['colors'][i]
        v[0] += w*values[0]
        v[1] += w*values[1]
        v[2] += w*values[2]

def walk(n, graphs, prefix=(), fault=None, trace=None):
    # Vertex order 0..n-1. Only count edges to already labelled vertices.
    masks = [[[sum(1<<i for i in range(j) if g[i,j]==c)
               for c in RGB] for j in range(n)] for g in graphs]
    a = empty(n)
    seen, A, B, labels = [0]*3, [0]*3, [0]*3, []
    mult = (2,3,1) if fault=='swap' else weights
    def visit(j,w):
        if j==n:
            if fault=='omit' and seen[1]==0:
                return
            record(a,labels[0],w,A,B)
            if trace is not None:
                trace[tuple(labels)] = (w,tuple(A),tuple(B))
            return
        for c in ((prefix[j],) if j<len(prefix) else RGB):
            u = (seen[c] & masks[0][j][c]).bit_count()
            v = (seen[c] & masks[1][j][c]).bit_count()
            labels.append(c)
            seen[c] |= 1<<j
            A[c] += u
            B[c] += v
            visit(j+1,w*mult[c])
            B[c] -= v
            A[c] -= u
            seen[c] ^= 1<<j
            labels.pop()
    visit(0,1)
    return a

def brute(n, graphs):
    # Tiny inputs only. No prefix masks or recursive score updates.
    trace = {}
    for x in product(RGB, repeat=n):
        def score(g):
            return tuple(sum(x[i]==x[j]==g[i,j]==c for i,j in combinations(range(n),2))
                         for c in RGB)
        trace[x] = (3**x.count(0)*2**x.count(1),score(graphs[0]),score(graphs[1]))
    return trace

def moments(h):
    return [sum(w*t**k for t,w in enumerate(h)) for k in range(1,7)]

def delta(a,fault=None):
    A,B = map(moments,a['hist'])
    return [(x-y if fault=='reverse' else y-x) for x,y in zip(A,B)]

def tests(graphs):
    two = [{(0,1):1},{(0,1):0}]
    tri = {(0,1):0,(1,2):1,(0,2):2}
    ids = [0,9,1,8,5,12]
    induced = [{(i,j):g[tuple(sorted((ids[i],ids[j])))] for i,j in combinations(range(6),2)}
               for g in graphs]
    runs = []
    blue = {(0,1):2}
    for n,G in [(2,two),(2,[blue,blue]),(3,[tri,tri]),(6,induced)]:
        actual = {}
        a = walk(n,G,trace=actual)
        expected = brute(n,G)
        bad = [x for x in expected if actual.get(x)!=expected[x]]
        runs.append(dict(n=n,first_edge=[g[0,1] for g in G],checked=len(expected),mismatches=len(bad),first=bad[:1],
                         passed=not bad and len(actual)==len(expected)==a['count']==3**n,
                         sample=[(x,actual.get(x),expected[x]) for x in expected if n==2 or
                                 (n==3 and len(set(x))==3)],freq=a['freq'][0][:4]))
    # Each mutation changes the real production routine on the same two-point fixture.
    def observe(fault):
        a=walk(2,two,fault=fault)
        return dict(count=a['count'],mass=sum(a['hist'][0]),fixed=a['fixed'],
                    diff=delta(a,fault),hits=[h[1] for h in a['hist']])
    target=dict(count=9,mass=36,fixed=[18,12,6],diff=[5]*6,hits=[4,9])
    faults=[]
    for fault,key in [('swap','fixed'),('reverse','diff'),('omit','mass')]:
        before,broken,after=observe(None),observe(fault),observe(None)
        detected=broken[key]!=target[key]
        faults.append(dict(fault=fault,detector=key,expected=target,baseline=before,
                           mutated=broken,restored=after,detected=detected,
                           passed=before==after==target and detected))
    return dict(samples=runs,faults=faults,passed=all(t['passed'] for t in runs+faults))

def add(a,b):
    if isinstance(a,dict): return {k:add(a[k],b[k]) for k in a}
    if isinstance(a,list): return [add(x,y) for x,y in zip(a,b,strict=True)]
    return a+b

def load_graphs(path):
    with path.open(encoding='utf-8-sig',newline='') as f:
        rows=list(csv.DictReader(f))
    graphs=[{(int(r['i']),int(r['j'])):'RGB'.index(r[x]) for r in rows} for x in 'AB']
    if len(rows)!=120 or any(set(g)!=set(combinations(range(16),2)) for g in graphs):
        raise ValueError('edge coverage')
    for g in graphs:
        if any(sum(v in pair and val==c for pair,val in g.items())!=5 for v in range(16) for c in RGB):
            raise ValueError('degree')
        if any(g[i,j]==g[j,k]==g[i,k] for i,j,k in combinations(range(16),3)):
            raise ValueError('triangle')
    if sum(graphs[0][k]!=graphs[1][k] for k in graphs[0])!=16:
        raise ValueError('wrong graph pair')
    return graphs

def run(out, small=False):
    root=Path(__file__).resolve().parent/"experiment"
    edge=root/"input/edges.csv"
    out.mkdir(parents=True,exist_ok=False)
    start=datetime.now(timezone.utc)
    key=dict(edges_sha256=sha(edge),script_sha256=sha(__file__))
    if key["edges_sha256"]!="462af1c0db52c4e1d7ee0dd4214aedfa7353e722a9e76a81d1cc9ed6a9fa8c32":
        raise ValueError("Unexpected input bytes")
    graphs=load_graphs(edge)
    check=tests(graphs)
    save(out/"tests.json",check)
    if not check["passed"]: raise ValueError("Check tests.json")
    print("Small fixtures and three mutations passed",flush=True)
    if small: return
    a=empty(16)
    for prefix in product(RGB,repeat=3):
        block=walk(16,graphs,prefix)
        if (block["count"]!=3**13 or
            any(sum(h)!=prod(weights[c] for c in prefix)*6**13 for h in block["hist"])):
            raise ValueError(str(prefix))
        a=add(a,block)
        print(prefix,a["count"],flush=True)
    save(out/"raw.json",dict(key=key,python=platform.python_version(),
                             start=start.isoformat(),stop=datetime.now(timezone.utc).isoformat(),data=a))
    result=compare(a,root)
    save(out/"review.json",result)
    if not result["passed"]: raise ValueError("Check review.json")
    print(result)

def compare(a,root):
    # First access to previous distributions is AFTER the new raw output has been saved.
    M=6**16
    checks=dict(coverage=a['count']==3**16, fixed=a['fixed']==[w*6**15 for w in weights])
    mismatches=[]
    for i,x in enumerate('AB'):
        checks[x+'_mass']=sum(a['hist'][i])==M and sum(a['freq'][i])==3**16
        checks[x+'_colors']=[F(v,M) for v in a['colors'][i]]==[F(10),F(40,9),F(10,9)]
        with (root/'results'/'direct'/(x+'_distribution.csv')).open(encoding='utf-8-sig',newline='') as f:
            old=list(csv.DictReader(f))
        if sorted(int(r['N']) for r in old)!=list(range(121)): raise ValueError('bad Day1 bins')
        for row in old:
            t=int(row['N'])
            for field,k in [('weighted','hist'),('unweighted','freq')]:
                if int(row[field])!=a[k][i][t]:
                    mismatches.append([x,t,field,int(row[field]),a[k][i][t]])
    diff=delta(a)
    r,g,b=F(1,2),F(1,3),F(1,6)
    theory=11520*(r*g*b)**2*prod((1-2*x)**2+2*y*z for x,y,z in [(r,g,b),(g,b,r),(b,r,g)])
    checks.update(bins=not mismatches,lower=diff[:5]==[0]*5,
                  sixth=diff[5]*theory.denominator==M*theory.numerator)
    result=dict(checks=checks,mismatches=mismatches,moments=list(map(moments,a['hist'])),
                denominator=M,difference=diff,formula=str(theory),passed=all(checks.values()))
    return result

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output",type=Path,help="new output directory")
    parser.add_argument("--small",action="store_true",help="only the small cases and fault injections")
    args=parser.parse_args()
    run(args.output,args.small)
