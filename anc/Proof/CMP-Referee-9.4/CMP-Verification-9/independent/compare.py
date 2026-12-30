import csv,collections
def read(name):
    with open(name+'.csv') as f:
        r=csv.reader(f)
        next(r)
        result={}
        for m,b,n,k,p,h,j,g in r:
            key=(int(m),int(b))
            assert key not in result and len(j)==key[1]+1 and len(g)==key[1]
            assert set(j+g)<=set('+-') and j[-1]=='-'
            assert j.count('-')==g.count('-')
            result[key]=(int(n),int(k),j,g,int(p))
        assert set(result)=={(m,b) for m in range(2,161) for b in range(1,m//2+1)}
        return result
original=read("original")
for name,delta in [('same',0),('offset',262144)]:
    tab=read(name)
    qchange=0
    different=0
    for key,(n,k,j,g,p) in tab.items():
        N,K,J,G,P=original[key]
        assert k==K==28 and n==N+delta
        qchange+=j.count('-')!=J.count('-')
        different+=sum(a!=b for a,b in zip(j+g,J+G))
    if delta==0: assert different==0
    print(name,len(tab),'cases,',sum(len(r[2]+r[3]) for r in tab.values()),'signs,',different,'changed,',qchange,'changed counts, max q',max(r[2].count('-') for r in tab.values()),'precision',(min(r[4] for r in tab.values()),max(r[4] for r in tab.values())))
with open("extra.csv") as f:
    r=csv.DictReader(f)
    seen=set()
    qmax=0
    total=0
    for row in r:
        m,b=map(int,(row['m'],row['b']))
        assert (m,b) not in seen
        seen.add((m,b))
        j,g=row['jacobi'],row['orthogonal']
        assert len(j)==b+1 and len(g)==b and j[-1]=='-' and j.count('-')==g.count('-')
        total+=len(j)+len(g)
        qmax=max(qmax,g.count('-'))
    assert seen=={(m,b) for m in range(161,251) for b in range(1,m//2+1)}
    print('extra',len(seen),'cases,',total,'signs, max q',qmax)
with open('changes.csv','w',newline='') as f:
    writer=csv.writer(f)
    writer.writerow(['m','b','lower_N','upper_N','shift','first_pivot','old_pair','new_pair'])
    for (m,b),(n,k,j,g,p) in tab.items():
        N,K,J,G,P=original[m,b]
        assert j==J
        if g==G:continue
        i,t=[idx for idx,(u,v) in enumerate(zip(g,G)) if u!=v]
        assert i+1==t and g[i:t+1]==G[i:t+1][::-1]
        writer.writerow([m,b,N,n,k,i+1,G[i:t+1],g[i:t+1]])
