import networkx as nx, itertools, sys
def W(G): return sum(sum(d.values()) for _, d in nx.all_pairs_shortest_path_length(G))//2
def theta(a,b,c):
    G=nx.Graph(); nid=[0]
    def nv(): nid[0]+=1; return nid[0]
    for L in (a,b,c):
        prev='u'
        for i in range(L-1):
            x=nv(); G.add_edge(prev,x); prev=x
        G.add_edge(prev,'v')
    return G
for n in range(13,21):
    bt=max((W(T) for T in nx.nonisomorphic_trees(n) if nx.diameter(T)==5), default=None)
    best=(-1,None)
    for a in range(1,n):
        for b in range(a,n):
            c=n+1-a-b
            if c<b: continue
            if a==1 and b==1: continue
            G=theta(a,b,c)
            if G.number_of_nodes()!=n: continue
            if nx.diameter(G)==5: best=max(best,(W(G),('theta',a,b,c)))
            # theta + pendant(s) at any vertex, keeping n: use theta on n-1 plus one leaf
    for a in range(1,n):
        for b in range(a,n):
            c=n-a-b
            if c<b or (a==1 and b==1): continue
            G0=theta(a,b,c)
            if G0.number_of_nodes()!=n-1: continue
            for x in list(G0.nodes()):
                G=G0.copy(); G.add_edge(x,'leaf')
                if nx.diameter(G)==5: best=max(best,(W(G),('theta+leaf',a,b,c)))
    print(n,"best tree(d=5)",bt,"| best theta-type",best, "<-- beats trees" if best[0]>bt else "",flush=True)
