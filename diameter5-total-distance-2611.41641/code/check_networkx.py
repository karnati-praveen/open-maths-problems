import networkx as nx
def W(G): return sum(sum(d.values()) for _, d in nx.all_pairs_shortest_path_length(G))//2
def theta(a,b,c):
    G=nx.Graph(); u,v='u','v'; nid=0
    for L in (a,b,c):
        prev=u
        for i in range(L-1):
            x=('p',L,nid); nid+=1; G.add_edge(prev,x); prev=x
        G.add_edge(prev,v)
    return G
G=theta(5,5,6)
print("theta(5,5,6): n",G.number_of_nodes(),"m",G.number_of_edges(),"diam",nx.diameter(G),"W",W(G))
g6=nx.from_graph6_bytes(b"NPDK?C@OK??@?@??g?G")
print("TB graph6: n",g6.number_of_nodes(),"m",g6.number_of_edges(),"diam",nx.diameter(g6),"W",W(g6),"iso to theta:",nx.is_isomorphic(G,g6))
# sanity from paper: n=12 max tree W=198 for d=5; C11 dup vertex W=197
def best_tree(n,d):
    best=-1;cnt=0
    for T in nx.nonisomorphic_trees(n):
        if nx.diameter(T)==d:
            cnt+=1; best=max(best,W(T))
    return best,cnt
print("n=12 d=5 best tree",best_tree(12,5))
C=nx.cycle_graph(11); C.add_node(11); C.add_edges_from([(11,x) for x in C.neighbors(0)])
print("C11+dup W",W(C),"diam",nx.diameter(C))
print("n=15 d=5 best tree",best_tree(15,5))
