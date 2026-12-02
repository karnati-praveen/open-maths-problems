# Referee Report on Counterexample to Conjecture 3.8 (`arXiv:1710.02518`)

**Verdict: COUNTEREXAMPLE VALID**

Conjecture 3.8 of Olarte, Santos, Spreer, and Stump (*The EKR property for flag pure simplicial complexes without boundary*, arXiv:1710.02518v2; Conjecture 3.5 in the JCTA version) is **false already for $d = 2$**. Every hypothesis of the conjecture holds for the suspension $D$ of the 5-cycle—even under much stronger topological conditions such as being a flag 2-sphere (the boundary of the pentagonal bipyramid)—the pair $(U_1, U_2)$ is an exact dual pair in $D$ under Definition 2.1, and no dual pair in the boundary complex of the 3-dimensional cross-polytope (the octahedron) is isomorphic to $(U_1, U_2)$ under Definition 2.3.

All checks below were implemented independently in [verify_counterexample.py](code/verify_counterexample.py) and [check_minimal_size.py](code/check_minimal_size.py).

---

## 1. Verification of Hypotheses on $D$

Let $D$ be the suspension of the 5-cycle $0\text{-}1\text{-}2\text{-}3\text{-}4\text{-}0$ with apexes $5, 6$, having facets $\{i, i+1 \bmod 5, a\}$ for $i \in \{0,1,2,3,4\}$ and $a \in \{5,6\}$.

1. **Pure and 2-dimensional:** $D$ has 7 vertices, 15 edges, 10 facets (all triangles of cardinality 3), and 33 faces total (including $\emptyset$). Every facet has dimension $2$, so $D$ is pure of dimension $2$.
2. **Flag:** Computing all cliques of the 1-skeleton of $D$ yields the exact same 33 faces as $D$ (no non-face of size $\ge 3$ has all its edges present; in particular, there are no 4-cliques because $\{5,6\}$ is a non-edge and $C_5$ is triangle-free).
3. **Without boundary:** Every non-maximal simplex of $D$ is contained in at least two facets:
   - $\emptyset$ is contained in all $10$ facets;
   - vertices $0,\dots,4$ are each in $4$ facets, and vertices $5,6$ are each in $5$ facets;
   - every one of the $15$ edges is contained in **exactly 2** facets.
4. **Stronger topological properties:** The vertex links are $\operatorname{lk}_D(i) \cong C_4$ for $i \in \{0,\dots,4\}$ and $\operatorname{lk}_D(5) \cong \operatorname{lk}_D(6) \cong C_5$, with Euler characteristic $\chi(D) = 7 - 15 + 10 = 2$. Thus $D$ is a connected normal pseudomanifold, a closed flag simplicial 2-manifold, and in fact a flag 2-sphere (combinatorially the boundary of the convex pentagonal bipyramid).

---

## 2. Exact Dual Pair Computation

Under Definition 2.1 (arXiv:1710.02518v2), $U^*$ ranges over all faces of $D$, including the empty face $\emptyset$ (as confirmed in the proof of Proposition 2.2(3), arXiv:1710.02518v2: *"observe that $\emptyset^* = D$ and $D^* = \emptyset$"*).

Let
$$U_1 = \langle \{1,5\}, \{2,5\}, \{4,6\} \rangle, \qquad U_2 = \langle \{4,5\}, \{1,2,6\} \rangle.$$
All generators are faces of $D$ ($\{1,5\}, \{2,5\}, \{4,6\}, \{4,5\}$ are edges; $\{1,2,6\}$ is a triangle). Direct evaluation over all 33 faces of $D$ (including $\emptyset$, which belongs to neither $U_1^*$ nor $U_2^*$ because $U_1, U_2 \neq \emptyset$) gives:
- $|U_1| = 8$, $|U_2^*| = 8$, and $U_1 = U_2^*$;
- $|U_2| = 4$, $|U_1^*| = 4$, and $U_2 = U_1^*$;
- $\min(U_1) = \{\{1,5\}, \{2,5\}, \{4,6\}\}$ and $\min(U_2) = \{\{4,5\}, \{1,2,6\}\}$;
- $E(U_1) = E(U_2) = \{1,2,4,5,6\}$.

---

## 3. Exhaustive Octahedron Enumeration vs. $(U_1, U_2)$

The boundary complex $\partial\beta_3$ of the 3-dimensional cross-polytope (the octahedron $O$) has 6 vertices partitioned into 3 opposite pairs, 12 edges, 8 triangles, and $1 + 6 + 12 + 8 = 27$ faces total. By Proposition 2.2(2), every dual pair in $O$ arises as $(U^*, U^{**})$ for an upper set $U = \langle A \rangle$, where $A$ is an antichain of faces of $O$.

Exhaustively enumerating all $15{,}936$ antichains of $O$ in [verify_counterexample.py](code/verify_counterexample.py) yields:
- **256** distinct ordered dual pairs $(U_1', U_2')$ in $O$;
- **14** isomorphism classes under Definition 2.3 (allowing arbitrary bijections $\varphi: E(U) \to E(U')$ and interchanging $U_1'$ and $U_2'$).

The canonical signature of $(U_1, U_2)$ is absent from all 14 classes. (The closest class in $O$ has $\min(U_2') = \{\{3,5\}, \{0,2,4\}\}$ and $\min(U_1') = \{\{0,5\}, \{2,3\}, \{3,4\}, \{4,5\}\}$, which picks up an extra minimal edge $\{2,3\}$ corresponding to $\{2,4\}$ below.)

---

## 4. Human-Readable Proof of Non-Isomorphism

Suppose for contradiction that some dual pair $U' = (U_1', U_2')$ in the octahedron $O = \partial\beta_3$ is isomorphic to $U = (U_1, U_2)$ via a bijection $\varphi: \{1,2,4,5,6\} \to E(U') \subseteq V(O)$. Up to interchanging $U_1'$ and $U_2'$, writing $u_k = \varphi(k)$ for $k \in \{1,2,4,5,6\}$, we must have:
$$\min(U_1') = \bigl\{\{u_1,u_5\}, \{u_2,u_5\}, \{u_4,u_6\}\bigr\}, \qquad \min(U_2') = \bigl\{\{u_4,u_5\}, \{u_1,u_2,u_6\}\bigr\}.$$

1. Since $\{u_1, u_2, u_6\} \in U_2' \subseteq O$ is a triangle of $O$, the vertices $u_1, u_2, u_6$ must lie in the three distinct opposite pairs of $O$. Denote their respective opposite vertices in $O$ by $u_1', u_2', u_6'$.
2. Because $u_4, u_5$ are distinct from $u_1, u_2, u_6$, we have $u_4, u_5 \in \{u_1', u_2', u_6'\}$.
3. Since $\{u_1, u_5\}$ and $\{u_2, u_5\}$ are faces (edges) of $O$, $u_5$ cannot be opposite $u_1$ or $u_2$. Hence $u_5 \notin \{u_1', u_2'\}$, forcing $u_5 = u_6'$.
4. Consequently $u_4 \in \{u_1', u_2'\}$. By symmetry between $u_1$ and $u_2$ in the generators, assume without loss of generality that $u_4 = u_1'$.
5. Then $u_4 = u_1'$ and $u_2$ lie in different opposite pairs of $O$, so $\{u_4, u_2\}$ **is an edge of $O$**.
6. Notice that $\{u_4, u_2\}$ intersects both minimal elements of $U_2'$: it meets $\{u_4, u_5\}$ at $u_4$ and $\{u_1, u_2, u_6\}$ at $u_2$. Therefore $\{u_4, u_2\} \in (U_2')^*$.
7. However, $\{u_4, u_2\}$ contains none of $\{u_1, u_5\}$, $\{u_2, u_5\}$, $\{u_4, u_6\}$ (each of those three edges contains $u_5$ or $u_6$, neither of which is in $\{u_4, u_2\}$), so $\{u_4, u_2\} \notin U_1'$.

This contradicts $(U_2')^* = U_1'$. Hence no dual pair in $O$ is isomorphic to $(U_1, U_2)$. $\square$

*(Intuitively: in the suspension of $C_5$, $\{4, 2\}$ is a non-edge, preventing $\{4, 2\}$ from entering $U_2^*$; in the octahedron, $\{u_1, u_2, u_6\}$ and $\{u_1, u_5\}, \{u_2, u_5\}$ force $u_5$ opposite $u_6$ and $u_4$ opposite one of $u_1, u_2$, forcing the other of $\{u_4, u_2\}$ or $\{u_4, u_1\}$ to be an edge of $O$.)*

---

## 5. Loopholes Examined

### Loophole 1: Does Definition 2.3 ("isomorphic") allow something we missed?
**Ruled out.** Definition 2.3 (arXiv:1710.02518v2) states:
> *"Let $U = (U_1, U_2)$ be a dual pair for a complex $D$ and $U' = (U_1', U_2')$ be a dual pair for a complex $D'$. We say that $U$ and $U'$ are isomorphic if there exists a bijection $\varphi : E(U) \to E(U')$ such that, up to interchanging $U_1'$ and $U_2'$, a face $\sigma$ is a minimal element in $U_i$ if and only if $\varphi(\sigma)$ is a minimal element in $U_i'$.*
> *In particular, this definition means that $(U_1, U_2)$ and $(U_2, U_1)$ are isomorphic. Moreover, observe that we do not assume $D$ and $D'$ to be isomorphic complexes or to have the same number of vertices."*

Our proof and exhaustive enumeration test all bijections $\varphi : E(U) \to E(U')$ (not just restrictions of complex isomorphisms) and allow swapping $U_1' \leftrightarrow U_2'$. There is no unmodeled freedom in Definition 2.3.

### Loophole 2: Could "flag complex without boundary" mean a stronger class (pseudomanifold, normal pseudomanifold, manifold, sphere)?
**Ruled out.** First, the paper defines "without boundary" explicitly on arXiv:1710.02518v2:
> *"We say that a pure simplicial complex is without boundary if every non-maximal simplex is contained in at least two facets."*

And pseudo-manifold / simplicial manifold on arXiv:1710.02518v2:
> *"By a simplicial manifold we mean a simplicial complex whose underlying set is homeomorphic to a closed manifold. By a pseudo-manifold we mean a pure simplicial complex $C$, such that every ridge of $C$ (i.e., a codimension 1 face of $C$) is contained in exactly two facets of $C$ (this is sometimes also called a weak pseudo-manifold, and an additional connectivity condition is imposed on pseudo-manifolds)."*

Even if Conjecture 3.8 were strengthened to require $D$ to be a connected pseudomanifold, normal pseudomanifold, closed simplicial manifold, topological sphere, or even the boundary of a convex simplicial 3-polytope, **$D = \Sigma C_5$ already satisfies all of these properties**, so no such strengthening rescues Conjecture 3.8.

### Loophole 3: Could Conjecture 3.8 be intended only for links or outerlinks?
**Ruled out.** First, the stated conjecture (arXiv:1710.02518v2) contains no such restriction:
> *"Conjecture 3.8. Let $U = (U_1, U_2)$ be a dual pair in a $d$-dimensional flag simplicial complex without boundary $D$. Then, $U$ is isomorphic to a dual pair in the boundary complex of the $(d + 1)$-dimensional cross-polytope."*

Moreover, it is explicitly motivated by Proposition 3.7 (arXiv:1710.02518v2), which holds for *every* flag 1-dimensional complex $D$ and is then applied to edge links $\operatorname{lk}_C(ab)$ in Corollary 3.9 (arXiv:1710.02518v2).

Second, even if Conjecture 3.8 were restricted to vertex links, edge links, or 1-vertex outerlinks of higher-dimensional flag spheres/manifolds, $D = \Sigma C_5$ still occurs (verified in [verify_counterexample.py](code/verify_counterexample.py)):
- **As a vertex link (and outerlink of a vertex) in a flag 3-sphere:** In $C_3 = D * S^0$ (a pure, flag, 3-dimensional sphere without boundary), the link of either apex vertex $v$—and hence also the outerlink of $\{v\}$ under Definition 3.3 (arXiv:1710.02518v2)—is $D$ itself.
- **As an edge link in a flag 4-sphere:** In $C_4 = D * C_4$ (a pure, flag, 4-dimensional sphere without boundary), the link $\operatorname{lk}_{C_4}(ab)$ of any edge $ab$ of $C_4$ is $D$ itself.

*(Note: Conjecture 3.8 is an independent side conjecture motivated by Proposition 3.7; falsifying Conjecture 3.8 does **not** invalidate Theorem 1.7 or Theorem 3.1, which only use the $d=1$ case, Proposition 3.7.)*

---

## 6. Minimal Vertex Count

**Minimal size: $7$ vertices.**

In [check_minimal_size.py](code/check_minimal_size.py), all $2^{\binom{n}{2}}$ labeled graphs for $n = 1, 2, 3, 4, 5, 6$ (total $33{,}867$ graphs) were checked exhaustively by computing their clique complexes:
- For $n \in \{1, 2, 3, 4, 5\}$: there are **$0$** pure flag 2-complexes without boundary (and **$0$** non-pure 2-dimensional flag complexes in which every non-maximal face lies in $\ge 2$ facets).
- For $n = 6$: there is **exactly $1$** flag 2-complex without boundary up to isomorphism (pure or non-pure): the 4-regular 12-edge graph $K_{2,2,2}$ (degree sequence `[4, 4, 4, 4, 4, 4]`, 8 triangles), whose clique complex is the **octahedron** $\partial\beta_3$ itself.

Since every dual pair in the octahedron is trivially isomorphic to a dual pair in the octahedron, no counterexample exists on $\le 6$ vertices. Therefore, the $7$-vertex suspension of $C_5$ has the strictly smallest possible number of vertices among flag 2-complexes without boundary.
