import Mathlib

/-! The theta graph Θ(5,5,6): two vertices joined by internally disjoint paths of
lengths 5, 5, 6.  It has 15 vertices and 16 edges (graph6 `NPDK?C@OK??@?@??g?G`).
We check in the kernel that its diameter is 5 and its total distance (Wiener index) W is 335.
(Cambie–Jooken et al., arXiv:2611.41641v1, conjecture that for d = 5 and 6 ≤ n ≤ 20, n ≠ 11,
some graph maximising W among n-vertex graphs of diameter 5 is a tree; the maximum over trees for
n = 15 is 334.) Distances are computed by n rounds of min-plus relaxation from the
adjacency relation; `inf` = 100 stands for "not yet reached". -/

def E : List (ℕ × ℕ) := [(0, 2), (0, 6), (0, 10), (1, 5), (1, 9), (1, 14), (2, 3), (3, 4), (4, 5), (6, 7), (7, 8), (8, 9), (10, 11), (11, 12), (12, 13), (13, 14)]

def adj (i j : ℕ) : Bool := E.any (fun e => (e.1 == i && e.2 == j) || (e.1 == j && e.2 == i))

def N : ℕ := 15

/-- d0: 0 on diagonal, 1 on edges, 100 otherwise -/
def d0 (i j : ℕ) : ℕ := if i = j then 0 else if adj i j then 1 else 100

/-- one relaxation round: d'(i,j) = min(d(i,j), min_k d(i,k) + d0(k,j)) -/
def relax (d : ℕ → ℕ → ℕ) (i j : ℕ) : ℕ :=
  (List.range N).foldl (fun m k => min m (d i k + d0 k j)) (d i j)

def tab (d : ℕ → ℕ → ℕ) : List (List ℕ) := (List.range N).map (fun i => (List.range N).map (fun j => d i j))

def fromTab (T : List (List ℕ)) (i j : ℕ) : ℕ := (T.getD i []).getD j 100

/-- iterate relaxation N times, tabulating each round (avoids recomputation) -/
def distTab : ℕ → List (List ℕ)
  | 0 => tab d0
  | (k+1) => tab (relax (fromTab (distTab k)))

def D : List (List ℕ) := distTab N

def allPairs : List (ℕ × ℕ) := (List.range N).flatMap (fun i => (List.range N).map (fun j => (i, j)))

/-- the graph is connected: every distance is finite (< 100) -/
theorem connected : allPairs.all (fun p => fromTab D p.1 p.2 < 100) = true := by decide +kernel

/-- diameter = 5 -/
theorem diameter_five : (allPairs.map (fun p => fromTab D p.1 p.2)).foldl max 0 = 5 := by decide +kernel

/-- total distance W = (sum over ordered pairs) / 2 = 335 -/
theorem wiener_335 : (allPairs.map (fun p => fromTab D p.1 p.2)).sum = 2 * 335 := by decide +kernel

/-- relaxation has converged (one more round changes nothing), so D is the true distance -/
theorem converged : tab (relax (fromTab D)) = D := by decide +kernel

#print axioms diameter_five
#print axioms wiener_335
#print axioms converged
