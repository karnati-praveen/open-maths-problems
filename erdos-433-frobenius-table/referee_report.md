# Independent Referee Report — Erdős Problem #433

> Edited for publication: local file links were replaced by plain file names. The referee wrote its code blind, before seeing the claimed values. The claimed-value files it compared against (`c_k3.txt` ... `c_k8.txt`) hold the same values as [`data/`](data/). Only `solve_blind.cpp` is published, as [`code/referee_solve_blind.cpp`](code/referee_solve_blind.cpp), with the edits listed at its top. The referee's own ranges were k=3,4: n<=40; k=5: n<=60; k=6: n<=44; k=7: n<=36; k=8: n<=30.


**Problem:** [Erdős Problem #433](https://www.erdosproblems.com/433)  
Let $G(A)$ denote the Frobenius number of a finite set $A \subset \mathbb{Z}_{>0}$ with $\gcd(A) = 1$, and for $2 \le k < n$,
$$g(k, n) = \max \{ G(A) : A \subseteq \{1, \dots, n\},\; |A| = k,\; \gcd(A) = 1 \}.$$

---

## Summary of Verdicts

| Task | Verdict | Summary |
|---|---|---|
| **Task 1 (Blind Computation)** | **CONFIRMED** | Computed all 217 values across $k \in \{3,\dots,8\}$ in $0.152\text{ s}$ (and cross-checked in $0.873\text{ s}$ without intermediate pruning); all satisfy Dixmier's bounds and $g(2,n) = (n-1)(n-2)-1$. |
| **Task 2 (Comparison & Spot-Check)** | **CONFIRMED** | **0 disagreements** across all 217 $(k,n)$ pairs in our Task 1 range; **0 errors** across all 277 argmax sets in `c_k3.txt`–`c_k8.txt` verified via an independent Python Dijkstra solver. |
| **Task 3(a) (OEIS Numerical Check)** | **CONFIRMED** | 0 mismatches for $k=3$ ($4 \le n \le 40$) vs. `A047838(n-2)` and for $k=4$ ($5 \le n \le 40$) vs. `A183859(n-4)` (and the extra claimed entries up to $n=70$ also match). |
| **Task 3(b) (Proof for all $n$)** | **CONFIRMED (conditional on Dixmier 1990)** | Extremal-set closed forms and OEIS offset conventions are proven algebraically for all $n \ge k+1$. The upper-bound half for all $n$ relies on Dixmier's (1990) exact determination for $k-1 \mid n, n-1, n-2$ (paywalled original not read directly, though independently corroborated; $k=3$ also follows from Lewin 1972). |
| **Task 3(c) (OEIS & Literature Search)** | **CONFIRMED (none found in OEIS for $k \ge 5$)** | Rows $k=5,6,7,8$ and the triangle by rows do not appear in OEIS; `A047838` and `A183859` do not mention Frobenius numbers or Erdős #433. Literature summary below. |

---

## Task 1 — Blind Computation

### Implementation & Files
All code was written from scratch in its own working folder prior to inspecting any file in the claimed-values folder:
- [`code/referee_solve_blind.cpp`](code/referee_solve_blind.cpp) (compiled with `g++ -O3 -std=c++17` to `solve_blind.exe`)
- `verify_no_mi.cpp` (independent verification run without the intermediate residue-table upper-bound pruning)
- Output values: `ref_values.txt` (217 lines `"k n g(k,n)"`) and `ref_sets.txt`

### Algorithm & Proven Pruning Bounds
For fixed $k$, we compute $g(k,n) = \max\bigl(g(k,n-1),\; \max_{\max(A)=n} G(A)\bigr)$ incrementally in $n$. Given $A = \{a_1 < \dots < a_k = n\}$, $G(A)$ is computed via the shortest-path residue table $d[r] = \min\{s \in \langle A \rangle : s \equiv r \pmod{a_1}\}$ so that $G(A) = \max_{0 \le r < a_1} d[r] - a_1$.

Only the following **proven** pruning bounds are used:
1. **$a_1 \ge 2$:** If $1 \in A$, then $G(A) = -1 < 0 \le \lfloor \frac{n-2}{k-1} \rfloor (n - k + 1) - 1$ for $n > k \ge 2$.
2. **Brauer-type prefix bound:** At recursion depth $i$ ($1 \le i < k$), let $A_i = \{a_1, \dots, a_i\}$, $g_i = \gcd(A_i)$, and $M_i = \max_{r \equiv 0 \pmod{g_i}} d_i[r]$. Every multiple of $g_i$ strictly exceeding $M_i - a_1$ lies in $\langle A_i \rangle$. Letting $d_j = \gcd(A_j)$ for $j = i,\dots,k$ (so $d_i = g_i$, $d_k = 1$), Brauer's induction step gives
   $$G(A) \le (M_i - a_1) + \sum_{j=i+1}^k \left(\frac{d_{j-1}}{d_j} - 1\right) a_j \le M_i - a_1 + (g_i - 1)n,$$
   using $\sum (r_j - 1) \le \prod r_j - 1 = g_i - 1$ for integers $r_j \ge 1$. If $M_i - a_1 + (g_i - 1)n \le \text{best}$, the branch is pruned. (At $i=1$, $M_1 = 0$ and $g_1 = a_1$, giving $G(A) \le (a_1 - 1)n - a_1$.)
3. **Coprimality at leaf:** At depth $k-1$ before adding $a_k = n$, branches with $\gcd(g_{k-1}, n) \ne 1$ are skipped.

### Sanity Checks & Runtime
- **$k=2$ sanity check:** Verified by unpruned brute force for $3 \le n \le 20$ that $g(2,n) = (n-1)(n-2)-1$ (attained by $\{n-1, n\}$, since $G(a,b) = (a-1)(b-1)-1$ is maximized when $a=n-1, b=n$).
- **Unpruned cross-check (small $n$):** Matched unpruned enumeration (`brute_force_unpruned`) for $k=3,\dots,8$ on $k+1 \le n \le \min(22, k+15)$.
- **No-$M_i$-pruning cross-check (full range):** `verify_no_mi.cpp` reproduced all 217 values in `ref_values.txt` identically in **$0.873\text{ s}$** without the $M_i$ pruning bound.
- **Dixmier's bounds check:** Every value in `ref_values.txt` satisfies
  $$\left\lfloor \frac{n-2}{k-1} \right\rfloor (n-k+1) - 1 \le g(k,n) \le \left(\left\lceil \frac{n-1}{k-1} \right\rceil - 1\right) n - 1.$$
  *(Note: [erdosproblems.com/433](https://www.erdosproblems.com/433) previously had a typo writing $\lfloor \frac{n-1}{k-1}\rfloor$ instead of $\lceil \frac{n-1}{k-1}\rceil$ in the upper bound—pointed out in its comments; with floor, e.g. $k=3, n=4$ gives $0 \cdot 4 - 1 = -1 < 1$.)*
- **Runtimes (`solve_blind.exe`):**
  - $k=3$ ($4 \le n \le 40$): $0.000367\text{ s}$
  - $k=4$ ($5 \le n \le 40$): $0.001308\text{ s}$
  - $k=5$ ($6 \le n \le 60$): $0.017171\text{ s}$
  - $k=6$ ($7 \le n \le 44$): $0.006922\text{ s}$
  - $k=7$ ($8 \le n \le 36$): $0.003527\text{ s}$
  - $k=8$ ($9 \le n \le 30$): $0.001513\text{ s}$
  - Total (including sanity & unpruned cross-checks): **$0.15216\text{ s}$**.

*(Observation of interest: $g(k,n)$ is not always strictly increasing in $n$: e.g., $g(7,21) = g(7,22) = 47$ and $g(8,25) = g(8,26) = 59$.)*

---

## Task 2 — Comparison with Claimed Values & Argmax Sets

Comparison was performed via `compare_task2.py` against `c_k3.txt`–`c_k8.txt` using an independent Python Dijkstra Frobenius implementation (`frobenius_dijkstra`).

- **File ranges in the claimed-values folder:**
  - `c_k3.txt`: 67 lines ($4 \le n \le 70$)
  - `c_k4.txt`: 66 lines ($5 \le n \le 70$)
  - `c_k5.txt`: 55 lines ($6 \le n \le 60$)
  - `c_k6.txt`: 38 lines ($7 \le n \le 44$)
  - `c_k7.txt`: 29 lines ($8 \le n \le 36$)
  - `c_k8.txt`: 22 lines ($9 \le n \le 30$)
- **Disagreements on Task 1 range (217 pairs):** **0 disagreements**, **0 missing entries**. (The 60 extra entries are $k=3,4$ for $41 \le n \le 70$.)
- **Verification of ALL 277 claimed argmax sets:** Every set has size $k$, lies in $\{1,\dots,n\}$, has $\gcd(A)=1$, and yields `frobenius_dijkstra(A) == claimed g(k,n)` (**0 errors**).
- **14 explicit spot-checks:**
  - $k=3, n=10$: $\{5, 9, 10\} \implies G = 31$ (claimed 31, ref 31)
  - $k=3, n=39$: $\{19, 38, 39\} \implies G = 683$ (claimed 683, ref 683)
  - $k=3, n=40$: $\{20, 39, 40\} \implies G = 721$ (claimed 721, ref 721)
  - $k=4, n=15$: $\{5, 10, 14, 15\} \implies G = 51$ (claimed 51, ref 51)
  - $k=4, n=40$: $\{13, 26, 39, 40\} \implies G = 467$ (claimed 467, ref 467)
  - $k=5, n=15$: $\{11, 12, 13, 14, 15\} \implies G = 32$ (claimed 32, ref 32)
  - $k=5, n=31$: $\{27, 28, 29, 30, 31\} \implies G = 188$ (claimed 188, ref 188)
  - $k=5, n=60$: $\{15, 30, 45, 59, 60\} \implies G = 811$ (claimed 811, ref 811)
  - $k=6, n=20$: $\{4, 8, 12, 16, 19, 20\} \implies G = 53$ (claimed 53, ref 53)
  - $k=6, n=44$: $\{39, 40, 41, 42, 43, 44\} \implies G = 311$ (claimed 311, ref 311)
  - $k=7, n=22$: $\{4, 8, 12, 16, 17, 20, 21\} \implies G = 47$ (claimed 47, ref 47)
  - $k=7, n=36$: $\{6, 12, 18, 24, 30, 35, 36\} \implies G = 169$ (claimed 169, ref 169)
  - $k=8, n=26$: $\{4, 8, 12, 16, 20, 21, 24, 25\} \implies G = 59$ (claimed 59, ref 59)
  - $k=8, n=30$: $\{5, 10, 15, 20, 24, 25, 29, 30\} \implies G = 91$ (claimed 91, ref 91)

---

## Task 3 — OEIS Claims & Literature

### (a) Numerical Verification
- $k=3$: `g(3, n) == floor((n-2)^2 / 2) - 1` holds with **0 mismatches** over $4 \le n \le 40$ (and over $4 \le n \le 70$ in `c_k3.txt`).
- $k=4$: `g(4, n) == (n-4) - 1 + ceil((n-4)^2 / 3)` holds with **0 mismatches** over $5 \le n \le 40$ (and over $5 \le n \le 70$ in `c_k4.txt`).

### (b) Proof Status for All $n$ & OEIS Offset Check

**OEIS definitions & offset conventions (verified directly via `oeis.org` JSON API):**
- [A047838](https://oeis.org/A047838): `a(m) = floor(m^2/2) - 1`, **offset `2,2`**, data `1, 3, 7, 11, 17, 23, 31, ...` starting at $m = 2$. Thus $A047838(n-2)$ is indexed at $m = n - 2 \ge 2$ ($n \ge 4$), giving $A047838(2) = 1 = g(3,4)$. **Offset matches.**
- [A183859](https://oeis.org/A183859): `a(m) = m - 1 + ceiling((m^2)/3)`, **offset `1,2`**, data `1, 3, 5, 9, 13, 17, 23, ...` starting at $m = 1$. Thus $A183859(n-4)$ is indexed at $m = n - 4 \ge 1$ ($n \ge 5$), giving $A183859(1) = 1 = g(4,5)$. **Offset matches.**

**Closed forms for the three extremal sets ($n \ge k+1$):**
1. **Case $k-1 \mid n$:** Let $n = (k-1)q$ ($q \ge 2$ since $n \ge k+1 > k-1$). In $A = \{q, 2q, \dots, (k-2)q, n-1, n\}$, the elements $2q, \dots, (k-2)q$ and $n=(k-1)q$ are all multiples of $q$, so $\langle A \rangle = \langle q, n-1 \rangle$. Since $\gcd(q, n-1) = 1$, Sylvester's two-variable formula gives
   $$G(A) = q(n-1) - q - (n-1) = (q-1)(n-2) - 1.$$
2. **Case $k-1 \mid n-1$:** Let $n-1 = (k-1)q$ ($q \ge 2$ since $n \ge k+1$). In $A = \{q, 2q, \dots, (k-1)q, n\}$, the elements $2q, \dots, (k-1)q$ are multiples of $q$, so $\langle A \rangle = \langle q, n \rangle$. Since $\gcd(q, n) = 1$,
   $$G(A) = qn - q - n = (q-1)(n-1) - 1.$$
3. **Case $k-1 \mid n-2$:** Let $n-2 = (k-1)q$ ($q \ge 1$ since $n \ge k+1$), and $A = \{n-k+1, \dots, n\}$. With $a = n - k + 1 \ge 2$ and $s = k - 1$, sums of $t \ge 1$ elements of $A$ cover exactly the interval $[ta, t(a+s)]$. Consecutive intervals overlap or touch iff $(t+1)a \le t(a+s)+1 \iff t \ge \lceil (a-1)/s \rceil$. Setting $t_0 = \lceil (a-1)/s \rceil = \lfloor (a-2)/s \rfloor + 1 = \lfloor (n-2)/(k-1) \rfloor = q$, every integer $\ge t_0 a$ is representable while $t_0 a - 1$ is not (since $(t_0-1)(a+s) \le t_0 a - 2$). Hence (Roberts' formula for difference $1$):
   $$G(A) = q(n-k+1) - 1.$$

**Verification against OEIS formulas:**
- **For $k=3$ ($k-1 = 2$, $n \ge 4$):**
  - If $n = 2q$ ($2 \mid n$): $G(A) = (q-1)(2q-2)-1 = 2(q-1)^2 - 1$. Also $m = n-2 = 2q-2$, so $\lfloor (2q-2)^2/2 \rfloor - 1 = 2(q-1)^2 - 1$. (Notice $2 \mid n-2$ as well: writing $n = 2q'+2$ with $q' = q-1$ gives $G(\{n-2,n-1,n\}) = q'(2q')-1 = 2(q-1)^2-1$, identical.)
  - If $n = 2q+1$ ($2 \mid n-1$): $G(A) = (q-1)(2q) - 1 = 2q^2 - 2q - 1$. Also $m = n-2 = 2q-1$, so $\lfloor (2q-1)^2/2 \rfloor - 1 = \lfloor (4q^2-4q+1)/2 \rfloor - 1 = 2q^2 - 2q - 1$.
- **For $k=4$ ($k-1 = 3$, $n \ge 5$):**
  - If $n = 3q$ ($3 \mid n$, $q \ge 2$): $G(A) = (q-1)(3q-2)-1 = 3q^2 - 5q + 1$. With $m = 3q-4$: $(3q-5) + \lceil (9q^2-24q+16)/3 \rceil = (3q-5) + (3q^2 - 8q + 6) = 3q^2 - 5q + 1$.
  - If $n = 3q+1$ ($3 \mid n-1$, $q \ge 2$): $G(A) = (q-1)(3q)-1 = 3q^2 - 3q - 1$. With $m = 3q-3$: $(3q-4) + \lceil (3q-3)^2/3 \rceil = (3q-4) + (3q^2 - 6q + 3) = 3q^2 - 3q - 1$.
  - If $n = 3q+2$ ($3 \mid n-2$, $q \ge 1$): $G(A) = q(3q-1)-1 = 3q^2 - q - 1$. With $m = 3q-2$: $(3q-3) + \lceil (9q^2-12q+4)/3 \rceil = (3q-3) + (3q^2 - 4q + 2) = 3q^2 - q - 1$.

**Assessment of completeness (what is proven vs. assumed):**
- The **lower bound** $g(3,n) \ge A047838(n-2)$ ($n \ge 4$) and $g(4,n) \ge A183859(n-4)$ ($n \ge 5$) is **completely proven** above from the explicit extremal sets.
- For **$k=3$**, the matching upper bound $G(A) \le \lfloor (n-2)^2/2 \rfloor - 1$ for all $A$ with $|A| \ge 3$ and $\max(A) \le n$ was proved unconditionally by M. Lewin (1972, *J. London Math. Soc.*), so $g(3,n) = A047838(n-2)$ for all $n \ge 4$ is completely proven via Lewin (1972) as well as Dixmier (1990).
- For **$k=4$** (and $k=3$), the upper bound relies on Dixmier's (1990) exact determination of $g(k,n)$ when $k-1 \mid n, n-1, n-2$ (Theorems 3–5 of [Di90]). As a strict referee note: we did not directly read the paywalled PDF of Dixmier (1990) (*J. Number Theory* 34, 198–209) to verify whether every step in Theorems 3–5 holds unconditionally without a small-$n$ threshold, though [erdosproblems.com/433](https://www.erdosproblems.com/433) explicitly states it holds for all $2 \le k < n$; furthermore, our exhaustive search verifies $5 \le n \le 40$, and Hamidoune (1998) independently classified the maximizers for $n \ge k(k-1)+2$ (i.e. $n \ge 14$ for $k=4$).

---

### (c) OEIS Search for $k=5..8$ & Triangle, and Literature Findings

**OEIS Search (`oeis_search.py`, `oeis_and_ep433.py`, `oeis_check2.py`):**
- **$k=2$ column** (`1, 5, 11, 19, 29, 41, 55, 71`): matches shifted [A028387](https://oeis.org/A028387) ($n + (n+1)^2$) and [A165900](https://oeis.org/A165900) ($n^2 - n - 1$).
- **$k=3$ and $k=4$:** match [A047838](https://oeis.org/A047838) and [A183859](https://oeis.org/A183859); neither OEIS entry currently mentions Frobenius numbers or Erdős #433.
- **$k=5$** (`1,3,5,7,11,13,19,23,29,32,41,47,55,59,71` and later segments `11,13,19,...` / `41,47,55,...` / `341,359,379,...`): **0 results** in OEIS.
- **$k=6$** (`1,3,5,7,9,13,17,19,25,29,35,38,41,53,59` and later segments): **0 results** in OEIS.
- **$k=7$** (`1,3,5,7,9,11,15,19,23,25,31,35,41,47,47` and later segments): **0 results** on full/mid/late 10–15 term queries (one 7-term overlap on `15,19,23,25,31,35,41` with unrelated palindromic-prime lengths [A052092](https://oeis.org/A052092)).
- **$k=8$** (`1,3,5,7,9,11,13,17,19,25,29,31,37,41,47` and later segments): **0 results** on full/mid/late 11–15 term queries (6/7-term coincidental overlaps with unrelated [A144573](https://oeis.org/A144573) and [A008792](https://oeis.org/A008792)).
- **Triangle read by rows** (tested ascending $k=2..n-1$, descending $k=n-1..2$, and starting at $k=3$): **0 results** in OEIS.
- **Conclusion:** None of $k=5,6,7,8$ or the triangle $g(k,n)$ is currently in the OEIS.

**Literature Findings:**
1. **P. Erdős & R. L. Graham (1972, 1980):** *On a linear Diophantine problem of Frobenius*, Acta Arith. 21 (1972), 399–408; *Old and New Problems and Results in Combinatorial Number Theory* (1980). Proved $\frac{n^2}{k-1} - 5n \le g(k,n) < \frac{2n^2}{k}$ and conjectured $g(k,n) \sim \frac{n^2}{k-1}$.
2. **M. Lewin (1972) & Y. Vitek (1976):** Lewin (*A bound for a solution of a linear Diophantine problem*, J. London Math. Soc. 1972) proved $G(A) \le \lfloor (n-2)^2/2 \rfloor - 1$ for $k \ge 3$ (sharp for $k=3$) and conjectured the general bound $\lfloor (n-2)(n-k+1)/(k-1) \rfloor$ (for conductor $G+1$, or large $n$). Vitek (*Bounds for a linear Diophantine problem of Frobenius, II*, 1976) gave small-$n$ counterexamples to Lewin's bound such as $\{2,4,5,6,7\}$ ($G=3$, conductor $4 > \lfloor 15/4 \rfloor$).
3. **J. Dixmier (1990):** *Proof of a conjecture by Erdős and Graham concerning the problem of Frobenius*, J. Number Theory 34(2) (1990), 198–209. Used Kneser's theorem to prove $g(k,n) \sim n^2/(k-1)$, established the general bounds $\lfloor \frac{n-2}{k-1} \rfloor (n-k+1) - 1 \le g(k,n) \le (\lceil \frac{n-1}{k-1} \rceil - 1)n - 1$ for $2 \le k < n$, and determined $g(k,n)$ exactly when $k-1$ divides $n$, $n-1$, or $n-2$.
4. **V. F. Lev (1996):** *Structure theorem for multiple addition and the Frobenius problem*, J. Number Theory 58(1) (1996), 79–88. Alternative proof of Dixmier's bounds via iterated sumset structure theorems.
5. **Y. O. Hamidoune (1998) & Hamidoune–Plagne (2005):** *On the Diophantine Frobenius problem*, Portugaliae Math. 55(4) (1998), 425–449. Using the isoperimetric method, classified the maximizing sets for $n \ge k(k-1)+2$.
6. **J. L. Ramírez Alfonsín (2005):** *The Diophantine Frobenius Problem* (Oxford Univ. Press, 2005) — standard monograph surveying Dixmier, Lewin, Vitek, and Roberts.
7. **L. Chen, T. Hu, Y. Mao, G. Zhang (2026):** [arXiv:2610.32219](https://arxiv.org/abs/2610.32219), *A Sharp Upper Bound for the Frobenius Number*, proving $G(a_1,\dots,a_k) \le a_{k-1}\lceil a_k/(k-1)\rceil - a_k - 1$.
8. **Erdős Problems Forum & Lean 4 Formalization (2025–2026):** In the [discussion thread for #433](https://www.erdosproblems.com/forum/thread/433), Stijn Cambie computed sporadic cases beyond $n \equiv 0,1,2 \pmod{k-1}$ (e.g. $k=8, n=18 \implies 25$; $k=8, n=25 \implies 59$; $k=8, n=32 \implies 103$, matching our computations for $n=18, 25$) and stated an asymptotic conjecture for $n > k^2(k-1)$ (referencing work with Kadi Siigur). Also, Dixmier's Theorems 1–2 and the Erdős–Graham asymptotic have been formalized unconditionally in Lean 4 at [Jayyhk/erdos-lean/problems/433](https://github.com/Jayyhk/erdos-lean/tree/main/problems/433).
9. **Published tables for $k \ge 5$:** No published literature tabulating $g(k,n)$ systematically for $k=5,6,7,8$ was found in our searches.
