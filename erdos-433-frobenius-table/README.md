# Values of g(k,n) for Erdős problem #433 (maximal Frobenius number)

**Status:** exact values of g(k,n) for 3 ≤ k ≤ 8 are given below, in the ranges listed. Rows k = 3 and k = 4 are OEIS [A047838](https://oeis.org/A047838)(n−2) and [A183859](https://oeis.org/A183859)(n−4); this follows for all n from Dixmier's theorem. Rows k = 5, 6, 7, 8 and the triangle read by rows are not in the OEIS (searched 2026-12-10). Four programs agree on every value: three by Claude using different algorithms, and one written blind by a separate referee agent.

These are computations only, not a new theorem. Problem #433 itself (g(k,n) ~ n²/(k−1)) was proved by Dixmier in 1990.

## The problem

[Erdős problem #433](https://www.erdosproblems.com/433): for a finite set A of positive integers with gcd(A) = 1, let G(A) be the largest integer that is not a sum of elements of A (repetitions allowed). Let

  g(k,n) = max G(A) over all A ⊆ {1,…,n} with |A| = k and gcd(A) = 1.

Erdős and Graham asked whether g(k,n) ~ n²/(k−1). Dixmier (1990) proved this, with the bounds

  ⌊(n−2)/(k−1)⌋ (n−k+1) − 1 ≤ g(k,n) ≤ (⌈(n−1)/(k−1)⌉ − 1) n − 1.

He also found g(k,n) exactly when k−1 divides n, n−1 or n−2. In the database of [teorth/erdosproblems](https://github.com/teorth/erdosproblems), the OEIS field of #433 is "possible".

## Values

| k | n range | g(k,n), from n = k+1 | OEIS |
|---|---|---|---|
| 3 | 4–70 | 1, 3, 7, 11, 17, 23, 31, 39, 49, 59, 71, 83, 97, 111, … | A047838(n−2) = ⌊(n−2)²/2⌋ − 1 |
| 4 | 5–70 | 1, 3, 5, 9, 13, 17, 23, 29, 35, 43, 51, 59, 69, 79, … | A183859(n−4) = (n−5) + ⌈(n−4)²/3⌉ |
| 5 | 6–128 | 1, 3, 5, 7, 11, 13, 19, 23, 29, 32, 41, 47, 55, 59, 71, 79, 89, 94, 109, 119, … | not in OEIS |
| 6 | 7–90 | 1, 3, 5, 7, 9, 13, 17, 19, 25, 29, 35, 38, 41, 53, 59, 67, 71, 79, 91, 99, … | not in OEIS |
| 7 | 8–36 | 1, 3, 5, 7, 9, 11, 15, 19, 23, 25, 31, 35, 41, 47, 47, 53, 65, 71, 79, 83, … | not in OEIS |
| 8 | 9–30 | 1, 3, 5, 7, 9, 11, 13, 17, 19, 25, 29, 31, 37, 41, 47, 53, 59, 59, 65, 77, … | not in OEIS |

Full tables are in [`data/`](data/), one file per k. Each line gives:
- k, n, g(k,n);
- the number of maximising sets;
- G of the consecutive set {n−k+1,…,n};
- the lexicographically first maximising set.

**The OEIS rows k = 3 and k = 4.** For k = 3 and k = 4, k−1 always divides one of n, n−1, n−2, so Dixmier's theorem gives g(k,n) exactly. It also gives the extremal sets:
- if k−1 | n: {q, 2q, …, (k−2)q, n−1, n} with q = n/(k−1);
- if k−1 | n−1: {q, 2q, …, (k−1)q, n} with q = (n−1)/(k−1);
- if k−1 | n−2: {n−k+1, …, n}.

Their Frobenius numbers have closed forms (Sylvester's formula for the first two, Roberts' formula for the third). These equal ⌊(n−2)²/2⌋ − 1 for k = 3 and (n−5) + ⌈(n−4)²/3⌉ for k = 4; the referee report has the algebra. [`code/dixmier_closed_forms.py`](code/dixmier_closed_forms.py) checks the identities numerically for n ≤ 3000. Independently, the exhaustive search confirms them for n ≤ 70. The OEIS offsets were checked on oeis.org: A047838 starts at a(2) = 1 and A183859 at a(1) = 1. Neither entry currently mentions Frobenius numbers.

**Data observations** (stated only as observations about the computed range):
- **Small exceptions only.** Consider the cases Dixmier's theorem leaves open (n ≢ 0, 1, 2 mod k−1). There, g(k,n) equals Dixmier's lower bound ⌊(n−2)/(k−1)⌋(n−k+1) − 1 = G({n−k+1,…,n}) for every computed n except:
  - k = 5: n = 7;
  - k = 6: n = 8, 9, 13, 14, 24, 29;
  - k = 7: n = 9, 10, 11, 15, 16, 17, 21, 23, 35;
  - k = 8: n = 10, 11, 12, 13, 18, 19, 20, 24, 25, 26, 27.
- **Consistent with known results.** Every exception has n < k(k−1)+2. This fits the classification of maximising sets for n ≥ k(k−1)+2 attributed to Hamidoune (1998), which we have not checked against the original paper. It also fits the conjecture StijnC posted in the [problem's forum thread](https://www.erdosproblems.com/forum/thread/433), whose stated threshold n > k²(k−1) is larger.
- **Not strictly increasing.** g(k,n) is not always strictly increasing in n: g(7,21) = g(7,22) = 47 and g(8,25) = g(8,26) = 59.
- **Agreement with the forum.** The values also match the cases StijnC computed in that thread: g(8,18) = 25 and g(8,25) = 59, with the same extremal sets.

## Verification

1. **Claude, exhaustive search.** [`code/g433.c`](code/g433.c) enumerates every k-subset and computes Frobenius numbers by shortest paths on residues modulo min(A) (the round-robin method).
2. **Claude, pruned search.** [`code/g433_fast.c`](code/g433_fast.c) uses the same Frobenius routine, pruned by Schur's bound G(A) ≤ (a₁−1)(a_k−1) − 1. It equals program 1 on every value in program 1's range.
3. **Claude, different algorithm.**
   - [`code/g433_sieve.c`](code/g433_sieve.c) uses a sieve of representable integers instead of shortest paths, for all rows up to the ranges of program 1.
   - [`code/g433_check.py`](code/g433_check.py) does plain brute force for k ≤ 6, n ≤ 16.
4. **Referee, blind.** A separate agent instance wrote [`code/referee_solve_blind.cpp`](code/referee_solve_blind.cpp) before seeing any values. It uses its own residue-table routine and a Brauer-type pruning bound. See [`referee_report.md`](referee_report.md).
   - Its own run (k ≤ 8 with n ≤ 40, 60, 44, 36, 30) matched all 217 values. It also recomputed G for all 277 claimed maximising sets.
   - Its program, run over the full published ranges, matches all 391 values here.

To reproduce:
```
gcc -O2 -o g433_fast code/g433_fast.c && ./g433_fast 5 6 60      # k n_min n_max
g++ -O3 -std=c++17 -o ref code/referee_solve_blind.cpp && ./ref     # writes ref_values.txt
python code/dixmier_closed_forms.py 3000
```

## Prior work

The checks on 2026-12-10 found:
- No table of g(k,n) for k ≥ 5 in the OEIS or in the literature the referee searched: Erdős–Graham 1972, Lewin 1972, Vitek 1976, Dixmier 1990, Lev 1996, Hamidoune 1998 and Ramírez Alfonsín's monograph.
- In [teorth/erdosproblems](https://github.com/teorth/erdosproblems), no issue or pull request about #433's sequence.
- In the problem's forum thread, a few sporadic values (above), all matched here.

## How this was produced

Claude (Anthropic) wrote programs 1–3, and a Gemini agent on a separate instance acted as the blind referee. The checks were:
1. agreement of independent programs;
2. the blind referee;
3. a line-by-line review, OEIS offset checks and a prior-art search.

No value here was generated by a language model directly; all come from the programs.
