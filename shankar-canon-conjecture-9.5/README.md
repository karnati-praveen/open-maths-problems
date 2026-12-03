# Shankar's Conjecture 9.5: B is a Stieltjes moment sequence and Q is not

**Status: the conjecture splits.**

- **B half: proved here.** A short proof is given below. Its measure-theoretic part is machine-checked in Lean 4 with Mathlib, taking the cited Młotkowski–Penson measures as explicit hypotheses.
- **Q half: false.** It was first refuted in [trureturing PR #6010](https://github.com/the-omega-institute/trureturing/pull/6010). It is confirmed independently here by an exact negative Hankel determinant.

No earlier public proof for B was found (searched 2026-12-03, see [`prior_art.md`](prior_art.md)).

## The conjecture

U. Shankar, *Avoiding patterns with three distinct letters in Canon permutations*,
[arXiv:2608.30002v2](https://arxiv.org/abs/2608.30002v2) (1 Sep 2026), §9.3:

> **Conjecture 9.5.** Both (B_k)_{k≥0} and (Q_k)_{k≥0} are Stieltjes moment sequences; equivalently, their infinite Hankel matrices are totally nonnegative.

The definitions (§2.7) use **Lat₃ᵏ**, the lattice words with k copies each of 1, 2 and 3 in which every prefix has #1 ≥ #2 ≥ #3:

- **B_k** is the number of w ∈ Lat₃ᵏ in which the last 1 comes before the first 3.
- **Q_k** is the number of w ∈ Lat₃ᵏ that avoid the pattern 321.
- B₀ = Q₀ = 1.

The sequences begin:
- B: 1, 1, 4, 21, 121, 728, 4488, … This is [OEIS A274969](https://oeis.org/A274969), the 2-stack pushall sortable permutations.
- Q: 1, 1, 5, 33, 234, 1706, 12618, …

A sequence (a_k) is a *Stieltjes moment sequence* if a_k = ∫ x^k dμ(x) for some positive Borel measure μ on [0, ∞).

## Theorem (B half)

**(B_k)_{k≥0} is a Stieltjes moment sequence.** Explicitly, for every k ≥ 0,

    B_k = (1/9)·C(3k+2, k) + (8/9)·C(3k, k) / ((k+1)(2k+1)),

and B_k = ∫ x^k dν_B(x), where

    ν_B = (1/9)·ν(3,2) + (8/9)·Law(U·S²·Y).

Here:
- ν(3,r) is the Młotkowski–Penson probability measure with moments C(3k+r, k).
- Y ~ ν(3,0).
- U and S are uniform on [0,1].
- U, S and Y are independent.

ν_B is a probability measure supported in [0, 27/4]. In particular the Hankel matrices (B_{i+j}) and (B_{i+j+1}) are positive semidefinite.

### Proof

**Step 1 (an identity).** Shankar's Theorem 6.2 gives B_k = (k²+k+2)/(2(k+1)(2k+1)) · C(3k,k). Since

    C(3k+2,k) = C(3k,k)·(3k+1)(3k+2) / ((2k+1)(2k+2)),

we get

    (1/9)C(3k+2,k) + (8/9)C(3k,k)/((k+1)(2k+1))
      = C(3k,k)/((k+1)(2k+1)) · [(3k+1)(3k+2)/18 + 8/9]
      = C(3k,k)/((k+1)(2k+1)) · (k²+k+2)/2  =  B_k.

The same identity in generating functions uses T = 1 + zT³, the ternary-tree series:

    Σ B_k z^k = T(T−2)²/(3−2T),
    Σ C(3k+2,k) z^k = T³/(3−2T),
    Σ C(3k,k) z^k/((k+1)(2k+1)) = T(3−T)/2.

These combine because T³ + 4T(3−T)(3−2T) = 9T(T−2)².

**Step 2 (the pieces are moment sequences).**
- (a) Młotkowski and Penson ([arXiv:1309.0595](https://arxiv.org/abs/1309.0595), IDAQP 17 (2014)) prove the following. For p ≥ 1 and −1 ≤ r ≤ p−1, C(np+r, n) is the moment sequence of a probability measure ν(p,r) supported in [0, p^p(p−1)^{1−p}]. For p = 3, both r = 0 and r = 2 qualify, and the support lies in [0, 27/4].
- (b) 1/(k+1) = E[U^k] and 1/(2k+1) = E[(S²)^k], for U and S uniform on [0,1].
- (c) If X, Y ≥ 0 are independent, then E[(XY)^k] = E[X^k]·E[Y^k].

**Step 3.** By Step 2, E[(U S² Y)^k] = C(3k,k)/((k+1)(2k+1)) and ∫x^k dν(3,2) = C(3k+2,k). Step 1 then gives ∫ x^k dν_B = B_k. Both components live on [0, 27/4], and the weights 1/9 and 8/9 sum to 1. ∎

So the B half of Conjecture 9.5 holds. Its density is also explicit. With x = sin³3φ / (sin φ · sin²2φ) and T = (sin 3φ / sin 2φ)·e^{iφ}, for φ ∈ (0, π/3), ν_B has density Im B(T) / (π x). This was checked numerically in [`code/density_B.py`](code/density_B.py).

## The Q half is false

Q_k was computed two ways, which agree for all k < 30:
- by Shankar's multisum (Theorem 7.1);
- independently, by a dynamic program straight from the definition.

The shifted Hankel determinant

    det( Q_{i+j+1} )_{0 ≤ i,j ≤ 11} = −16871599970737005465806167716982557747256 < 0.

A Stieltjes moment sequence must have every shifted Hankel determinant ≥ 0, so Q is not one. This agrees with trureturing PR #6010, which refuted Q first.

So **Conjecture 9.5 as stated is false, but its B half is true.**

## Files

- [`lean/BStieltjes.lean`](lean/BStieltjes.lean) is the Lean 4 + Mathlib proof (see [`lean/README.md`](lean/README.md)). It contains two theorems:
  - `B_decomposition` proves the Step 1 identity for every k, using Shankar's three-binomial closed form.
  - `B_stieltjes_moment` assumes probability measures ν₀ and ν₂ on [0, 27/4] with moments C(3k,k) and C(3k+2,k), which is exactly the cited theorem, and taken as hypotheses rather than axioms. From these it constructs ν_B and proves three things: it is a probability measure, it gives no mass to (−∞, 0), and its k-th moment equals B_k for all k.
  - Axioms used: `propext`, `Classical.choice`, `Quot.sound`. No `sorry`.
- [`code/identity_B.py`](code/identity_B.py) checks:
  - the identity exactly for k < 500;
  - B_k by brute-force enumeration of lattice words for k < 8;
  - the generating-function identity, symbolically.
- [`code/hankel_B.py`](code/hankel_B.py) computes the exact Hankel determinants of B. All det(B_{i+j+s}) are positive for n ≤ 60 and s ∈ {0, 1}.
- [`code/hankel_Q.py`](code/hankel_Q.py) computes Q by the multisum and by DP, and finds the negative determinant.
- [`code/density_B.py`](code/density_B.py) checks the explicit density numerically.
- [`referee_report.md`](referee_report.md) is an independent referee report and how each point was resolved.
- [`prior_art.md`](prior_art.md) records the search for earlier work.

## How this was produced

Claude (Anthropic) found and wrote the proof and the Lean formalisation. An independent referee pass ran on Gemini. Checks:
1. Lean kernel check plus an axiom audit.
2. The independent referee, which included a faithfulness check against the paper source.
3. A line-by-line review plus a prior-art search.
