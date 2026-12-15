import Mathlib

namespace BergerManiT3

def wList : List (Finset ℕ × ℤ) :=
  [({1,3},95), ({1,4},103), ({1,5},271), ({1,6},93), ({1,8},102),
   ({2,3},62), ({2,5},147), ({3,4},192), ({3,5},295), ({3,7},178),
   ({5,6},11), ({5,7},67), ({5,8},111), ({6,7},234),
   ({1,3,5},235), ({1,4,7},96), ({2,3,7},-125), ({2,3,8},178),
   ({3,4,5},-65), ({3,5,7},-226), ({4,5,6},174), ({5,6,8},-21)]

def wFn (H : Finset ℕ) : ℤ :=
  if H.card = 0 then 300
  else if H.card = 1 then -300
  else ((wList.find? fun p => p.1 == H.image fun x => x / H.gcd id).map Prod.snd).getD
    (if H.card = 2 then 164 else 0)

def wPair (a b : ℕ) : ℤ := wFn ({a, b} : Finset ℕ)
def wTriple (a b c : ℕ) : ℤ := wFn ({a, b, c} : Finset ℕ)

def chi3 (n : ℕ) : ℤ := if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

lemma chi3_bound (n : ℕ) : -1 ≤ chi3 n ∧ chi3 n ≤ 1 := by
  unfold chi3; split_ifs <;> omega

private lemma card_image_div_gcd (H : Finset ℕ) (k : ℕ) (hH : H.card = k) :
    (H.image fun x => x / H.gcd id).card = k := by
  apply (Finset.card_image_of_injOn _).trans hH
  intro x hx y hy hxy
  have hx' : H.gcd id ∣ x := Finset.gcd_dvd hx
  have hy' : H.gcd id ∣ y := Finset.gcd_dvd hy
  simpa only [Nat.div_mul_cancel hx', Nat.div_mul_cancel hy'] using
    congrArg (fun z => z * H.gcd id) hxy

lemma wFn_pair_bounds (H : Finset ℕ) (hH : H.card = 2) : 11 ≤ wFn H ∧ wFn H ≤ 295 := by
  unfold wFn
  simp only [hH, if_neg (by decide : (2 : ℕ) ≠ 0), if_neg (by decide : (2 : ℕ) ≠ 1), ite_true]
  cases h : wList.find? (fun p => p.1 == H.image fun x => x / H.gcd id) with
  | none => decide
  | some p =>
    have hp := List.mem_of_find?_eq_some h
    have hfind : (p.1 == H.image fun x => x / H.gcd id) = true :=
      List.find?_some (p := fun q : Finset ℕ × ℤ => q.1 == H.image fun x => x / H.gcd id) h
    have he : p.1 = H.image fun x => x / H.gcd id := beq_iff_eq.mp hfind
    have hc : p.1.card = 2 := he ▸ card_image_div_gcd H 2 hH
    simp only [wList, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1 <;>
      subst p <;> (try exact absurd hc (by decide)) <;> decide

lemma wFn_triple_le_235 (H : Finset ℕ) (hH : H.card = 3) : wFn H ≤ 235 := by
  unfold wFn
  simp only [hH, if_neg (by decide : (3 : ℕ) ≠ 0), if_neg (by decide : (3 : ℕ) ≠ 1),
    if_neg (by decide : (3 : ℕ) ≠ 2)]
  cases h : wList.find? (fun p => p.1 == H.image fun x => x / H.gcd id) with
  | none => decide
  | some p =>
    have hp := List.mem_of_find?_eq_some h
    have hfind : (p.1 == H.image fun x => x / H.gcd id) = true :=
      List.find?_some (p := fun q : Finset ℕ × ℤ => q.1 == H.image fun x => x / H.gcd id) h
    have he : p.1 = H.image fun x => x / H.gcd id := beq_iff_eq.mp hfind
    have hc : p.1.card = 3 := he ▸ card_image_div_gcd H 3 hH
    simp only [wList, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1 <;>
      subst p <;> (try exact absurd hc (by decide)) <;> decide

-- Pairwise integer bound: for ALL coprime 0 < u < v not in {(1,4),(1,7),(1,10),(2,5),(1,13)}:
-- (900 + wFn {u, v}) * ((u:ℤ)*v + 2 * chi3 u * chi3 v) ≤ 1197 * (u:ℤ) * v
lemma pair_le_1197 (u v : ℕ) (hu : 0 < u) (huv : u < v) (hcop : u.Coprime v)
    (hnot : (u, v) ∉ ({(1,4),(1,7),(1,10),(2,5),(1,13)} : Finset (ℕ × ℕ))) :
    (900 + wPair u v) * ((u : ℤ) * v + 2 * chi3 u * chi3 v) ≤ 1197 * (u : ℤ) * v := by
  have hne : u ≠ v := huv.ne
  by_cases h16 : u * v ≤ 15
  · have hu3 : u ≤ 3 := by nlinarith
    have hv15 : v ≤ 15 := by nlinarith
    interval_cases u <;> interval_cases v <;>
      (first | omega | (exfalso; revert hcop; decide) | (exfalso; apply hnot; decide) | decide)
  · replace h16 : 16 ≤ u * v := by omega
    by_cases h37 : (u, v) = (3, 7)
    · rcases h37 with ⟨rfl, rfl⟩
      decide
    · by_cases h67 : (u, v) = (6, 7)
      · rcases h67 with ⟨rfl, rfl⟩
        decide
      · have hw_le : wPair u v ≤ 164 := by
          unfold wPair wFn
          have hc : ({u, v} : Finset ℕ).card = 2 := Finset.card_pair hne
          simp only [hc, if_neg (by decide : (2 : ℕ) ≠ 0), if_neg (by decide : (2 : ℕ) ≠ 1), ite_true]
          have hgcd : ({u, v} : Finset ℕ).gcd id = 1 := by
            apply Nat.dvd_one.mp
            rw [← hcop.gcd_eq_one]
            exact Nat.dvd_gcd
              (Finset.gcd_dvd (Finset.mem_insert_self u {v}))
              (Finset.gcd_dvd (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)))
          have him : ({u, v} : Finset ℕ).image (fun x => x / ({u, v} : Finset ℕ).gcd id) = {u, v} := by
            rw [hgcd]; ext z; simp
          rw [him]
          cases h : wList.find? (fun p => p.1 == ({u, v} : Finset ℕ)) with
          | none => decide
          | some p =>
            have hp := List.mem_of_find?_eq_some h
            have hfind : (p.1 == ({u, v} : Finset ℕ)) = true :=
              List.find?_some (p := fun q : Finset ℕ × ℤ => q.1 == ({u, v} : Finset ℕ)) h
            have he : p.1 = ({u, v} : Finset ℕ) := beq_iff_eq.mp hfind
            have hmemu : u ∈ p.1 := he ▸ Finset.mem_insert_self u {v}
            have hmemv : v ∈ p.1 := he ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
            have hcard2 : p.1.card = 2 := by rw [he]; exact hc
            simp only [wList, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1 <;>
              subst p
            all_goals
              (first
                | decide
                | exact absurd hcard2 (by decide)
                | (simp only [Finset.mem_insert, Finset.mem_singleton] at hmemu hmemv
                   rcases hmemu with rfl | rfl <;> rcases hmemv with rfl | rfl <;>
                     first | omega | (exfalso; apply h37; rfl) | (exfalso; apply h67; rfl) | decide))
        have hw_nonneg : 0 ≤ 900 + wPair u v := by
          have := (wFn_pair_bounds {u, v} (Finset.card_pair hne)).1
          change 11 ≤ wPair u v at this; omega
        have hchi : chi3 u * chi3 v ≤ 1 := by
          have cu := chi3_bound u; have cv := chi3_bound v; nlinarith
        have huvZ : (16 : ℤ) ≤ (u : ℤ) * v := by exact_mod_cast h16
        nlinarith

end BergerManiT3
