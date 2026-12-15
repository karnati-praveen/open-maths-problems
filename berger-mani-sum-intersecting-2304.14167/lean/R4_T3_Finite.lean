import Mathlib
import R4_T3_Table
import R4_T3_Grid

namespace BergerManiT3

open Finset

def fastW2 (u v : ℕ) : ℤ :=
  match u, v with
  | 1, 3 => 95
  | 1, 4 => 103
  | 1, 5 => 271
  | 1, 6 => 93
  | 1, 8 => 102
  | 2, 3 => 62
  | 2, 5 => 147
  | 3, 4 => 192
  | 3, 5 => 295
  | 3, 7 => 178
  | 5, 6 => 11
  | 5, 7 => 67
  | 5, 8 => 111
  | 6, 7 => 234
  | _, _ => 164

lemma fastW2_eq_wPair_coprime (u v : ℕ) (hu : 0 < u) (huv : u < v) (hcop : u.Coprime v) :
    fastW2 u v = wPair u v := by
  by_cases hb : u ≤ 6 ∧ v ≤ 8
  · rcases hb with ⟨hu6, hv8⟩
    interval_cases u <;> interval_cases v <;>
      (first | omega | (exfalso; revert hcop; decide) | decide)
  · have hbig : 6 < u ∨ 8 < v := by omega
    have hf : fastW2 u v = 164 := by
      unfold fastW2
      split <;> first | rfl | omega
    have hw : wPair u v = 164 := by
      unfold wPair wFn
      have hne : u ≠ v := huv.ne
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
        exfalso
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
            | exact absurd hcard2 (by decide)
            | (simp only [Finset.mem_insert, Finset.mem_singleton] at hmemu hmemv
               rcases hmemu with rfl | rfl <;> rcases hmemv with rfl | rfl <;> omega))
    rw [hf, hw]

lemma fastW2_eq_wPair (a b : ℕ) (ha : 0 < a) (hab : a < b) :
    fastW2 (a / a.gcd b) (b / a.gcd b) = wPair a b := by
  let g := a.gcd b
  let u := a / g
  let v := b / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hu : 0 < u := Nat.div_pos (Nat.gcd_le_left b ha) hg
  have ha_eq : a = g * u := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)).symm
  have hb_eq : b = g * v := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)).symm
  have huv : u < v := by nlinarith
  have hcop : u.Coprime v := Nat.coprime_div_gcd_div_gcd hg
  calc fastW2 u v = wPair u v := fastW2_eq_wPair_coprime u v hu huv hcop
    _ = wPair (g * u) (g * v) := (wPair_mul_gcd g u v hg huv.ne hcop).symm
    _ = wPair a b := by rw [← ha_eq, ← hb_eq]

def fastPairNum (a b : ℕ) : ℤ :=
  let g := a.gcd b
  let u := a / g
  let v := b / g
  (900 + fastW2 u v) * ((u : ℤ) * v + 2 * chi3 u * chi3 v)

def fastPairDen (a b : ℕ) : ℕ :=
  let g := a.gcd b
  9 * (a / g) * (b / g)

lemma fastPairDen_pos (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : 0 < fastPairDen a b := by
  unfold fastPairDen
  have hg : 0 < a.gcd b := Nat.gcd_pos_of_pos_left b ha
  have hu : 0 < a / a.gcd b := Nat.div_pos (Nat.gcd_le_left b ha) hg
  have hv : 0 < b / a.gcd b := Nat.div_pos (Nat.gcd_le_right a hb) hg
  positivity

lemma pair_den_mul_term (a b L : ℕ) (ha : 0 < a) (hab : a < b) (hda : a ∣ L) (hdb : b ∣ L) (hL : 0 < L) :
    (fastPairDen a b : ℤ) * ((900 + wPair a b) *
      (∑ j ∈ range (3 * L), if arcPred a (3 * L) j ∧ arcPred b (3 * L) j then (1 : ℤ) else 0)) =
      (3 * L : ℤ) * fastPairNum a b := by
  have hb : 0 < b := lt_trans ha hab
  have hcnt := pair_count_on_D a b L ha hb hda hdb hL
  have hw := fastW2_eq_wPair a b ha hab
  dsimp only [fastPairDen, fastPairNum]
  rw [hw]
  have h1 : ((9 * (a / a.gcd b) * (b / a.gcd b) : ℕ) : ℤ) =
      9 * ((a / a.gcd b : ℕ) : ℤ) * ((b / a.gcd b : ℕ) : ℤ) := by
    simp only [Nat.cast_mul, Nat.cast_ofNat]
  have h2 : ((3 * L : ℕ) : ℤ) = 3 * (L : ℤ) := by simp only [Nat.cast_mul, Nat.cast_ofNat]
  rw [h1]
  calc
    (9 * ((a / a.gcd b : ℕ) : ℤ) * ((b / a.gcd b : ℕ) : ℤ)) * ((900 + wPair a b) *
        (∑ j ∈ range (3 * L), if arcPred a (3 * L) j ∧ arcPred b (3 * L) j then (1 : ℤ) else 0))
      = (900 + wPair a b) * ((9 * ((a / a.gcd b : ℕ) : ℤ) * ((b / a.gcd b : ℕ) : ℤ)) *
          (∑ j ∈ range (3 * L), if arcPred a (3 * L) j ∧ arcPred b (3 * L) j then (1 : ℤ) else 0)) := by ring
    _ = (900 + wPair a b) * ((3 * (L : ℤ)) * (((a / a.gcd b : ℕ) : ℤ) * ((b / a.gcd b : ℕ) : ℤ) +
          2 * chi3 (a / a.gcd b) * chi3 (b / a.gcd b))) := by rw [hcnt]
    _ = (3 * (L : ℤ)) * ((900 + wPair a b) * (((a / a.gcd b : ℕ) : ℤ) * ((b / a.gcd b : ℕ) : ℤ) +
          2 * chi3 (a / a.gcd b) * chi3 (b / a.gcd b))) := by ring

def finiteBatchAll : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  finiteBatch0 ++ finiteBatch1 ++ finiteBatch2 ++ finiteBatch3 ++
  finiteBatch4 ++ finiteBatch5 ++ finiteBatch6 ++ finiteBatch7 ++ finiteBatch8

def finiteBatchTriples : List (ℕ × ℕ × ℕ) :=
  finiteBatchAll.map (fun t => (t.1, t.2.1, t.2.2.1))

lemma finiteBatchAll_qHits_ok :
    finiteBatchAll.all (fun t => decide (t.2.2.2.2 ≤ qHitsTR t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.1 0)) = true := by
  simp only [finiteBatchAll, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨finiteBatch0_ok, finiteBatch1_ok⟩, finiteBatch2_ok⟩, finiteBatch3_ok⟩,
    finiteBatch4_ok⟩, finiteBatch5_ok⟩, finiteBatch6_ok⟩, finiteBatch7_ok⟩, finiteBatch8_ok⟩

def finiteTripleCheck (t : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let a := t.1; let b := t.2.1; let c := t.2.2.1
  let D₀ := t.2.2.2.1; let qm := t.2.2.2.2
  let d1 : ℤ := fastPairDen a b; let d2 : ℤ := fastPairDen a c; let d3 : ℤ := fastPairDen b c
  let n1 := fastPairNum a b; let n2 := fastPairNum a c; let n3 := fastPairNum b c
  decide (0 < a ∧ a < b ∧ b < c ∧ D₀ = 3 * a.lcm (b.lcm c) ∧
    (D₀ : ℤ) * (n1 * d2 * d3 + d1 * n2 * d3 + d1 * d2 * n3) ≤
      (400 * (D₀ : ℤ) + 998 * (qm : ℤ)) * (d1 * d2 * d3))

lemma finiteBatchAll_ineq_ok : finiteBatchAll.all finiteTripleCheck = true := by
  decide +kernel

lemma qHits_eq_arcPred (a b c D : ℕ) :
    (∑ j ∈ range D, if arcPred a D j ∧ arcPred b D j ∧ arcPred c D j then (1 : ℤ) else 0) =
      (qHits a b c D : ℤ) := by
  unfold qHits
  push_cast
  apply sum_congr rfl
  intro j _
  have e : (inArcBool a D j && inArcBool b D j && inArcBool c D j) = true ↔
      (arcPred a D j ∧ arcPred b D j ∧ arcPred c D j) := by
    simp [inArcBool, arcPred, Bool.and_eq_true, and_assoc]
  by_cases h : arcPred a D j ∧ arcPred b D j ∧ arcPred c D j
  · have ht := e.mpr h
    simp [h, ht]
  · have hf : (inArcBool a D j && inArcBool b D j && inArcBool c D j) = false :=
      Bool.eq_false_iff.mpr (fun ht => h (e.mp ht))
    simp [h, hf]

theorem mem_finiteBatchTriples_bound (a b c : ℕ) (hmem : (a, b, c) ∈ finiteBatchTriples) :
    let L := a.lcm (b.lcm c)
    (900 + wPair a b) * (∑ j ∈ range (3 * L), if arcPred a (3 * L) j ∧ arcPred b (3 * L) j then (1 : ℤ) else 0) +
    (900 + wPair a c) * (∑ j ∈ range (3 * L), if arcPred a (3 * L) j ∧ arcPred c (3 * L) j then (1 : ℤ) else 0) +
    (900 + wPair b c) * (∑ j ∈ range (3 * L), if arcPred b (3 * L) j ∧ arcPred c (3 * L) j then (1 : ℤ) else 0) -
    998 * (∑ j ∈ range (3 * L), if arcPred a (3 * L) j ∧ arcPred b (3 * L) j ∧ arcPred c (3 * L) j then (1 : ℤ) else 0) ≤
      400 * (3 * L : ℤ) := by
  intro L
  rw [finiteBatchTriples, List.mem_map] at hmem
  rcases hmem with ⟨t, ht_mem, ht_eq⟩
  rcases t with ⟨a', b', c', D₀, qm⟩
  simp only at ht_eq
  have ea : a' = a := congrArg Prod.fst ht_eq
  have eb : b' = b := congrArg (fun p => p.2.1) ht_eq
  have ec : c' = c := congrArg (fun p => p.2.2) ht_eq
  subst a'; subst b'; subst c'
  have hq_ok := List.all_eq_true.mp finiteBatchAll_qHits_ok (a, b, c, D₀, qm) ht_mem
  have hineq := List.all_eq_true.mp finiteBatchAll_ineq_ok (a, b, c, D₀, qm) ht_mem
  simp only at hq_ok hineq
  rw [decide_eq_true_eq] at hq_ok
  unfold finiteTripleCheck at hineq
  simp only [decide_eq_true_eq] at hineq
  rcases hineq with ⟨ha, hab, hbc, hD₀, hbound⟩
  have hb : 0 < b := lt_trans ha hab
  have hc : 0 < c := lt_trans hb hbc
  have hda : a ∣ L := Nat.dvd_lcm_left a _
  have hdb : b ∣ L := dvd_trans (Nat.dvd_lcm_left b c) (Nat.dvd_lcm_right a _)
  have hdc : c ∣ L := dvd_trans (Nat.dvd_lcm_right b c) (Nat.dvd_lcm_right a _)
  have hL : 0 < L := Nat.pos_of_ne_zero (by simp [L, Nat.lcm_eq_zero_iff, ha.ne', hb.ne', hc.ne'])
  have hq : (qm : ℤ) ≤ ∑ j ∈ range (3 * L), if arcPred a (3 * L) j ∧ arcPred b (3 * L) j ∧ arcPred c (3 * L) j then (1 : ℤ) else 0 := by
    rw [qHits_eq_arcPred, qHits_eq_TR, ← hD₀]
    exact_mod_cast hq_ok
  have hp1 := pair_den_mul_term a b L ha hab hda hdb hL
  have hp2 := pair_den_mul_term a c L ha (lt_trans hab hbc) hda hdc hL
  have hp3 := pair_den_mul_term b c L hb hbc hdb hdc hL
  let d1 : ℤ := fastPairDen a b
  let d2 : ℤ := fastPairDen a c
  let d3 : ℤ := fastPairDen b c
  have hd1 : 0 < d1 := by dsimp [d1]; exact_mod_cast fastPairDen_pos a b ha hb
  have hd2 : 0 < d2 := by dsimp [d2]; exact_mod_cast fastPairDen_pos a c ha hc
  have hd3 : 0 < d3 := by dsimp [d3]; exact_mod_cast fastPairDen_pos b c hb hc
  have hprod : 0 < d1 * d2 * d3 := by positivity
  rw [hD₀] at hbound
  let s1 := ∑ j ∈ range (3 * L), if arcPred a (3 * L) j ∧ arcPred b (3 * L) j then (1 : ℤ) else 0
  let s2 := ∑ j ∈ range (3 * L), if arcPred a (3 * L) j ∧ arcPred c (3 * L) j then (1 : ℤ) else 0
  let s3 := ∑ j ∈ range (3 * L), if arcPred b (3 * L) j ∧ arcPred c (3 * L) j then (1 : ℤ) else 0
  have hmul : d1 * d2 * d3 * (
      (900 + wPair a b) * s1 + (900 + wPair a c) * s2 + (900 + wPair b c) * s3 -
      998 * (∑ j ∈ range (3 * L), if arcPred a (3 * L) j ∧ arcPred b (3 * L) j ∧ arcPred c (3 * L) j then (1 : ℤ) else 0)) ≤
      d1 * d2 * d3 * (400 * (3 * L : ℤ)) := by
    have eqL :
        d1 * d2 * d3 * ((900 + wPair a b) * s1 + (900 + wPair a c) * s2 + (900 + wPair b c) * s3) =
        (3 * L : ℤ) * (fastPairNum a b * d2 * d3 + d1 * fastPairNum a c * d3 + d1 * d2 * fastPairNum b c) := by
      dsimp only [d1, d2, d3]
      calc _ = (fastPairDen a c : ℤ) * (fastPairDen b c : ℤ) * ((fastPairDen a b : ℤ) * ((900 + wPair a b) * s1)) +
               (fastPairDen a b : ℤ) * (fastPairDen b c : ℤ) * ((fastPairDen a c : ℤ) * ((900 + wPair a c) * s2)) +
               (fastPairDen a b : ℤ) * (fastPairDen a c : ℤ) * ((fastPairDen b c : ℤ) * ((900 + wPair b c) * s3)) := by ring
        _ = (fastPairDen a c : ℤ) * (fastPairDen b c : ℤ) * ((3 * L : ℤ) * fastPairNum a b) +
            (fastPairDen a b : ℤ) * (fastPairDen b c : ℤ) * ((3 * L : ℤ) * fastPairNum a c) +
            (fastPairDen a b : ℤ) * (fastPairDen a c : ℤ) * ((3 * L : ℤ) * fastPairNum b c) := by rw [hp1, hp2, hp3]
        _ = _ := by ring
    have hD₀' : ((3 * L : ℕ) : ℤ) = (3 * L : ℤ) := by simp only [Nat.cast_mul, Nat.cast_ofNat]
    rw [hD₀'] at hbound
    have hq_mul : 998 * (qm : ℤ) * (d1 * d2 * d3) ≤
        d1 * d2 * d3 * (998 * ∑ j ∈ range (3 * L), if arcPred a (3 * L) j ∧ arcPred b (3 * L) j ∧ arcPred c (3 * L) j then (1 : ℤ) else 0) := by
      nlinarith
    linarith
  exact le_of_mul_le_mul_left hmul hprod

def sort3 (x y z : ℕ) : ℕ × ℕ × ℕ :=
  if x ≤ y then
    if y ≤ z then (x, y, z)
    else if x ≤ z then (x, z, y)
    else (z, x, y)
  else
    if x ≤ z then (y, x, z)
    else if y ≤ z then (y, z, x)
    else (z, y, x)

def pairSumLE400Bool (a b c : ℕ) : Bool :=
  let d1 : ℤ := fastPairDen a b; let d2 : ℤ := fastPairDen a c; let d3 : ℤ := fastPairDen b c
  let n1 := fastPairNum a b; let n2 := fastPairNum a c; let n3 := fastPairNum b c
  decide (n1 * d2 * d3 + d1 * n2 * d3 + d1 * d2 * n3 ≤ 400 * (d1 * d2 * d3))

def bad5List : List (ℕ × ℕ) := [(1,4), (1,7), (1,10), (2,5), (1,13)]

def bad5SmallCheck : Bool :=
  bad5List.all fun (u, v) =>
    (List.range' 1 (16 * v)).all fun g =>
      (List.range ((16 * v) / g + 1)).all fun z =>
        if 0 < z ∧ g * z < 16 * v ∧ g.Coprime z ∧ z ≠ g * u ∧ z ≠ g * v then
          let t := sort3 (g * u) (g * v) z
          pairSumLE400Bool t.1 t.2.1 t.2.2 || finiteBatchTriples.contains t
        else true

lemma bad5SmallCheck_ok : bad5SmallCheck = true := by
  decide +kernel

def bad37TailCheck : Bool :=
  bad5List.all fun (u, v) =>
    (List.range' 1 8).all fun g =>
      (List.range 92).all fun z =>
        if 0 < z ∧ 16 * v ≤ g * z ∧ g.Coprime z ∧ z ≠ g * u ∧ z ≠ g * v then
          let d1 := (g * u).gcd z
          let d2 := (g * v).gcd z
          let p1 := (min (g * u) z / d1, max (g * u) z / d1)
          let p2 := (min (g * v) z / d2, max (g * v) z / d2)
          if p1 == (3, 7) || p1 == (6, 7) || p2 == (3, 7) || p2 == (6, 7) then
            let t := sort3 (g * u) (g * v) z
            pairSumLE400Bool t.1 t.2.1 t.2.2 || finiteBatchTriples.contains t
          else true
        else true

lemma bad37TailCheck_ok : bad37TailCheck = true := by
  decide +kernel

lemma pairSumLE400_implies_bound (a b c : ℕ) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hok : pairSumLE400Bool a b c = true) :
    let L := a.lcm (b.lcm c)
    (900 + wPair a b) * (∑ j ∈ range (3 * L), if arcPred a (3 * L) j ∧ arcPred b (3 * L) j then (1 : ℤ) else 0) +
    (900 + wPair a c) * (∑ j ∈ range (3 * L), if arcPred a (3 * L) j ∧ arcPred c (3 * L) j then (1 : ℤ) else 0) +
    (900 + wPair b c) * (∑ j ∈ range (3 * L), if arcPred b (3 * L) j ∧ arcPred c (3 * L) j then (1 : ℤ) else 0) ≤
      400 * (3 * L : ℤ) := by
  intro L
  unfold pairSumLE400Bool at hok
  rw [decide_eq_true_eq] at hok
  have hb : 0 < b := lt_trans ha hab
  have hc : 0 < c := lt_trans hb hbc
  have hda : a ∣ L := Nat.dvd_lcm_left a _
  have hdb : b ∣ L := dvd_trans (Nat.dvd_lcm_left b c) (Nat.dvd_lcm_right a _)
  have hdc : c ∣ L := dvd_trans (Nat.dvd_lcm_right b c) (Nat.dvd_lcm_right a _)
  have hL : 0 < L := Nat.pos_of_ne_zero (by simp [L, Nat.lcm_eq_zero_iff, ha.ne', hb.ne', hc.ne'])
  have hp1 := pair_den_mul_term a b L ha hab hda hdb hL
  have hp2 := pair_den_mul_term a c L ha (lt_trans hab hbc) hda hdc hL
  have hp3 := pair_den_mul_term b c L hb hbc hdb hdc hL
  let d1 : ℤ := fastPairDen a b
  let d2 : ℤ := fastPairDen a c
  let d3 : ℤ := fastPairDen b c
  have hd1 : 0 < d1 := by dsimp [d1]; exact_mod_cast fastPairDen_pos a b ha hb
  have hd2 : 0 < d2 := by dsimp [d2]; exact_mod_cast fastPairDen_pos a c ha hc
  have hd3 : 0 < d3 := by dsimp [d3]; exact_mod_cast fastPairDen_pos b c hb hc
  have hprod : 0 < d1 * d2 * d3 := by positivity
  have h3L : (0 : ℤ) ≤ 3 * L := by positivity
  let s1 := ∑ j ∈ range (3 * L), if arcPred a (3 * L) j ∧ arcPred b (3 * L) j then (1 : ℤ) else 0
  let s2 := ∑ j ∈ range (3 * L), if arcPred a (3 * L) j ∧ arcPred c (3 * L) j then (1 : ℤ) else 0
  let s3 := ∑ j ∈ range (3 * L), if arcPred b (3 * L) j ∧ arcPred c (3 * L) j then (1 : ℤ) else 0
  have hmul : d1 * d2 * d3 * (
      (900 + wPair a b) * s1 + (900 + wPair a c) * s2 + (900 + wPair b c) * s3) ≤
      d1 * d2 * d3 * (400 * (3 * L : ℤ)) := by
    have hLhs :
        d1 * d2 * d3 * ((900 + wPair a b) * s1 + (900 + wPair a c) * s2 + (900 + wPair b c) * s3) =
        (3 * L : ℤ) * (fastPairNum a b * d2 * d3 + d1 * fastPairNum a c * d3 + d1 * d2 * fastPairNum b c) := by
      dsimp only [d1, d2, d3]
      calc _ = (fastPairDen a c : ℤ) * (fastPairDen b c : ℤ) * ((fastPairDen a b : ℤ) * ((900 + wPair a b) * s1)) +
               (fastPairDen a b : ℤ) * (fastPairDen b c : ℤ) * ((fastPairDen a c : ℤ) * ((900 + wPair a c) * s2)) +
               (fastPairDen a b : ℤ) * (fastPairDen a c : ℤ) * ((fastPairDen b c : ℤ) * ((900 + wPair b c) * s3)) := by ring
        _ = (fastPairDen a c : ℤ) * (fastPairDen b c : ℤ) * ((3 * L : ℤ) * fastPairNum a b) +
            (fastPairDen a b : ℤ) * (fastPairDen b c : ℤ) * ((3 * L : ℤ) * fastPairNum a c) +
            (fastPairDen a b : ℤ) * (fastPairDen a c : ℤ) * ((3 * L : ℤ) * fastPairNum b c) := by rw [hp1, hp2, hp3]
        _ = _ := by ring
    rw [hLhs]
    calc _ ≤ (3 * L : ℤ) * (400 * (d1 * d2 * d3)) := mul_le_mul_of_nonneg_left hok h3L
      _ = d1 * d2 * d3 * (400 * (3 * L : ℤ)) := by ring
  exact le_of_mul_le_mul_left hmul hprod

end BergerManiT3
