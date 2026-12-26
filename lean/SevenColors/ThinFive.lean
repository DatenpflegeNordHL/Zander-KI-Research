/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Joined

/-! At most 1150 thin five-sets.  A thin set with k ≥ 1
s-edges is charged to them with weight 12, 6, 4, 3 (for k = 1, 2, 3, ≥ 4) each.
Every s-edge receives at most 2544 = 12 · 212, whatever the other four s-edges
are. -/

open Finset
namespace Common
open scoped Classical
namespace World
variable (W : World)

def om (k : ℕ) : ℕ := if k ≤ 1 then 12 else if k = 2 then 6 else if k = 3 then 4 else 3

theorem om_one {k : ℕ} (h : 1 ≤ k) : 12 ≤ k * om k := by
  unfold om; split
  · omega
  split
  · omega
  split <;> omega

theorem om_anti {k l : ℕ} (h : k ≤ l) : om l ≤ om k := by
  unfold om; repeat' split
  all_goals omega

/-- Final arithmetic for one s-edge: j neighbours, r further s-edges. -/
theorem ledgerEdge {j r t : ℕ} (hj : j + r ≤ 4)
    (h : t * 2 ≤ (16 - j).choose 2 ∨ ∃ d, d ≤ r ∧
      (t ≤ (16 - j - 1).choose 2 + d.choose 2 * (16 - j - 3) ∨
       ∃ e m, 1 ≤ d ∧ d + e ≤ r ∧ m ≤ 2 * (r - d) ∧
        t ≤ (e + 1) * (16 - j - 2) + d.choose 2 * (16 - j - 3) + d * m * (16 - j - 3))) :
    6 * (j * (16 - j).choose 2) + 4 * (j.choose 2 * (16 - j)) + 3 * j.choose 3 +
      6 * (r * (16 - j - 2)) + 12 * t ≤ 2544 := by
  have c16 : Nat.choose 16 2 = 120 := by decide
  have c15 : Nat.choose 15 2 = 105 := by decide
  have c14 : Nat.choose 14 2 = 91 := by decide
  have c13 : Nat.choose 13 2 = 78 := by decide
  have c12 : Nat.choose 12 2 = 66 := by decide
  have c11 : Nat.choose 11 2 = 55 := by decide
  have d0 : Nat.choose 0 2 = 0 := by decide
  have d1 : Nat.choose 1 2 = 0 := by decide
  have d2 : Nat.choose 2 2 = 1 := by decide
  have d3 : Nat.choose 3 2 = 3 := by decide
  have d4 : Nat.choose 4 2 = 6 := by decide
  have e0 : Nat.choose 0 3 = 0 := by decide
  have e1 : Nat.choose 1 3 = 0 := by decide
  have e2 : Nat.choose 2 3 = 0 := by decide
  have e3 : Nat.choose 3 3 = 1 := by decide
  have e4 : Nat.choose 4 3 = 4 := by decide
  have hj4 : j ≤ 4 := by omega
  have hr4 : r ≤ 4 := by omega
  rcases h with h | ⟨d, dr, h | ⟨e, m, h1, h2, h3, h⟩⟩
  · interval_cases j <;>
    simp only [Nat.reduceSub, c16, c15, c14, c13, c12, d0, d1, d2, d3, d4, e0, e1, e2, e3, e4] at h ⊢ <;>
    omega
  · have hd4 : d ≤ 4 := by omega
    interval_cases j <;> interval_cases d <;>
    simp only [Nat.reduceSub, c16, c15, c14, c13, c12, c11, d0, d1, d2, d3, d4, e0, e1, e2, e3, e4] at h ⊢ <;>
    omega
  · have hd4 : d ≤ 4 := by omega
    interval_cases j <;> interval_cases d <;>
    simp only [Nat.reduceSub, c16, c15, c14, c13, c12, d0, d1, d2, d3, d4, e0, e1, e2, e3, e4] at h ⊢ <;>
    omega

/-- Triples in N ∪ F with i points in N. -/
theorem count_mix (N F : S) (i : ℕ) (hi : i ≤ 3) :
    ((powersetCard 3 (N ∪ F)).filter (fun Z => (Z ∩ N).card = i)).card ≤
      N.card.choose i * F.card.choose (3 - i) := by
  rw [← card_powersetCard, ← card_powersetCard (3 - i), ← card_product]
  refine card_le_card_of_injOn (fun Z => (Z ∩ N, Z \ N)) ?_ ?_
  · intro Z hZ
    obtain ⟨h, c⟩ := mem_filter.mp hZ
    obtain ⟨sub, c3⟩ := mem_powersetCard.mp h
    refine mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right, c⟩,
      mem_powersetCard.mpr ⟨fun z hz => ?_, ?_⟩⟩
    · obtain ⟨h1, h2⟩ := mem_sdiff.mp hz
      exact (mem_union.mp (sub h1)).resolve_left h2
    · have := card_sdiff_add_card_inter Z N
      change (Z \ N).card = _
      omega
  · intro Z _ R _ e
    obtain ⟨h1, h2⟩ := Prod.mk.inj e
    rw [← sdiff_union_inter Z N, ← sdiff_union_inter R N, h1, h2]

/-- Triples in F containing an s-edge. -/
theorem count_edge (F : S) :
    ((powersetCard 3 F).filter (fun Z => nE W.s Z ≠ 0)).card ≤ nE W.s F * (F.card - 2) := by
  let E := (powersetCard 2 F).filter (fun p => W.s p ≠ 0)
  have cE : E.card ≤ nE W.s F := by
    rw [card_eq_sum_ones, nE_def]
    calc _ ≤ ∑ p ∈ E, W.s p :=
          sum_le_sum fun p hp => Nat.one_le_iff_ne_zero.mpr (mem_filter.mp hp).2
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  have sub : (powersetCard 3 F).filter (fun Z => nE W.s Z ≠ 0) ⊆
      E.biUnion (fun p => (powersetCard 3 F).filter (fun Z => p ⊆ Z ∧ Disjoint Z ∅)) := by
    intro Z hZ
    obtain ⟨h, ne⟩ := mem_filter.mp hZ
    obtain ⟨p, hp, sp⟩ : ∃ p ∈ powersetCard 2 Z, W.s p ≠ 0 := by
      by_contra! no
      exact ne ((nE_def _ _).trans (sum_eq_zero no))
    obtain ⟨pZ, cp⟩ := mem_powersetCard.mp hp
    exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨pZ.trans (mem_powersetCard.mp h).1, cp⟩, sp⟩, mem_filter.mpr ⟨h, pZ, disjoint_empty_right _⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  refine (sum_le_card_nsmul _ _ (F.card - 2) fun p hp => ?_).trans (Nat.mul_le_mul_right _ cE)
  obtain ⟨pF, cp⟩ := mem_powersetCard.mp (mem_filter.mp hp).1
  obtain ⟨a, b, ab, rfl⟩ := card_eq_two.mp cp
  have := count_pair (A := F) (B := ∅) ab (by simpa using pF (by simp : a ∈ _))
    (by simpa using pF (by simp : b ∈ _))
  rw [sdiff_empty] at this
  refine le_trans (card_le_card fun Z hZ => ?_) this
  obtain ⟨h1, h2, h3⟩ := mem_filter.mp hZ
  exact mem_filter.mpr ⟨h1, h2 (by simp), h2 (by simp), h3⟩

/-- Thin and not inside an exceptional six-set. -/
def Rare (T : S) : Prop := nE W.a T ≤ 5 ∧ W.Free T

section
variable {W} {u v : V} (uv : u ≠ v) (suv : W.s {u, v} = 1)
include uv

theorem parts : Disjoint (W.nbr u v) (W.far u v) ∧ univ \ {u, v} = W.nbr u v ∪ W.far u v ∧
    (W.nbr u v).card + (W.far u v).card = 16 := by
  have d : Disjoint (W.nbr u v) (W.far u v) := by
    unfold nbr far
    rw [disjoint_left]
    intro w h1 h2
    exact (mem_filter.mp h1).2 (mem_filter.mp h2).2
  have e : univ \ {u, v} = W.nbr u v ∪ W.far u v := by
    unfold nbr far
    ext w
    rw [mem_union, mem_filter, mem_filter]
    tauto
  refine ⟨d, e, ?_⟩
  rw [← card_union_of_disjoint d, ← e, card_sdiff_of_subset (subset_univ _), card_pair uv,
    card_univ, Fintype.card_fin]

include suv

theorem budget4 : (W.nbr u v).card + nE W.s (W.far u v) ≤ 4 := by
  obtain ⟨-, e, -⟩ := parts (W := W) uv
  have vR : v ∉ univ \ {u, v} := by simp
  have uR : u ∉ insert v (univ \ {u, v}) := by simp [uv]
  have all : insert u (insert v (univ \ {u, v})) = (univ : S) := by
    ext w; simp only [mem_insert, mem_sdiff, mem_univ, mem_singleton, true_and, iff_true]; tauto
  have few := W.few
  rw [← all, nE_insert _ uR, nE_insert _ vR, dg_insert _ _ vR, suv] at few
  have h1 : nE W.s (W.far u v) ≤ nE W.s (univ \ {u, v}) := nE_mono _ (e ▸ subset_union_right)
  have h2 : (W.nbr u v).card ≤ dg W.s v (univ \ {u, v}) + dg W.s u (univ \ {u, v}) := by
    rw [dg_def, dg_def, ← sum_add_distrib, card_eq_sum_ones]
    refine le_trans (sum_le_sum fun w hw => ?_) (sum_le_sum_of_subset (e ▸ subset_union_left))
    have := (mem_filter.mp hw).2
    rw [pair_comm v, pair_comm u]; omega
  omega

theorem s_low {Z : S} (hZ : Z ⊆ univ \ {u, v}) :
    1 + (Z ∩ W.nbr u v).card + nE W.s Z ≤ nE W.s (insert u (insert v Z)) := by
  have vZ : v ∉ Z := fun h => by simpa using hZ h
  have uZ : u ∉ insert v Z := by
    rw [mem_insert, not_or]; exact ⟨uv, fun h => by simpa using hZ h⟩
  rw [nE_insert _ uZ, nE_insert _ vZ, dg_insert _ _ vZ, suv]
  have : (Z ∩ W.nbr u v).card ≤ dg W.s v Z + dg W.s u Z := by
    rw [dg_def, dg_def, ← sum_add_distrib, card_eq_sum_ones]
    refine le_trans (sum_le_sum fun w hw => ?_) (sum_le_sum_of_subset inter_subset_left)
    have := (mem_filter.mp (mem_inter.mp hw).2).2
    rw [pair_comm v, pair_comm u]; omega
  omega

theorem triples_edge (M : W.Major) :
    ∑ Z ∈ powersetCard 3 (univ \ {u, v}),
      (if W.Rare (insert u (insert v Z)) then om (nE W.s (insert u (insert v Z))) else 0) ≤ 2544 := by
  obtain ⟨d, e, c16⟩ := parts (W := W) uv
  have b4 := budget4 uv suv
  set N := W.nbr u v with hN
  set F := W.far u v with hF
  have point : ∀ Z ∈ powersetCard 3 (univ \ {u, v}),
      (if W.Rare (insert u (insert v Z)) then om (nE W.s (insert u (insert v Z))) else 0) ≤
      6 * (if (Z ∩ N).card = 1 then 1 else 0) + 4 * (if (Z ∩ N).card = 2 then 1 else 0) +
      3 * (if (Z ∩ N).card = 3 then 1 else 0) +
      6 * (if Z ⊆ F ∧ nE W.s Z ≠ 0 then 1 else 0) + 12 * (if Z ∈ W.trip u v then 1 else 0) := by
    intro Z hZ
    obtain ⟨ZR, c3⟩ := mem_powersetCard.mp hZ
    split
    swap
    · exact Nat.zero_le _
    rename_i rare
    have low := s_low uv suv ZR
    rw [← hN] at low
    have i3 : (Z ∩ N).card ≤ 3 := c3 ▸ card_le_card inter_subset_left
    by_cases i0 : (Z ∩ N).card = 0
    · have ZF : Z ⊆ F := by
        intro z hz
        rcases mem_union.mp (e ▸ ZR hz) with h | h
        · have : z ∈ Z ∩ N := mem_inter.mpr ⟨hz, h⟩
          rw [card_eq_zero.mp i0] at this; simp at this
        · exact h
      by_cases s0 : nE W.s Z = 0
      · have : Z ∈ W.trip u v := W.mem_trip.mpr ⟨⟨ZF, c3⟩, s0, rare⟩
        rw [ite_eq_left this]
        have : om (nE W.s (insert u (insert v Z))) ≤ 12 := om_anti (Nat.zero_le _)
        omega
      · rw [ite_eq_left (⟨ZF, s0⟩ : Z ⊆ F ∧ nE W.s Z ≠ 0)]
        have : om (nE W.s (insert u (insert v Z))) ≤ om 2 := om_anti (by omega)
        rw [show om 2 = 6 by decide] at this
        omega
    · have a := om_anti (show 1 + (Z ∩ N).card ≤ nE W.s (insert u (insert v Z)) by omega)
      rcases (show (Z ∩ N).card = 1 ∨ (Z ∩ N).card = 2 ∨ (Z ∩ N).card = 3 by omega) with h | h | h
      · rw [h, show om (1 + 1) = 6 by decide] at a; rw [h]; simp only [↓reduceIte]; omega
      · rw [h, show om (1 + 2) = 4 by decide] at a; rw [h]; simp only [↓reduceIte]; omega
      · rw [h, show om (1 + 3) = 3 by decide] at a; rw [h]; simp only [↓reduceIte]; omega
  refine (sum_le_sum point).trans ?_
  simp only [sum_add_distrib, ← mul_sum, ← card_filter]
  have m1 := count_mix N F 1 (by decide)
  have m2 := count_mix N F 2 (by decide)
  have m3 := count_mix N F 3 (by decide)
  rw [← e] at m1 m2 m3
  have m4 : ((powersetCard 3 (univ \ {u, v})).filter (fun Z => Z ⊆ F ∧ nE W.s Z ≠ 0)).card ≤
      nE W.s F * (F.card - 2) := by
    refine le_trans (card_le_card fun Z hZ => ?_) (W.count_edge F)
    obtain ⟨h1, h2, h3⟩ := mem_filter.mp hZ
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨h2, (mem_powersetCard.mp h1).2⟩, h3⟩
  have m5 : ((powersetCard 3 (univ \ {u, v})).filter (fun Z => Z ∈ W.trip u v)).card ≤
      (W.trip u v).card := card_le_card fun Z hZ => (mem_filter.mp hZ).2
  have fc : F.card = 16 - N.card := by omega
  have main := ledgerEdge (j := N.card) (r := nE W.s F) (t := (W.trip u v).card) b4 (by
    rw [← fc]
    by_cases none : ∀ w ∈ F, W.del u v w ≠ 2
    · exact Or.inl (trip_none uv suv M none)
    · push Not at none
      obtain ⟨p, hp, dp⟩ := none
      obtain ⟨d, r, n, hn, hr, dr, h⟩ := trip_some uv suv M hp dp
      rw [← hF] at hn hr
      subst hn hr
      exact Or.inr ⟨d, dr, h⟩)
  rw [← fc] at main
  simp only [Nat.choose_one_right, Nat.reduceSub, Nat.choose_zero_right, mul_one] at m1 m2 m3
  refine le_trans ?_ main
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left _ ?_) (Nat.mul_le_mul_left _ ?_)) (Nat.mul_le_mul_left _ ?_))
    (Nat.mul_le_mul_left _ ?_)) (Nat.mul_le_mul_left _ ?_)
  · convert m1
  · convert m2
  · convert m3
  · convert m4
  · convert m5

end

/-- Thin five-sets outside the exceptional ones that contain an s-edge. -/
theorem thin_edges (M : W.Major) :
    (five (fun T => W.Rare T ∧ nE W.s T ≠ 0)).card ≤ 1060 := by
  set A := five (fun T => W.Rare T ∧ nE W.s T ≠ 0) with hA
  have mA : ∀ {T}, T ∈ A → T.card = 5 ∧ W.Rare T ∧ nE W.s T ≠ 0 := fun h => mem_five.mp h
  have one : ∀ p ∈ powersetCard 2 (univ : S),
      W.s p * ∑ T ∈ A.filter (fun T => p ⊆ T), om (nE W.s T) ≤ W.s p * 2544 := by
    intro p hp
    obtain ⟨u, v, uv, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hp).2
    rcases (show W.s {u, v} = 0 ∨ W.s {u, v} = 1 by have := W.tot u v uv; omega) with h | h
    · rw [h, zero_mul, zero_mul]
    refine Nat.mul_le_mul_left _ (le_trans ?_ (triples_edge uv h M))
    let f : S → S := fun Z => insert u (insert v Z)
    have inj : Set.InjOn f (powersetCard 3 (univ \ {u, v}) : Finset S) := by
      intro Z hZ R hR e
      have aux : ∀ Q ∈ powersetCard 3 (univ \ {u, v}), f Q \ {u, v} = Q := by
        intro Q hQ
        ext w
        have := (mem_powersetCard.mp hQ).1
        have hw : w ∈ Q → w ≠ u ∧ w ≠ v := fun h => by simpa using this h
        change w ∈ insert u (insert v Q) \ {u, v} ↔ w ∈ Q
        simp only [mem_sdiff, mem_insert, mem_singleton]
        tauto
      rw [← aux Z hZ, ← aux R hR, e]
    have sub : A.filter (fun T => {u, v} ⊆ T) ⊆ (powersetCard 3 (univ \ {u, v})).image f := by
      intro T hT
      obtain ⟨TA, sT⟩ := mem_filter.mp hT
      refine mem_image.mpr ⟨T \ {u, v}, mem_powersetCard.mpr
        ⟨sdiff_subset_sdiff (subset_univ _) (Subset.refl _), ?_⟩, ?_⟩
      · rw [card_sdiff_of_subset sT, (mA TA).1, card_pair uv]
      · change insert u (insert v (T \ {u, v})) = T
        ext w
        have h1 : u ∈ T := sT (by simp)
        have h2 : v ∈ T := sT (by simp)
        simp only [mem_sdiff, mem_insert, mem_singleton]
        constructor
        · rintro (rfl | rfl | h)
          exacts [h1, h2, h.1]
        · intro h; tauto
    calc ∑ T ∈ A.filter (fun T => {u, v} ⊆ T), om (nE W.s T)
        = ∑ T ∈ A.filter (fun T => {u, v} ⊆ T), (if W.Rare T then om (nE W.s T) else 0) :=
          sum_congr rfl fun T hT => (ite_eq_left (mA (mem_filter.mp hT).1).2.1).symm
      _ ≤ ∑ T ∈ (powersetCard 3 (univ \ {u, v})).image f,
          (if W.Rare T then om (nE W.s T) else 0) := sum_le_sum_of_subset sub
      _ = _ := sum_image inj
  have all := sum_le_sum one
  rw [← sum_mul, ← nE_def W.s] at all
  have swap : ∑ p ∈ powersetCard 2 (univ : S),
      W.s p * ∑ T ∈ A.filter (fun T => p ⊆ T), om (nE W.s T) =
      ∑ T ∈ A, nE W.s T * om (nE W.s T) := by
    simp_rw [sum_filter, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun T _ => ?_
    generalize om (nE W.s T) = k
    rw [nE_def, sum_mul]
    have : powersetCard 2 T = (powersetCard 2 (univ : S)).filter (fun p => p ⊆ T) := by
      ext p
      rw [mem_filter, mem_powersetCard, mem_powersetCard]
      exact ⟨fun h => ⟨⟨subset_univ _, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
    rw [this, sum_filter]
    refine sum_congr rfl fun p _ => ?_
    split <;> simp
  rw [swap] at all
  have low : A.card * 12 ≤ ∑ T ∈ A, nE W.s T * om (nE W.s T) :=
    card_nsmul_le_sum _ _ 12 fun T hT => om_one (Nat.one_le_iff_ne_zero.mpr (mA hT).2.2)
  have := W.few
  omega

/-- At most 1150 five-sets have at most five majority edges. -/
theorem thin_five (M : W.Major) : (five (fun T => nE W.a T ≤ 5)).card ≤ 1150 := by
  have sub : five (fun T => nE W.a T ≤ 5) ⊆
      (five (fun T => nE W.a T ≤ 5 ∧ nE W.s T = 0 ∧ W.Free T) ∪
        five (fun T => W.Rare T ∧ nE W.s T ≠ 0)) ∪ (W.Ex.filter (fun E => E.card = 6)).biUnion (powersetCard 5) := by
    intro T hT
    obtain ⟨c5, aT⟩ := mem_five.mp hT
    by_cases f : W.Free T
    · by_cases s0 : nE W.s T = 0
      · exact mem_union_left _ (mem_union_left _ (mem_five.mpr ⟨c5, aT, s0, f⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_five.mpr ⟨c5, ⟨aT, f⟩, s0⟩))
    · unfold Free at f
      push Not at f
      obtain ⟨E, hE, TE⟩ := f
      exact mem_union_right _ (mem_biUnion.mpr ⟨E, mem_filter.mpr ⟨hE, W.six E hE⟩, mem_powersetCard.mpr ⟨TE, c5⟩⟩)
  have h1 := W.thin_clean M
  have h2 := W.thin_edges M
  have h3 : ((W.Ex.filter (fun E => E.card = 6)).biUnion (powersetCard 5)).card ≤ 5 * 6 := by
    refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ 6 fun E hE => ?_).trans
      (Nat.mul_le_mul_right 6 ((card_filter_le _ _).trans W.exc)))
    rw [card_powersetCard, (mem_filter.mp hE).2]; decide
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    ((Nat.add_le_add (card_union_le _ _) h3).trans (by omega)))

end World
end Common
