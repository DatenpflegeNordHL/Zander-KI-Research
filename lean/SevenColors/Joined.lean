/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Single

/-! Thin five-sets with exactly one s-edge uv, in the case
that some far point is joined to both u and v by y. -/

open Finset
namespace Common
open scoped Classical
namespace World
variable (W : World)

/-- Number of triples in A through p. -/
theorem count_through {A : S} {p : V} (hp : p ∈ A) :
    ((powersetCard 3 A).filter (fun Z => p ∈ Z)).card ≤ (A.card - 1).choose 2 := by
  rw [← card_erase_of_mem hp, ← card_powersetCard]
  refine card_le_card_of_injOn (fun Z => Z.erase p) ?_ ?_
  · intro Z hZ
    obtain ⟨h, pZ⟩ := mem_filter.mp hZ
    obtain ⟨ZA, cZ⟩ := mem_powersetCard.mp h
    exact mem_powersetCard.mpr ⟨erase_subset_erase p ZA, by rw [card_erase_of_mem pZ, cZ]⟩
  · intro Z hZ R hR e
    rw [← insert_erase (mem_filter.mp hZ).2, ← insert_erase (mem_filter.mp hR).2]
    exact congrArg (insert p) e

/-- Triples in A containing a given pair and avoiding B. -/
theorem count_pair {A B : S} {a b : V} (ab : a ≠ b) (ha : a ∈ A \ B) (hb : b ∈ A \ B) :
    ((powersetCard 3 A).filter (fun Z => a ∈ Z ∧ b ∈ Z ∧ Disjoint Z B)).card ≤ (A \ B).card - 2 := by
  have sub : ({a, b} : S) ⊆ A \ B := insert_subset ha (singleton_subset_iff.mpr hb)
  rw [← card_pair ab, ← card_sdiff_of_subset sub, ← Nat.choose_one_right ((A \ B) \ {a, b}).card,
    ← card_powersetCard]
  refine card_le_card_of_injOn (fun Z => Z \ {a, b}) ?_ ?_
  · intro Z hZ
    obtain ⟨h, aZ, bZ, d⟩ := mem_filter.mp hZ
    obtain ⟨ZA, cZ⟩ := mem_powersetCard.mp h
    refine mem_powersetCard.mpr ⟨sdiff_subset_sdiff (fun z hz => mem_sdiff.mpr
      ⟨ZA hz, disjoint_left.mp d hz⟩) (Subset.refl _), ?_⟩
    rw [card_sdiff_of_subset (insert_subset aZ (singleton_subset_iff.mpr bZ)), cZ, card_pair ab]
  · intro Z hZ R hR e
    obtain ⟨-, aZ, bZ, -⟩ := mem_filter.mp hZ
    obtain ⟨-, aR, bR, -⟩ := mem_filter.mp hR
    rw [← sdiff_union_of_subset (insert_subset aZ (singleton_subset_iff.mpr bZ)),
      ← sdiff_union_of_subset (insert_subset aR (singleton_subset_iff.mpr bR))]
    exact congrArg (· ∪ ({a, b} : S)) e

/-- s-neighbours of p inside A. -/
noncomputable def sn (A : S) (p : V) : S := (A.erase p).filter (fun w => W.s {p, w} = 1)

theorem sn_card (A : S) (p : V) : (W.sn A p).card = dg W.s p (A.erase p) := by
  unfold sn
  rw [dg_def, card_eq_sum_ones, sum_filter]
  refine sum_congr rfl fun i hi => ?_
  have := W.tot p i (mem_erase.mp hi).1.symm
  split <;> omega

theorem mem_sn {A : S} {p w : V} : w ∈ W.sn A p ↔ w ≠ p ∧ w ∈ A ∧ W.s {p, w} = 1 := by
  unfold sn; rw [mem_filter, mem_erase, and_assoc]

section
variable {W} {u v : V} (uv : u ≠ v) (suv : W.s {u, v} = 1)
include uv suv

/-- What a point p joined to u and v forces on every triple. -/
theorem touch (M : W.Major) {Z : S} (hZ : Z ∈ W.trip u v) {p : V} (hp : p ∈ W.far u v)
    (dp : W.del u v p = 2) (pZ : p ∉ Z) :
    (∃ a ∈ W.sn (W.far u v) p, ∃ b ∈ W.sn (W.far u v) p, a ≠ b ∧ a ∈ Z ∧ b ∈ Z) ∨
    (∃ q ∈ W.sn (W.far u v) p, q ∈ Z ∧ ∃ t ∈ Z, t ∈ W.far u v ∧ W.del u v t = 2 ∧ t ≠ p ∧
      W.s {p, t} = 0) := by
  have w4 := wt_ge uv suv hZ
  have ZF := (W.mem_trip.mp hZ).1.1
  have eq : dg W.s p Z = (Z.filter (fun w => W.s {p, w} = 1)).card := by
    rw [dg_def, card_eq_sum_ones, sum_filter]
    refine sum_congr rfl fun i hi => ?_
    have := W.tot p i (fun e => pZ (e ▸ hi))
    split <;> omega
  have back : ∀ i ∈ Z.filter (fun w => W.s {p, w} = 1), i ∈ W.sn (W.far u v) p ∧ i ∈ Z := by
    intro i hi
    obtain ⟨iZ, si⟩ := mem_filter.mp hi
    exact ⟨W.mem_sn.mpr ⟨fun e => pZ (e ▸ iZ), ZF iZ, si⟩, iZ⟩
  by_cases two : 2 ≤ dg W.s p Z
  · left
    rw [eq] at two
    obtain ⟨a, ha, b, hb, ab⟩ := one_lt_card.mp two
    exact ⟨a, (back a ha).1, b, (back b hb).1, ab, (back a ha).2, (back b hb).2⟩
  · right
    rcases extend uv suv M hZ hp pZ (by omega) with h | ⟨h1, t, tZ, dt, yt⟩
    · omega
    · rw [eq] at h1
      obtain ⟨q, hq⟩ := card_pos.mp (show 0 < (Z.filter (fun w => W.s {p, w} = 1)).card by omega)
      have tp : t ≠ p := fun e => pZ (e ▸ tZ)
      have := W.tot t p tp
      exact ⟨q, (back q hq).1, (back q hq).2, t, tZ, ZF tZ, dt, tp, by rw [pair_comm]; omega⟩

theorem trip_some (M : W.Major) {p : V} (hp : p ∈ W.far u v) (dp : W.del u v p = 2) :
    ∃ d r n : ℕ, n = (W.far u v).card ∧ r = nE W.s (W.far u v) ∧ d ≤ r ∧
      ((W.trip u v).card ≤ (n - 1).choose 2 + d.choose 2 * (n - 3) ∨
       ∃ e m, 1 ≤ d ∧ d + e ≤ r ∧ m ≤ 2 * (r - d) ∧
        (W.trip u v).card ≤ (e + 1) * (n - 2) + d.choose 2 * (n - 3) + d * m * (n - 3)) := by
  -- choose p with the fewest s-neighbours
  let K := (W.far u v).filter (fun w => W.del u v w = 2)
  have mK : ∀ {w}, w ∈ K ↔ w ∈ W.far u v ∧ W.del u v w = 2 := by intro w; exact mem_filter
  obtain ⟨p, hpK, small⟩ := exists_min_image K (fun w => (W.sn (W.far u v) w).card)
    ⟨p, mK.mpr ⟨hp, dp⟩⟩
  obtain ⟨hp, dp⟩ := mK.mp hpK
  set A := W.far u v with hA
  let D := W.sn A p
  let T := K.filter (fun t => t ≠ p ∧ W.s {p, t} = 0)
  have split := nE_erase W.s hp
  have dD : D.card = dg W.s p (A.erase p) := W.sn_card A p
  refine ⟨D.card, _, _, rfl, rfl, by omega, ?_⟩
  let F1 := (W.trip u v).filter (fun Z => p ∈ Z)
  let F2 := (powersetCard 2 D).biUnion (fun q => (powersetCard 3 A).filter
    (fun Z => q ⊆ Z ∧ Disjoint Z {p}))
  let F3 := (D ×ˢ T).biUnion (fun q => (powersetCard 3 A).filter
    (fun Z => q.1 ∈ Z ∧ q.2 ∈ Z ∧ Disjoint Z {p}))
  have DA : ∀ q ∈ D, q ∈ A \ {p} := fun q hq => by
    obtain ⟨h1, h2, -⟩ := W.mem_sn.mp hq
    exact mem_sdiff.mpr ⟨h2, by simpa using h1⟩
  have TA : ∀ q ∈ T, q ∈ A \ {p} := fun q hq => by
    obtain ⟨h1, h2, -⟩ := mem_filter.mp hq
    exact mem_sdiff.mpr ⟨(mK.mp h1).1, by simpa using h2⟩
  have cA : (A \ {p}).card - 2 = A.card - 3 := by
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr hp), card_singleton]; omega
  have cover : W.trip u v ⊆ F1 ∪ F2 ∪ F3 := by
    intro Z hZ
    by_cases pZ : p ∈ Z
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hZ, pZ⟩))
    have hZ3 : Z ∈ powersetCard 3 A := mem_powersetCard.mpr (W.mem_trip.mp hZ).1
    have dj : Disjoint Z {p} := disjoint_singleton_right.mpr pZ
    rcases touch uv suv M hZ hp dp pZ with ⟨a, ha, b, hb, ab, aZ, bZ⟩ | ⟨q, hq, qZ, t, tZ, h1, h2, h3, h4⟩
    · refine mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨{a, b}, ?_, ?_⟩))
      · exact mem_powersetCard.mpr ⟨insert_subset ha (singleton_subset_iff.mpr hb), card_pair ab⟩
      · exact mem_filter.mpr ⟨hZ3, insert_subset aZ (singleton_subset_iff.mpr bZ), dj⟩
    · refine mem_union_right _ (mem_biUnion.mpr ⟨(q, t), ?_, ?_⟩)
      · exact mem_product.mpr ⟨hq, mem_filter.mpr ⟨mK.mpr ⟨h1, h2⟩, h3, h4⟩⟩
      · exact mem_filter.mpr ⟨hZ3, qZ, tZ, dj⟩
  have c2 : F2.card ≤ D.card.choose 2 * (A.card - 3) := by
    rw [← card_powersetCard]
    refine card_biUnion_le.trans (sum_le_card_nsmul _ _ _ fun q hq => ?_)
    obtain ⟨qD, cq⟩ := mem_powersetCard.mp hq
    obtain ⟨a, b, ab, rfl⟩ := card_eq_two.mp cq
    rw [← cA]
    refine le_trans (card_le_card ?_) (count_pair ab (DA a (qD (by simp))) (DA b (qD (by simp))))
    intro Z hZ
    obtain ⟨h1, h2, h3⟩ := mem_filter.mp hZ
    exact mem_filter.mpr ⟨h1, h2 (by simp), h2 (by simp), h3⟩
  have c3 : F3.card ≤ D.card * T.card * (A.card - 3) := by
    rw [← card_product]
    refine card_biUnion_le.trans (sum_le_card_nsmul _ _ _ fun q hq => ?_)
    obtain ⟨h1, h2⟩ := mem_product.mp hq
    rw [← cA]
    refine count_pair (fun e => ?_) (DA _ h1) (TA _ h2)
    have k1 := (W.mem_sn.mp h1).2.2
    have k2 := (mem_filter.mp h2).2.2
    rw [e] at k1; omega
  have tot := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have c1 : F1.card ≤ (A.card - 1).choose 2 := by
    refine le_trans (card_le_card ?_) (count_through hp)
    intro Z hZ
    obtain ⟨h1, h2⟩ := mem_filter.mp hZ
    exact mem_filter.mpr ⟨mem_powersetCard.mpr (W.mem_trip.mp h1).1, h2⟩
  by_cases simple : D.card = 0 ∨ T.card = 0
  · left
    have : D.card * T.card = 0 := by rcases simple with h | h <;> rw [h] <;> simp
    rw [this, zero_mul] at c3
    omega
  push Not at simple
  right
  obtain ⟨a, ha⟩ := card_pos.mp (Nat.pos_of_ne_zero simple.2)
  obtain ⟨aK, ap, sa⟩ := mem_filter.mp ha
  obtain ⟨aA, da⟩ := mK.mp aK
  have drop : ∀ t ∈ T, D.card ≤ dg W.s t ((A.erase p).erase t) ∧
      (W.sn A t).card = dg W.s t ((A.erase p).erase t) := by
    intro t ht
    obtain ⟨tK, tp, st⟩ := mem_filter.mp ht
    have h1 := small t tK
    have h2 := W.sn_card A t
    have h3 := dgE W.s (mem_erase.mpr ⟨tp.symm, hp⟩ : p ∈ A.erase t) (x := t)
    rw [erase_right_comm, pair_comm, st, zero_add] at h3
    exact ⟨h1.trans (h2.trans h3).le, h2.trans h3⟩
  have TE : T ⊆ A.erase p := fun t ht => by
    obtain ⟨h1, h2⟩ := mem_sdiff.mp (TA t ht)
    exact mem_erase.mpr ⟨by simpa using h2, h1⟩
  refine ⟨(W.sn A a).card, T.card, by omega, ?_, ?_, ?_⟩
  · have h1 := (drop a ha).2
    have h2 := nE_erase W.s (TE ha)
    omega
  · have h1 := handshake W.s (A.erase p)
    have h2 : T.card ≤ ∑ t ∈ T, dg W.s t ((A.erase p).erase t) := by
      rw [card_eq_sum_ones]
      exact sum_le_sum fun t ht => (Nat.one_le_iff_ne_zero.mpr simple.1).trans (drop t ht).1
    have h3 := h2.trans (sum_le_sum_of_subset TE)
    rw [h1] at h3
    omega
  · -- triples through p also touch a or an s-neighbour of a
    have c1' : F1.card ≤ ((W.sn A a).card + 1) * (A.card - 2) := by
      let B := insert a (W.sn A a)
      have cB : B.card ≤ (W.sn A a).card + 1 := card_insert_le _ _
      have pB : ∀ b ∈ B, b ∈ A ∧ p ≠ b := by
        intro b hb
        rcases mem_insert.mp hb with rfl | h
        · exact ⟨aA, ap.symm⟩
        · obtain ⟨h1, h2, h3⟩ := W.mem_sn.mp h
          refine ⟨h2, fun e => ?_⟩
          rw [← e, pair_comm] at h3; omega
      have sub : F1 ⊆ B.biUnion (fun b => (powersetCard 3 A).filter
          (fun Z => p ∈ Z ∧ b ∈ Z ∧ Disjoint Z ∅)) := by
        intro Z hZ
        obtain ⟨h1, h2⟩ := mem_filter.mp hZ
        have hZ3 : Z ∈ powersetCard 3 A := mem_powersetCard.mpr (W.mem_trip.mp h1).1
        by_cases aZ : a ∈ Z
        · exact mem_biUnion.mpr ⟨a, mem_insert_self _ _, mem_filter.mpr ⟨hZ3, h2, aZ,
            disjoint_empty_right _⟩⟩
        rcases touch uv suv M h1 aA da aZ with ⟨b, hb, -, -, -, bZ, -⟩ | ⟨b, hb, bZ, -⟩ <;>
        exact mem_biUnion.mpr ⟨b, mem_insert_of_mem hb, mem_filter.mpr ⟨hZ3, h2, bZ,
            disjoint_empty_right _⟩⟩
      refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
      refine (sum_le_card_nsmul _ _ (A.card - 2) fun b hb => ?_).trans
        (Nat.mul_le_mul_right _ cB)
      have := count_pair (A := A) (B := ∅) (pB b hb).2 (by simpa using hp) (by simpa using (pB b hb).1)
      rwa [sdiff_empty] at this
    omega

end
end World
end Common
