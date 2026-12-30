/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.PreisAchter

open Finset
namespace Kern
variable {d k : ℕ} {c : Finset (Fin d) → Fin k} {P L H : Finset (Fin k)}
  {S W : Finset (Fin d)} {t : Fin k}

private theorem gemischt (a : EinU c P L H W t) (s5 : S.card = 5)
    (lebt : PreisLebt c t S) (R O : Finset (Finset (Fin d)))
    (drei : ∀ z ∈ R, z ⊆ S ∧ z.card = 3 ∧ c z = t)
    (zwei : ∀ p ∈ O, p ⊆ S ∧ p.card = 2 ∧ c p = t ∧ ∀ z ∈ R, ¬ p ⊆ z) :
    R.card + O.card ≤ 5 := by
  have dis : Disjoint R O := disjoint_left.mpr fun x hr ho => by
    have := (drei x hr).2.1
    have := (zwei x ho).2.1
    omega
  rw [← card_union_of_disjoint dis]
  refine a.breite lebt (R ∪ O) ?_ ?_
  · intro x hx
    rcases mem_union.mp hx with hr | ho
    · obtain ⟨xs, x3, e⟩ := drei x hr
      exact ⟨e, echt xs (by omega)⟩
    · obtain ⟨xs, x2, e, _⟩ := zwei x ho
      exact ⟨e, echt xs (by omega)⟩
  · intro x hx y hy ne xy
    rcases mem_union.mp (mem_coe.mp hx) with xr | xo <;>
      rcases mem_union.mp (mem_coe.mp hy) with yr | yo
    · exact ne (eq_of_subset_of_card_le xy (by rw [(drei x xr).2.1, (drei y yr).2.1]))
    · have h := card_le_card xy
      rw [(drei x xr).2.1, (zwei y yo).2.1] at h
      omega
    · exact (zwei x xo).2.2.2 y yr xy
    · exact ne (eq_of_subset_of_card_le xy (by rw [(zwei x xo).2.1, (zwei y yo).2.1]))

theorem EinU.inzidenz (a : EinU c P L H W t) (s5 : S.card = 5)
    (lebt : PreisLebt c t S) :
    ((powersetCard 2 S).filter fun p => c p ≠ t).card ≤
      ∑ p ∈ (powersetCard 2 S).filter (fun p => c p ≠ t),
        ((band p S 3).filter fun z => c z ≠ t).card := by
  let A := powersetCard 2 S
  let R := (powersetCard 3 S).filter fun z => c z = t
  let U := A.filter fun p => c p = t
  let M := A.filter fun p => c p ≠ t
  let anz (p) := (R.filter fun z => p ⊆ z).card
  let O := U.filter fun p => anz p = 0
  have mA {p} : p ∈ A ↔ p ⊆ S ∧ p.card = 2 := mem_powersetCard
  have mR {z} : z ∈ R ↔ (z ⊆ S ∧ z.card = 3) ∧ c z = t := by
    simp only [R, mem_filter, mem_powersetCard]
  have mU {p} : p ∈ U ↔ (p ⊆ S ∧ p.card = 2) ∧ c p = t := by
    simp only [U, mem_filter, mA]
  have split : U.card + M.card = 10 := by
    have h := card_filter_add_card_filter_not (s := A) (fun p => c p = t)
    exact h.trans (by rw [show A = powersetCard 2 S from rfl, card_powersetCard, s5]; rfl)
  have u5 : U.card ≤ 5 := by
    refine a.rang lebt (by omega : 2 < S.card) U ?_
    intro p hp
    obtain ⟨ps, eq⟩ := mU.mp hp
    exact ⟨eq, ps⟩
  have ro : R.card + O.card ≤ 5 := by
    refine gemischt a s5 lebt R O ?_ ?_
    · intro z hz
      obtain ⟨⟨zs, z3⟩, eq⟩ := mR.mp hz
      exact ⟨zs, z3, eq⟩
    · intro p hp
      obtain ⟨hu, zero⟩ := mem_filter.mp hp
      obtain ⟨⟨ps, p2⟩, eq⟩ := mU.mp hu
      exact ⟨ps, p2, eq, fun z hz pz =>
        (filter_eq_empty_iff.mp (card_eq_zero.mp zero)) hz pz⟩

  have deckt : U.card ≤ O.card + ∑ p ∈ U, anz p := by
    unfold O
    rw [card_filter _ U, ← sum_add_distrib, card_eq_sum_ones]
    refine sum_le_sum fun p _ => ?_
    split <;> omega
  -- Every three-set with a colour in U contains three pairs in total.
  have alle : ∑ p ∈ U, anz p + ∑ p ∈ M, anz p = 3 * R.card := by
    rw [show (∑ p ∈ U, anz p) + ∑ p ∈ M, anz p = ∑ p ∈ A, anz p from
      sum_filter_add_sum_filter_not A (fun p => c p = t) anz]
    unfold anz
    rw [count_swap A R (fun p z => p ⊆ z), mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl ?_
    intro z hz
    obtain ⟨⟨zs, z3⟩, _⟩ := mR.mp hz
    have e : A.filter (· ⊆ z) = powersetCard 2 z := by
      ext p
      rw [mem_filter, mA, mem_powersetCard]
      exact ⟨fun ⟨⟨_, a⟩, b⟩ => ⟨b, a⟩, fun ⟨b, a⟩ => ⟨⟨b.trans zs, a⟩, b⟩⟩
    rw [e, card_powersetCard, z3]
    rfl

  have drei : (∑ p ∈ M, anz p) + (∑ p ∈ M, ((band p S 3).filter fun z => c z ≠ t).card)
      = 3 * M.card := by
    rw [← sum_add_distrib, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl ?_
    intro p hp
    obtain ⟨ps, p2⟩ := mA.mp (mem_filter.mp hp).1
    have e : R.filter (p ⊆ ·) = (band p S 3).filter fun z => c z = t := by
      ext z
      rw [mem_filter, mR, mem_filter, mem_band]
      tauto
    unfold anz
    rw [e, card_filter_add_card_filter_not, card_band ps (by omega), s5, p2]
    rfl
  change M.card ≤ ∑ p ∈ M, ((band p S 3).filter fun z => c z ≠ t).card
  omega

end Kern
