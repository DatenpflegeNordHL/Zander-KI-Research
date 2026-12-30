/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLLast

open Finset
namespace ZL.Kuerz
variable {d k b : ℕ} {X : Finset (Fin d)} {c : Finset (Fin d) → Fin k}
  {a : Fin k} {x : Fin d} {E : Finset (Finset (Fin d))} {e : Finset (Fin d)}

theorem arm_weg (he : e ∈ E) (hx : x ∈ e) (ha : c e = a) :
    grad c (E.erase e) x a + 1 = grad c E x a := by
  have eq : armfeld c (E.erase e) x a = (armfeld c E x a).erase e := by
    ext f
    simp [armfeld,fach,and_assoc]
  unfold grad
  rw [eq,card_erase_add_one (by simp [armfeld,fach,he,hx,ha])]

theorem weg (he : e ∈ E) (A : Finset (Fin d × Fin k))
    (ok : ∀ z ∈ A, z.1 ∈ X ∧ z.1 ∈ e ∧ c e = z.2 ∧ b < grad c E z.1 z.2) :
    last c (E.erase e) X b + A.card ≤ last c E X b := by
  have sub : A ⊆ X ×ˢ (univ : Finset (Fin k)) :=
    fun z hz => mem_product.mpr ⟨(ok z hz).1,mem_univ _⟩
  have eq : ∑ z ∈ X ×ˢ (univ : Finset (Fin k)), (if z ∈ A then 1 else 0 : ℕ) = A.card := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub]
    simp
  unfold last
  rw [← eq, ← sum_add_distrib]
  apply sum_le_sum
  intro z _
  split
  · rename_i h
    obtain ⟨_,hx,ha,hg⟩ := ok z h
    have := arm_weg he hx ha
    omega
  · exact Nat.add_zero _ ▸ Nat.sub_le_sub_right (grad_mono (c := c) (erase_subset e E) z.1 z.2) b

theorem senken (t : ℕ) (ok : Finset (Finset (Fin d)) → Prop)
    (step : ∀ F ⊆ E, ¬ok F → ∃ e ∈ F, last c (F.erase e) X b + t ≤ last c F X b) :
    ∃ F ⊆ E, ok F ∧ t*(E.card - F.card) + last c F X b ≤ last c E X b := by
  classical
  let S := E.powerset.filter fun F => t*(E.card - F.card) + last c F X b ≤ last c E X b
  have h : E ∈ S := by simp [S]
  obtain ⟨F,hF,m⟩ := exists_min_image S card ⟨_,h⟩
  obtain ⟨s,w⟩ := mem_filter.mp hF
  have sub := mem_powerset.mp s
  refine ⟨F, sub, ?_, w⟩
  by_contra hf
  obtain ⟨e,he,le⟩ := step F sub hf
  have er := card_erase_add_one he
  have cs := card_le_card sub
  have h' : F.erase e ∈ S := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),?_⟩
    rw [show E.card - (F.erase e).card = E.card - F.card + 1 by omega,Nat.mul_add,Nat.mul_one]
    omega
  have := m _ h'
  omega

theorem einzeln (c : Finset (Fin d) → Fin k) (E : Finset (Finset (Fin d))) (X : Finset (Fin d)) (b : ℕ) :
    ∃ F ⊆ E, Deckel c F X b ∧ E.card - F.card ≤ last c E X b := by
  have step : ∀ F ⊆ E, ¬Deckel c F X b → ∃ e ∈ F, last c (F.erase e) X b + 1 ≤ last c F X b := by
    intro F _ h
    unfold Deckel at h
    push Not at h
    obtain ⟨x,hx,a,ha⟩ := h
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < (armfeld c F x a).card from Nat.zero_lt_of_lt ha)
    obtain ⟨he',he''⟩ := mem_filter.mp he
    obtain ⟨ee,eq⟩ := mem_filter.mp he'
    refine ⟨e,ee,?_⟩
    have hh := weg (c := c) (X := X) (b := b) ee {(x,a)} (by
      intro z hz
      obtain rfl := mem_singleton.mp hz
      exact ⟨hx,he'',eq,ha⟩)
    simpa using hh
  obtain ⟨F,sub,h,le⟩ := senken 1 _ step
  exact ⟨F,sub,h,by omega⟩

theorem doppelt (c : Finset (Fin d) → Fin k) (sub : E ⊆ X.powersetCard 2) (b : ℕ) :
    ∃ F ⊆ E, KeinDoppel c F b ∧ 2*(E.card - F.card) + last c F X b ≤ last c E X b := by
  apply senken 2
  intro F s h
  unfold KeinDoppel at h
  push Not at h
  obtain ⟨x,y,he,a,eq,hx,hy⟩ := h
  obtain ⟨xy,sz⟩ := mem_powersetCard.mp (sub (s he))
  have ne : x ≠ y := by rintro rfl; simp at sz
  refine ⟨_,he,?_⟩
  have hh := weg (c := c) (X := X) (b := b) he {(x,a),(y,a)} (by
    intro z hz
    rcases mem_insert.mp hz with rfl|p
    · exact ⟨xy (by simp),by simp,eq,hx⟩
    · obtain rfl := mem_singleton.mp p
      exact ⟨xy (by simp),by simp,eq,hy⟩)
  simpa [ne] using hh

end ZL.Kuerz
