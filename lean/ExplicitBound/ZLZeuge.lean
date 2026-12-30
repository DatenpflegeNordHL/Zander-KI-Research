/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLAcht

open Finset
namespace ZL.Acht
variable {d k i : ℕ} {c : Finset (Fin d) → Fin k} {K L : Finset (Fin k)}
  {T : Finset (Fin d)} {u : Fin k → Fin d} {f : Fin 8 → Fin d}
  {a b : Fin k} {A : G}

def antikette (A : G) : Prop := ∀ x ∈ A, ∀ y ∈ A, x ⊆ y → x = y
attribute [-instance] Fintype.decidableForallFintype in
instance instAnti (A : G) : Decidable (antikette A) := by unfold antikette; infer_instance

def gut (i : ℕ) (A : G) : Prop :=
  (∀ x ∈ A, i ≤ (x \ rand).card) ∧ antikette A
attribute [-instance] Fintype.decidableForallFintype in
instance instGut (i : ℕ) (A : G) : Decidable (gut i A) := by unfold gut; infer_instance

def marke (c : Finset (Fin d) → Fin k) (L K : Finset (Fin k)) (f : Fin 8 → Fin d)
    (x : X) : ℕ := if c (x.image f) ∈ L \ K then 1 else 0

def anzahl (m : X → ℕ) (A : G) := ∑ x ∈ A, m x

theorem Nummer.zeuge (h : Nummer K u T f a b) (s : Sterne c K u T) (t : T.card = 6)
    (hh : gut i A) (L : Finset (Fin k)) :
    ∃ Q : Finset (Finset (Fin d)), Wahl c (K.image u) T i Q ∧
      (∀ x ∈ Q, c x ∈ L \ K) ∧ Q.card = anzahl (marke c L K f) A := by
  obtain ⟨inj,hr,hu⟩ := h.ganz s t
  let M := A.filter (fun x => c (x.image f) ∈ L \ K)
  have mono : Function.Injective (Finset.image f) := by
    intro x y he
    exact Subset.antisymm ((image_subset_image_iff inj).mp he.subset)
      ((image_subset_image_iff inj).mp he.symm.subset)
  refine ⟨M.image (Finset.image f),⟨?_,?_,?_⟩,?_,?_⟩
  · intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    rw [← hu]
    exact image_mono _ (subset_univ _)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rw [← hr, ← image_sdiff _ _ inj, card_image_of_injective _ inj]
    exact hh.1 x (mem_filter.mp hx).1
  · intro x hx y hy _ xy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    rw [hh.2 _ (mem_filter.mp hv).1 _ (mem_filter.mp hw).1 ((image_subset_image_iff inj).mp xy)]
  · intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hv).2
  · rw [card_image_of_injective _ mono]
    simp [M,anzahl,marke,sum_boole]

def Grenze (m : X → ℕ) (i w : ℕ) : Prop :=
  5 ≤ w ∧ ∀ A : G, gut i A → anzahl m A ≤ w

theorem groesste (m : X → ℕ) (i : ℕ) :
    ∃ A : G, gut i A ∧ Grenze m i (max 5 (anzahl m A)) := by
  let H := univ.filter (gut i)
  have ne : H.Nonempty := ⟨∅,by simp [H,gut,antikette]⟩
  obtain ⟨A,ha,best⟩ := exists_max_image H (anzahl m) ne
  exact ⟨A,(mem_filter.mp ha).2,le_max_left _ _,fun Q hq =>
    (best Q (mem_filter.mpr ⟨mem_univ _,hq⟩)).trans (le_max_right _ _)⟩

end ZL.Acht
