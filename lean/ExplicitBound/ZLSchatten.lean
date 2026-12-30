/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLMinimal
import ExplicitBound.ZLAbzug

open Finset Kern
open scoped BigOperators
namespace ZL
variable {B d k i r : ℕ} {c : Finset (Fin d) → Fin k} {P L : Finset (Fin k)}
  {S Y : Finset (Fin d)} {b : Fin k}
  {F : Finset (Fin d) → Finset (Finset (Fin d))}

def fach (c : Finset (Fin d) → Fin k) (A : Finset (Finset (Fin d))) (b : Fin k) :=
  A.filter fun X => c X = b

structure Wahl (c : Finset (Fin d) → Fin k) (S T : Finset (Fin d))
    (i : ℕ) (A : Finset (Finset (Fin d))) : Prop where
  ort : ∀ X ∈ A, X ⊆ S ∪ T
  gross : ∀ X ∈ A, i ≤ (X \ S).card
  anti : ∀ X ∈ A, ∀ Z ∈ A, c X = c Z → X ⊆ Z → X = Z

theorem Minimal.schatten (m : Minimal B c P L)
    (lebt : b ∈ L \ tot c L (S ∪ Y)) (ir : i ≤ r) (ry : r ≤ Y.card)
    (h : ∀ T ∈ Y.powersetCard r, Wahl c S T i (F T)) :
    (𝔼 T ∈ Y.powersetCard r, ((fach c (F T) b).card : ℚ)) ≤
      5 * ((r.choose i : ℚ) / Y.card.choose i) := by
  let G := (fach c (S ∪ Y).powerset b).filter (fun X => i ≤ (X \ S).card)
  have sub (T) (ht : T ∈ Y.powersetCard r) : fach c (F T) b ⊆ G := by
    intro X hx
    obtain ⟨mem, eq⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (((h T ht).ort X mem).trans
      (union_subset_union (Subset.refl _) (mem_powersetCard.mp ht).1)), eq⟩, (h T ht).gross X mem⟩
  obtain ⟨p, hp⟩ := fuenf_ordnungen G (by
    intro A ag
    apply m.breite (mem_sdiff.mp lebt).1 (mem_sdiff.mp lebt).2 A
    intro X ax
    obtain ⟨ss, eq⟩ := mem_filter.mp (mem_filter.mp (ag ax)).1
    exact ⟨eq, mem_powerset.mp ss⟩)
  let teil (j : Fin 5) (A : Finset (Finset (Fin d))) :=
    A.filter fun X => cut (p j) X.card = X
  let last (T : Finset (Fin d)) (j : Fin 5) : ℚ := (teil j (fach c (F T) b)).card
  have einzel (j : Fin 5) :
      (𝔼 T ∈ Y.powersetCard r, last T j) ≤ (r.choose i : ℚ) / Y.card.choose i := by
    have drin (T) (ht : T ∈ Y.powersetCard r) :
        teil j (fach c (F T) b) ⊆ teil j G := filter_subset_filter _ (sub T ht)
    by_cases ne : (teil j G).Nonempty
    · obtain ⟨U, hu, low⟩ := exists_min_image _ card ne
      refine le_trans ?_ (einschluss_le (mem_filter.mp (mem_filter.mp hu).1).2 ir ry)
      apply expect_le_expect
      intro T ht
      have teilsub (X Z) (hx : X ∈ teil j (fach c (F T) b))
          (hz : Z ∈ teil j (fach c (F T) b)) (xz : X.card ≤ Z.card) : X = Z := by
        obtain ⟨hx', ex⟩ := mem_filter.mp hx
        obtain ⟨hz', ez⟩ := mem_filter.mp hz
        obtain ⟨ax, cx⟩ := mem_filter.mp hx'
        obtain ⟨az, cz⟩ := mem_filter.mp hz'
        apply (h T ht).anti X ax Z az (cx.trans cz.symm)
        simpa only [ex, ez] using cut_mono (p j) xz
      split_ifs with ut
      · have le : (teil j (fach c (F T) b)).card ≤ 1 := by
          apply card_le_one.mpr
          intro X hx Z hz
          rcases le_total X.card Z.card with e|e
          · exact teilsub X Z hx hz e
          · exact (teilsub Z X hz hx e).symm
        unfold last
        exact_mod_cast le
      · have eq : teil j (fach c (F T) b) = ∅ := by
          apply eq_empty_of_forall_notMem
          intro X hx
          obtain ⟨hx', ex⟩ := mem_filter.mp hx
          have ux : U ⊆ X := by
            simpa only [(mem_filter.mp hu).2, ex] using cut_mono (p j) (low X (drin T ht hx))
          have xt := (h T ht).ort X (mem_filter.mp hx').1
          apply ut
          intro x h'
          exact (mem_union.mp (xt (ux (mem_sdiff.mp h').1))).resolve_left (mem_sdiff.mp h').2
        simp [last, eq]
    · have eq (T) (ht : T ∈ Y.powersetCard r) : last T j = 0 := by
        have empty : teil j (fach c (F T) b) = ∅ := by
          exact eq_empty_of_forall_notMem fun X hx => ne ⟨X, drin T ht hx⟩
        simp [last, empty]
      rw [expect_eq_zero eq]
      positivity
  calc
    _ ≤ 𝔼 T ∈ Y.powersetCard r, ∑ j : Fin 5, last T j := by
      apply expect_le_expect
      intro T ht
      have all : fach c (F T) b ⊆ univ.biUnion (fun j => teil j (fach c (F T) b)) := by
        intro X hx
        obtain ⟨j, eq⟩ := hp X (sub T ht hx)
        exact mem_biUnion.mpr ⟨j, mem_univ _, mem_filter.mpr ⟨hx, eq⟩⟩
      unfold last
      exact_mod_cast (card_le_card all).trans card_biUnion_le
    _ ≤ _ := by
      rw [expect_sum_comm]
      apply le_trans (sum_le_sum (fun j _ => einzel j))
      simp
end ZL
