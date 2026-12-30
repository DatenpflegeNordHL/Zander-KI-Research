/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLEinzel
import ExplicitBound.ZLLokalH

open Finset
open scoped BigOperators
namespace ZL
variable {d k B : ℕ} {c : Finset (Fin d) → Fin k} {P L : Finset (Fin k)}
  {F G : Finset (Finset (Fin d))} {S : Finset (Fin d)}

theorem schachtel (s : F ⊆ G) : F.biUnion id ⊆ G.biUnion id := by
  intro x hx
  obtain ⟨X,h,e⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨X,s h,e⟩

theorem viele_beste (dis : (F : Set (Finset (Fin d))).PairwiseDisjoint id)
    (c : Finset (Fin d) → Fin k) (t : Fin k) :
    (∑ X ∈ F, beste c X t) ≤ beste c (F.biUnion id) t := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert X F nf ih =>
    have dg : (F : Set (Finset (Fin d))).PairwiseDisjoint id :=
      dis.subset (show F ⊆ insert X F from subset_insert _ _)
    have ad : Disjoint X (F.biUnion id) := by
      apply (disjoint_biUnion_right _ _ _).mpr
      exact fun Y hy => dis (mem_insert_self _ _) (mem_insert_of_mem hy)
        (fun e => nf (e.symm ▸ hy))
    rw [sum_insert nf, biUnion_insert, id_eq]
    exact (Nat.add_le_add_left (ih dg) _).trans (gemeinsam ad subset_union_left subset_union_right)

theorem viele_q (dis : (F : Set (Finset (Fin d))).PairwiseDisjoint id)
    (c : Finset (Fin d) → Fin k) (t : Fin k) :
    (𝔼 T ∈ F.powersetCard 1, ∑ X ∈ T, (beste c X t : ℚ)) ≤
      (beste c (F.biUnion id) t : ℚ) / F.card := by
  rw [mittel_einzel]
  exact div_le_div_of_nonneg_right (by exact_mod_cast viele_beste dis c t) (by positivity)

theorem Minimal.blockmittel (m : Minimal B c P L)
    (dis : (F : Set (Finset (Fin d))).PairwiseDisjoint id) (ne : F.Nonempty)
    {a b : ℚ} (bn : 0 ≤ b)
    (gr : ∀ X ⊆ F.biUnion id, ((tot c L X).card:ℚ) ≤ a * X.card + b) :
    (∑ X ∈ F, (masse c L X : ℚ)) ≤ (wert c L (F.biUnion id):ℚ) +
      5 * (a * (F.biUnion id).card) * harm (F.card-1) + 5*b*F.card := by
  let H (T : Finset (Finset (Fin d))) := tot c L (T.biUnion id)
  let f (T : Finset (Finset (Fin d))) (t : Fin k) := ∑ X ∈ T, (beste c X t : ℚ)
  have h : Abzug F L H 1 f (fun q => 5/(q:ℚ)) := by
    refine ⟨fun _ => sdiff_subset, fun _ sub _ => tot_mono (schachtel sub),
      fun _ _ _ => by positivity, ?_⟩
    intro T tf _ t ht
    exact (viele_q (dis.subset tf) c t).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast m.beste_le ht) (by positivity))
  apply h.einzel ne bn
  · intro T ht
    obtain ⟨X,rfl⟩ := card_eq_one.mp (mem_powersetCard.mp ht).2
    simp [f,H,masse]
  · have u : rest L 1 f F (H F) ≤ (masse c L (F.biUnion id) : ℚ) / F.card := by
      unfold rest masse
      rw [Nat.cast_sum, div_eq_mul_inv, sum_mul]
      exact sum_le_sum fun t _ => by rw [← div_eq_mul_inv]; exact viele_q dis c t
    apply (add_le_add_left u _).trans
    unfold wert H
    push_cast
    apply le_of_eq
    ring
  · intro r hr rf
    have le (T) (ht : T ∈ F.powersetCard r) :
        ((H T).card : ℚ) ≤ a * (∑ X ∈ T, (X.card:ℚ)) + b := by
      have sub := (mem_powersetCard.mp ht).1
      have eq : (T.biUnion id).card = ∑ X ∈ T, X.card := card_biUnion (t := id) (dis.subset sub)
      have upper := gr _ (schachtel sub)
      simpa only [H, eq, Nat.cast_sum] using upper
    apply (expect_le_expect le).trans
    rw [expect_add_distrib, expect_const (powersetCard_nonempty.mpr rf), ← mul_expect,
      mittel_inhalt _ hr rf]
    have eq : (F.biUnion id).card = ∑ X ∈ F, X.card := card_biUnion (t := id) dis
    rw [eq, Nat.cast_sum]
    apply le_of_eq
    ring

end ZL
