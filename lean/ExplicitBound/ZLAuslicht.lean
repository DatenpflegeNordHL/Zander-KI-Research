/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLBlockMittel

open Finset
namespace ZL
variable {d k B j K : ℕ} {c : Finset (Fin d) → Fin k} {P L : Finset (Fin k)}
  {M U V X : Finset (Fin d)} {a b : ℚ}

def Karg (K : ℕ) (c : Finset (Fin d) → Fin k) (L : Finset (Fin k))
    (U : Finset (Fin d)) : Prop :=
  ∀ X ⊆ U, 18 ≤ X.card → masse c L X ≤ K * X.card

theorem Karg.teil (h : Karg K c L U) (xu : X ⊆ U) : Karg K c L X :=
  fun _ vx => h _ (vx.trans xu)

namespace Minimal
variable (m : Minimal B c P L)
include m

theorem wert_le (X : Finset (Fin d)) : wert c L X ≤ 5 * L.card := by
  have h : masse c L X ≤ (L \ tot c L X).card * 5 := by
    simpa [masse] using sum_le_sum (s := L \ tot c L X) (fun b hb => m.beste_le hb)
  have := card_sdiff_add_card_eq_card (show tot c L X ⊆ L from sdiff_subset)
  unfold wert
  omega

theorem wert_mono (xm : X ⊆ M) : wert c L X ≤ wert c L M := by
  have h := m.teilwert xm
  refine h.trans (Nat.add_le_add_right (sum_le_sum fun t _ => ?_) _)
  have v := gemeinsam (c := c) (b := t) (disjoint_empty_right X) xm (empty_subset _)
  omega

theorem blockkosten {F : Finset (Finset (Fin d))} (hj : 4 ≤ j)
    (dis : (F : Set (Finset (Fin d))).PairwiseDisjoint id)
    (vf : F.biUnion id = V) (vm : V ⊆ M) (mj : M.card ≤ 18*2^j)
    (reich : ∀ X ∈ F, 18 ≤ X.card ∧ K * X.card < masse c L X)
    (an : 0 ≤ a) (bn : 0 ≤ b) (gr : ∀ X ⊆ M, ((tot c L X).card:ℚ) ≤ a * X.card + b) :
    ((K:ℚ)-5*a*(3/5+7/10*j)-5*b/18) * V.card ≤ wert c L M := by
  subst V
  by_cases ne : F.Nonempty
  · have eq : (F.biUnion id).card = ∑ X ∈ F, X.card := card_biUnion (t := id) dis
    have count : 18*F.card ≤ (F.biUnion id).card := by
      rw [eq, Nat.mul_comm]
      simpa using sum_le_sum (s := F) (fun X h => (reich X h).1)
    have cost : K*(F.biUnion id).card ≤ ∑ X ∈ F, masse c L X := by
      rw [eq, mul_sum]
      exact sum_le_sum (fun X h => (reich X h).2.le)
    have size := card_le_card vm
    have lj : F.card-1 ≤ 2^j := by omega
    have h := m.blockmittel dis ne bn (fun X hx => gr X (hx.trans vm))
    have s := mul_le_mul_of_nonneg_left (harm_schranke hj lj)
      (show 0 ≤ 5*(a * (F.biUnion id).card) by positivity)
    have t : 18 * (F.card:ℚ) ≤ (F.biUnion id).card := by exact_mod_cast count
    have u : (K:ℚ)*(F.biUnion id).card ≤ ∑ X ∈ F, (masse c L X : ℚ) := by exact_mod_cast cost
    have w : (wert c L (F.biUnion id):ℚ) ≤ wert c L M := by exact_mod_cast m.wert_mono vm
    linarith only [u,h,w,s,mul_le_mul_of_nonneg_left t bn]
  · simp [not_nonempty_iff_eq_empty.mp ne]

theorem auslicht (K : ℕ) (hj : 4 ≤ j) (mj : M.card ≤ 18*2^j)
    (an : 0 ≤ a) (bn : 0 ≤ b) (gr : ∀ X ⊆ M, ((tot c L X).card:ℚ) ≤ a * X.card + b) :
    ∃ U ⊆ M, Karg K c L U ∧
      ((K:ℚ)-5*a*(3/5+7/10*j)-5*b/18) * (M.card-(U.card:ℚ)) ≤ wert c L M := by
  classical
  let teuer (X : Finset (Fin d)) := 18 ≤ X.card ∧ K * X.card < masse c L X
  let pool := M.powerset.filter teuer
  let gut (G : Finset (Finset (Fin d))) := (G : Set (Finset (Fin d))).PairwiseDisjoint id
  have ne : (pool.powerset.filter gut).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [gut]⟩⟩
  obtain ⟨G, hg, maximal⟩ := exists_max_image _ card ne
  obtain ⟨pg, dis⟩ := mem_filter.mp hg
  have gp := mem_powerset.mp pg
  have reich (X) (h : X ∈ G) := (mem_filter.mp (gp h)).2
  let V := G.biUnion id
  have vm : V ⊆ M := by
    intro x hx
    obtain ⟨X, h, hh⟩ := mem_biUnion.mp hx
    exact mem_powerset.mp (mem_filter.mp (gp h)).1 hh
  refine ⟨M \ V, sdiff_subset, ?_, ?_⟩
  · intro X hx size
    by_contra! h
    have dx : Disjoint X V := disjoint_left.mpr fun _ x => (mem_sdiff.mp (hx x)).2
    have dg : ∀ Y ∈ G, Disjoint X Y := (disjoint_biUnion_right _ _ _).mp dx
    have absent : X ∉ G := fun h' => (show X.card ≠ 0 by omega)
      (card_eq_zero.mpr (disjoint_self.mp (dg X h')))
    have sub : insert X G ⊆ pool := insert_subset
      (mem_filter.mpr ⟨mem_powerset.mpr (hx.trans sdiff_subset), size,h⟩) gp
    have more := maximal (insert X G) (mem_filter.mpr ⟨mem_powerset.mpr sub, by
      unfold gut
      rw [coe_insert]
      exact Set.PairwiseDisjoint.insert dis (fun Y y _ => dg Y y)⟩)
    rw [card_insert_of_notMem absent] at more
    omega
  · rw [card_sdiff_of_subset vm, Nat.cast_sub (card_le_card vm), sub_sub_cancel]
    exact m.blockkosten hj dis rfl vm mj reich an bn gr

end Minimal
end ZL
