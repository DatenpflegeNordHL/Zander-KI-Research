/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import FixedGap.Ramsey

open Finset
namespace ZL

def vor (R : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => R (vor R k) + 1

/-- `s`-sets, `L` colours, `N` homogeneous points. -/
def ram (L : ℕ) : ℕ → ℕ → ℕ
  | 0 => id
  | s + 1 => fun N => vor (ram L s) (L * N)

def Reicht (L s : ℕ) (R : ℕ → ℕ) : Prop :=
  ∀ N (α : Type) [DecidableEq α] (V : Finset α), R N ≤ V.card →
    ∀ f : Finset α → Fin L, ∃ S ⊆ V, S.card = N ∧ ∃ a, ∀ e ⊆ S, e.card = s → f e = a

theorem vorhomogen {L s : ℕ} {R : ℕ → ℕ} (hs : Reicht L s R) (k : ℕ) :
    ∀ (α : Type) [DecidableEq α] (V : Finset α), vor R k ≤ V.card →
      ∀ f : Finset α → Fin L, ∃ T ⊆ V, T.card = k ∧ ∃ g : α → Fin L,
        ∀ e ⊆ T, e.card = s + 1 → ∃ x ∈ e, f e = g x := by
  induction k with
  | zero =>
    refine fun α _ V _ f => ⟨∅, empty_subset _, rfl, fun _ => f ∅, fun e he hc => ?_⟩
    rw [subset_empty.mp he, card_empty] at hc
    omega
  | succ k h₁ =>
    intro α _ V hV f
    rw [vor] at hV
    have h₂ := hs (vor R k)
    obtain ⟨x, hx⟩ : V.Nonempty := card_pos.mp (by omega)
    obtain ⟨R, hRV, hR, a, ha⟩ := h₂ α (V.erase x) (by rw [card_erase_of_mem hx]; omega)
      (fun e => f (insert x e))
    obtain ⟨T, hTR, hT, g, hg⟩ := h₁ α R hR.ge f
    have hxT : x ∉ T := fun h => notMem_erase x V (hRV (hTR h))
    refine ⟨insert x T, insert_subset hx fun y hy => mem_of_mem_erase (hRV (hTR hy)),
      by rw [card_insert_of_notMem hxT, hT], Function.update g x a, fun e he hc => ?_⟩
    by_cases hxe : x ∈ e
    · refine ⟨x, hxe, ?_⟩
      have h := ha (e.erase x) ((subset_insert_iff.mp he).trans hTR)
        (by rw [card_erase_of_mem hxe]; omega)
      rw [Function.update_self]
      simpa only [insert_erase hxe] using h
    · obtain ⟨y, hy, hfy⟩ := hg e ((subset_insert_iff_of_notMem hxe).mp he) hc
      refine ⟨y, hy, ?_⟩
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hy hxe), hfy]

theorem ram_reicht (L s : ℕ) : Reicht L s (ram L s) := by
  induction s with
  | zero =>
    intro N α _ V hV f
    obtain ⟨S, hS, hc⟩ := exists_subset_card_eq hV
    exact ⟨S, hS, hc, f ∅, fun e _ he => by rw [card_eq_zero.mp he]⟩
  | succ s ih =>
    intro N α _ V hV f
    rw [ram] at hV
    obtain ⟨T, hTV, hT, g, hg⟩ := vorhomogen ih (L * N) α V hV f

    obtain ⟨a, -, ha⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
      (s := T) (t := univ) (f := g) (n := N) (fun _ _ => mem_univ _) ⟨f ∅, mem_univ _⟩
      (by rw [card_univ, Fintype.card_fin, hT])
    obtain ⟨S, hS, hc⟩ := exists_subset_card_eq ha
    refine ⟨S, fun x hx => hTV (mem_filter.mp (hS hx)).1, hc, a, fun e he hce => ?_⟩
    obtain ⟨x, hx, hfx⟩ := hg e (fun x hx => (mem_filter.mp (hS (he hx))).1) hce
    rw [hfx, (mem_filter.mp (hS (he hx))).2]

theorem homogen (s L N : ℕ) : ∀ n, ram L s N ≤ n → ∀ f : Finset (Fin n) → Fin L,
    ∃ S : Finset (Fin n), S.card = N ∧ ∃ a, ∀ e ⊆ S, e.card = s → f e = a := by
  intro n hn f
  obtain ⟨S, -, h⟩ := ram_reicht L s N (Fin n) univ (by rwa [card_univ, Fintype.card_fin]) f
  exact ⟨S, h⟩

end ZL
