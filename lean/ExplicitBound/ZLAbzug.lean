/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLMittel
import Mathlib.Data.Finset.Max

open Finset
open scoped BigOperators
namespace ZL
variable {α β : Type*} [DecidableEq β] {W : Finset α} {L : Finset β}
  {H : Finset α → Finset β} {r s q : ℕ} {f : Finset α → β → ℚ} {w : ℕ → ℚ}

def ausfall (H : Finset α → Finset β) (s : ℕ) (X : Finset α) : ℚ :=
  ((H X).card - s : ℕ)

def rest (L : Finset β) (r : ℕ) (f : Finset α → β → ℚ) (X : Finset α) (D : Finset β) : ℚ :=
  ∑ b ∈ L \ D, 𝔼 T ∈ X.powersetCard r, f T b

def erlaubt (L : Finset β) (H : Finset α → Finset β) (s : ℕ)
    (X : Finset α) (D : Finset β) : Prop :=
  H X ⊆ D ∧ D ⊆ L ∧ D.card ≤ max s (H X).card

structure Abzug (W : Finset α) (L : Finset β) (H : Finset α → Finset β)
    (r : ℕ) (f : Finset α → β → ℚ) (w : ℕ → ℚ) : Prop where
  sub : ∀ X, H X ⊆ L
  mono : ∀ {X Y}, r ≤ X.card → X ⊆ Y → Y ⊆ W → H X ⊆ H Y
  pos : ∀ q, r ≤ q → q ≤ W.card → 0 ≤ w q
  last : ∀ X, X ⊆ W → r ≤ X.card → ∀ b ∈ L \ H X,
    (𝔼 T ∈ X.powersetCard r, f T b) ≤ w X.card

namespace Abzug
variable (a : Abzug W L H r f w)
include a

theorem wahl (s : ℕ) : ∃ D : Finset α → Finset β, ∀ X, erlaubt L H s X (D X) ∧
    ∀ D', erlaubt L H s X D' → rest L r f X (D X) ≤ rest L r f X D' := by
  classical
  have ex (X : Finset α) : ∃ d, erlaubt L H s X d ∧
      ∀ D', erlaubt L H s X D' → rest L r f X d ≤ rest L r f X D' := by
    have ne : (L.powerset.filter (erlaubt L H s X)).Nonempty :=
      ⟨H X, mem_filter.mpr ⟨mem_powerset.mpr (a.sub X), Subset.rfl, a.sub X, le_max_right _ _⟩⟩
    obtain ⟨d, hd, min⟩ := exists_min_image _ (rest L r f X) ne
    exact ⟨d, (mem_filter.mp hd).2, fun d' h => min d' (mem_filter.mpr ⟨mem_powerset.mpr h.2.1,h⟩)⟩
  exact Classical.axiomOfChoice ex

theorem klein {X Y : Finset α} {D E : Finset β} (rx : r ≤ X.card)
    (xy : X ⊆ Y) (yw : Y ⊆ W) (ed : erlaubt L H s Y D)
    (best : ∀ D', erlaubt L H s X D' → rest L r f X E ≤ rest L r f X D') :
    rest L r f X E ≤ rest L r f X D + w X.card * (ausfall H s Y - ausfall H s X) := by
  have h := a.mono rx xy yw
  have hd := h.trans ed.1
  obtain ⟨D', xd, dd, size⟩ := exists_subsuperset_card_eq hd
    (le_min (card_le_card hd) (le_max_right s _)) (min_le_left _ _)
  have dl := dd.trans ed.2.1
  refine (best D' ⟨xd, dl, size.le.trans (min_le_right _ _)⟩).trans ?_
  have sub : L \ D ⊆ L \ D' := sdiff_subset_sdiff (Subset.refl _) dd
  have bound : (((L \ D') \ (L \ D)).card : ℚ) ≤ ausfall H s Y - ausfall H s X := by
    rw [card_sdiff_of_subset sub, card_sdiff_of_subset dl, card_sdiff_of_subset ed.2.1,
      le_sub_iff_add_le]
    unfold ausfall
    have := card_le_card h
    have := ed.2.2
    have := card_le_card ed.2.1
    norm_cast
    omega
  unfold rest
  rw [← sum_sdiff sub, add_comm, add_le_add_iff_left]
  refine (sum_le_sum (g := fun _ => w X.card) ?_).trans ?_
  · intro b hb
    have h' := mem_sdiff.mp (mem_sdiff.mp hb).1
    exact a.last X (xy.trans yw) rx b (mem_sdiff.mpr ⟨h'.1, fun bh => h'.2 (xd bh)⟩)
  · rw [sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left bound (a.pos _ rx (card_le_card (xy.trans yw)))

variable [DecidableEq α]

theorem schritt {D : Finset α → Finset β} (gut : ∀ X, erlaubt L H s X (D X) ∧
    ∀ D', erlaubt L H s X D' → rest L r f X (D X) ≤ rest L r f X D')
    (rq : r ≤ q) (qw : q < W.card) :
    (𝔼 X ∈ W.powersetCard q, rest L r f X (D X)) +
    w q * (𝔼 X ∈ W.powersetCard q, ausfall H s X) ≤
    (𝔼 Y ∈ W.powersetCard (q+1), rest L r f Y (D Y)) +
    w q * (𝔼 Y ∈ W.powersetCard (q+1), ausfall H s Y) := by
  let preis (X : Finset α) := rest L r f X (D X) + w q * ausfall H s X
  rw [mul_expect, mul_expect, ← expect_add_distrib, ← expect_add_distrib,
    ← mittel_mittel (Nat.le_succ q) qw preis]
  apply expect_le_expect
  intro Y hy
  obtain ⟨yw, eq⟩ := mem_powersetCard.mp hy
  have qy : q ≤ Y.card := by omega
  have eq' : (𝔼 X ∈ Y.powersetCard q, rest L r f X (D Y)) = rest L r f Y (D Y) := by
    unfold rest
    rw [expect_sum_comm]
    exact sum_congr rfl fun b _ => mittel_mittel rq qy (fun T => f T b)
  calc
    _ ≤ 𝔼 X ∈ Y.powersetCard q, (rest L r f X (D Y) + w q * ausfall H s Y) := by
      apply expect_le_expect
      intro X hx
      obtain ⟨xy, e⟩ := mem_powersetCard.mp hx
      have h := a.klein (by omega : r ≤ X.card) xy yw (gut Y).1 (gut X).2
      rw [e, mul_sub] at h
      unfold preis
      linarith
    _ = _ := by rw [expect_add_distrib, eq', expect_const (powersetCard_nonempty.mpr qy)]

theorem summe {g : Finset α → ℚ} {A : ℕ → ℚ} (rw' : r ≤ W.card)
    (basis : ∀ T ∈ W.powersetCard r, ∀ D, erlaubt L H s T D → g T ≤ ∑ b ∈ L \ D, f T b)
    (ende : rest L r f W (H W) + w W.card * ausfall H s W ≤ A W.card)
    (ab : ∀ q, r ≤ q → q < W.card →
      A (q+1) + (w q - w (q+1)) * (𝔼 Y ∈ W.powersetCard (q+1), ausfall H s Y) ≤ A q) :
    (𝔼 T ∈ W.powersetCard r, g T) ≤ A r := by
  obtain ⟨D, gut⟩ := a.wahl s
  have h (q : ℕ) (rq : r ≤ q) (qw : q ≤ W.card) :
      (𝔼 X ∈ W.powersetCard q, rest L r f X (D X)) +
      w q * (𝔼 X ∈ W.powersetCard q, ausfall H s X) ≤ A q := by
    induction qw using Nat.decreasingInduction with
    | self =>
      rw [powersetCard_self, expect_singleton, expect_singleton]
      exact (add_le_add_left ((gut W).2 (H W) ⟨Subset.rfl, a.sub W, le_max_right _ _⟩) _).trans ende
    | of_succ q lt ih =>
      apply (a.schritt gut rq lt).trans
      have cost := ab q rq lt
      rw [sub_mul] at cost
      linarith only [cost, ih (by omega)]
  apply le_trans _ (h r le_rfl rw')
  apply le_add_of_le_of_nonneg _ (mul_nonneg (a.pos r le_rfl rw')
    (expect_nonneg fun X _ => by unfold ausfall; positivity))
  apply expect_le_expect
  intro T ht
  have eq := (mem_powersetCard.mp ht).2
  unfold rest
  conv_rhs => rw [← eq, powersetCard_self]
  simp only [expect_singleton]
  exact basis T ht (D T) (gut T).1

end Abzug
end ZL
