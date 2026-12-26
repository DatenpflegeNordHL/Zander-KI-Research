/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import FixedGap.Extremal
import FixedGap.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Analysis.SpecificLimits.Basic

/-! Lower bound, choice of the extremal interval (Section 2) and the resulting upper bound. -/

open Finset Reduction Stack
namespace Abstand

/-- Monochromatic induced diamond with j pairwise incomparable sets between bottom and top. -/
def Raute (j : ℕ) {n m : ℕ} (c : Cube n → Fin m) : Prop :=
  ∃ (l u : Cube n) (p : Fin j → Cube n), c l = c u ∧
    (∀ i, c (p i) = c l) ∧ (∀ i, l ⊂ p i ∧ p i ⊂ u) ∧
    ∀ i j, i ≠ j → ¬ p i ⊆ p j

/-- Rₖ(Dⱼ): the least dimension in which every coloring with k colors contains a
monochromatic induced Dⱼ. -/
noncomputable def R (j k : ℕ) : ℕ := sInf {n | ∀ c : Cube n → Fin k, Raute j c}

theorem raute_sechs {n m : ℕ} (c : Cube n → Fin m) : Raute 6 c ↔ Diamond c := Iff.rfl

theorem raute_mono {i j n m : ℕ} (h : i ≤ j) {c : Cube n → Fin m} : Raute j c → Raute i c := by
  rintro ⟨l, u, p, e, q, s, a⟩
  exact ⟨l, u, p ∘ Fin.castLE h, e, fun x => q _, fun x => s _,
    fun x y xy => a _ _ fun g => xy (Fin.castLE_injective h g)⟩

/-- Lower bound from blocks of four levels: the color is the rank divided by four. -/
theorem untergrenze {j k n : ℕ} (hj : 5 ≤ j) (hn : ∀ c : Cube n → Fin k, Raute j c) :
    4 * k ≤ n := by
  by_contra lt
  obtain ⟨l, u, p, e, _, s, a⟩ := hn fun x => ⟨x.card / 4, by
    have := card_le_univ x
    rw [Fintype.card_fin] at this
    omega⟩
  have := Repaint.width (p := p) (by simpa using hj) (fun i => ⟨(s i).1, (s i).2.1⟩) a
  have h : l.card / 4 = u.card / 4 := congrArg Fin.val e
  omega

/-- Section 2: if all extremal colorings have dimension below B, then every D₆-free coloring
has dimension at most 2 · cost + B. -/
theorem abstieg (B : ℕ) (small : ∀ r k (c : Cube r → Fin k), Extremal c → r < B) :
    ∀ d k (c : Cube d → Fin k), ¬ Diamond c → d ≤ 2 * Cost.price c + B := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro k c free
    by_cases ex : Extremal c
    · have := small d k c ex
      omega
    have : ∃ A : Cube d, A.Nonempty ∧ A.card ≤ 2 * CutPrice.loss c A := by
      by_contra no
      push Not at no
      exact ex ⟨free, no⟩
    obtain ⟨A, ne, big⟩ := this
    obtain ⟨f, emb, above⟩ := CutPrice.upperCopy A
    have pos := card_pos.mpr ne
    have le : A.card ≤ d := by simpa using card_le_univ A
    have one := ih (d - A.card) (by omega) k (c ∘ f) (Cost.restrictFree c free f emb)
    have two := CutPrice.upperPrice c free A f emb above
    omega

/-- A D₆-free coloring with k colors costs at most 2k − 1, since the color of the empty set has
no fork. -/
theorem preis {d k : ℕ} (c : Cube d → Fin k) (free : ¬ Diamond c) : Cost.price c + 1 ≤ 2 * k := by
  have := Cost.anchorCost c free id (fun _ _ => Iff.rfl) {c ∅}
    (fun b hb => ⟨∅, (mem_singleton.mp hb).symm, fun _ => empty_subset _⟩)
  simpa using this

theorem obergrenze (gross : ∃ B, ∀ r k (c : Cube r → Fin k), Extremal c → r < B) :
    ∃ B, ∀ k n, 4 * k + B ≤ n → ∀ c : Cube n → Fin k, Raute 6 c := by
  obtain ⟨B, h⟩ := gross
  refine ⟨B, fun k n hn c => ?_⟩
  by_contra free
  have one := abstieg B h n k c free
  have two := preis c free
  omega

/-- The theorem, assuming that extremal colorings have bounded dimension. -/
theorem abstand_aus (gross : ∃ B, ∀ r k (c : Cube r → Fin k), Extremal c → r < B) :
    ∃ B, ∀ k, 1 ≤ k → 4 * k ≤ R 5 k ∧ R 5 k ≤ R 6 k ∧ R 6 k ≤ 4 * k + B := by
  obtain ⟨B, h⟩ := obergrenze gross
  refine ⟨B, fun k _ => ?_⟩
  have six : 4 * k + B ∈ {n | ∀ c : Cube n → Fin k, Raute 6 c} := h k _ le_rfl
  have five : R 6 k ∈ {n | ∀ c : Cube n → Fin k, Raute 5 c} :=
    fun c => raute_mono (by decide) (Nat.sInf_mem ⟨_, six⟩ c)
  exact ⟨untergrenze (by decide) (Nat.sInf_mem ⟨_, five⟩), Nat.sInf_le five, Nat.sInf_le six⟩

theorem grenzwert {f : ℕ → ℕ} {B : ℕ} (h : ∀ k, 1 ≤ k → 4 * k ≤ f k ∧ f k ≤ 4 * k + B) :
    Filter.Tendsto (fun k => (f k : ℝ) / k) Filter.atTop (nhds 4) := by
  have up : Filter.Tendsto (fun k : ℕ => (4 : ℝ) + B / k) Filter.atTop (nhds 4) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (B : ℝ)).const_add 4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have : (0 : ℝ) < k := by exact_mod_cast hk
    rw [le_div_iff₀ this]
    exact_mod_cast (h k hk).1
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have : (0 : ℝ) < k := by exact_mod_cast hk
    rw [div_le_iff₀ this, add_mul, div_mul_cancel₀ _ this.ne']
    exact_mod_cast (h k hk).2

end Abstand
