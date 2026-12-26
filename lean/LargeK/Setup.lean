/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import FixedGap.Proof

/-! Statement of the theorem for large k and the bookkeeping used in its proof. -/

open Finset Reduction Stack
namespace Gross
variable {n k : ℕ}

/-- A state over X: F is the set of new colors, A the set of old colors. Every color that occurs
on a superset of X is new or old, and every old color occurs on a proper subset of X. -/
structure Stand (c : Cube n → Fin k) (X : Cube n) (F A : Finset (Fin k)) : Prop where
  fremd : Disjoint F A
  alle : ∀ Y, X ⊆ Y → c Y ∈ F ∪ A
  zeuge : ∀ b ∈ A, ∃ Z, Z ⊂ X ∧ c Z = b

/-- Twice the price 4f + (5/2)a + 2δ. -/
def preis5 (c : Cube n → Fin k) (X : Cube n) (F A : Finset (Fin k)) : ℕ :=
  8 * F.card + 5 * A.card + if c X ∈ A then 4 else 0

/-- Twice the price 4f + 2a + 2δ. -/
def preis4 (c : Cube n → Fin k) (X : Cube n) (F A : Finset (Fin k)) : ℕ :=
  8 * F.card + 4 * A.card + if c X ∈ A then 4 else 0

/-- W is a row over X: the color of X ∪ I for I ⊆ W depends only on the size of I. -/
def Reihe (c : Cube n → Fin k) (X W : Cube n) : Prop :=
  ∀ I J, I ⊆ W → J ⊆ W → I.card = J.card → c (X ∪ I) = c (X ∪ J)

/-- Part 1: a paid step at price 5/2 on a row with 2048 points. -/
def SchrittHalb : Prop :=
  ∀ (n k : ℕ) (c : Cube n → Fin k) (X W : Cube n) (F A : Finset (Fin k)),
    ¬ Diamond c → Stand c X F A → Disjoint X W → W.card = 2048 → Reihe c X W →
    ∃ X' F' A', X ⊂ X' ∧ X' ⊆ X ∪ W ∧ Stand c X' F' A' ∧
      preis5 c X' F' A' + 2 * X'.card ≤ preis5 c X F A + 2 * X.card

/-- Part 2: a paid step at price 2 that adds a prescribed point h, given two rows. -/
def SchrittZwei : Prop :=
  ∀ (n k : ℕ) (c : Cube n → Fin k) (X W : Cube n) (h : Fin n) (F A : Finset (Fin k)),
    ¬ Diamond c → Stand c X F A → Disjoint X W → h ∉ X → h ∉ W → W.card = 120 →
    Reihe c X W → Reihe c (insert h X) W →
    ∃ X' F' A', insert h X ⊆ X' ∧ X' ⊆ insert h (X ∪ W) ∧ Stand c X' F' A' ∧
      A'.card ≤ A.card + 121 ∧
      preis4 c X' F' A' + 2 * X'.card ≤ preis4 c X F A + 2 * X.card

/-- Part 3: the last step, when all remaining points form a row. -/
def Abschluss : Prop :=
  ∀ (n k : ℕ) (c : Cube n → Fin k) (X : Cube n) (F A : Finset (Fin k)),
    ¬ Diamond c → Stand c X F A → Reihe c X Xᶜ →
    2 * (n + 1) ≤ preis4 c X F A + 2 * X.card

/-- Part 4: selection. For two colorings, every sufficiently large set V contains b points S such
that on each level from 1 to r either all subsets of S have the same color, or i−1 fixed points
have extensions of pairwise different colors. The number of colors plays no role. -/
def Auslese : Prop :=
  ∀ r b : ℕ, r + 1 ≤ b → ∃ L, ∀ (n : ℕ) (β : Type) (g₁ g₂ : Cube n → β) (V : Cube n), L ≤ V.card →
    ∃ S ⊆ V, S.card = b ∧ ∀ g, (g = g₁ ∨ g = g₂) → ∀ i, 1 ≤ i → i ≤ r →
      (∀ I J, I ⊆ S → J ⊆ S → I.card = i → J.card = i → g I = g J) ∨
      ∃ T ⊆ S, T.card = i - 1 ∧
        ∀ x ∈ S \ T, ∀ y ∈ S \ T, g (insert x T) = g (insert y T) → x = y

/-- The goal. -/
def Ziel : Prop := ∃ K, ∀ k, K ≤ k → Abstand.R 5 k = 4 * k ∧ Abstand.R 6 k = 4 * k

/-- For every D₆-free coloring, the dimension minus twice the cost is bounded by a constant. -/
theorem ueberschuss_beschraenkt :
    ∃ B, ∀ d k (c : Cube d → Fin k), ¬ Diamond c → d < B + 2 * Cost.price c := by
  obtain ⟨B, h⟩ := Abstand.beschraenkt
  refine ⟨B + 1, fun d k c free => ?_⟩
  have := Abstand.abstieg B h d k c free
  omega

/-- Over a state a new color costs at most two units and an old color at most one. -/
theorem kosten_oben {c : Cube n → Fin k} (free : ¬ Diamond c) {X : Cube n} {F A : Finset (Fin k)}
    (s : Stand c X F A) {d : ℕ} (f : Cube d → Cube n) (emb : ∀ x y, f x ⊆ f y ↔ x ⊆ y)
    (above : ∀ x, X ⊆ f x) : Cost.price (c ∘ f) ≤ 2 * F.card + A.card := by
  classical
  have one : used (c ∘ f) ⊆ F ∪ A := by
    intro b hb
    obtain ⟨x, hx⟩ := CutPrice.memUsed.mp hb
    exact hx ▸ s.alle _ (above x)
  have two : forks (c ∘ f) ⊆ F := by
    intro b hb
    obtain ⟨-, z, hz, x, hx, anti⟩ := mem_filter.mp hb
    have hz' : c (f z) = b := hz
    refine (mem_union.mp (hz' ▸ s.alle _ (above z))).resolve_right fun hA => ?_
    obtain ⟨Z, hZ, hc⟩ := s.zeuge b hA
    exact free ⟨Z, f z, f ∘ x, hc.trans hz.symm, fun i => (hx i).1.trans hc.symm,
      fun i => ⟨hZ.trans_subset (above _), (emb _ _).mpr (hx i).2.1,
        fun rev => (hx i).2.2 ((emb _ _).mp rev)⟩,
      fun i j ij sub => anti i j ij ((emb _ _).mp sub)⟩
  have hu := (card_le_card one).trans (card_union_le _ _)
  have hf := card_le_card two
  unfold Cost.price
  omega

/-- During the first phase the number of old colors stays bounded. -/
theorem wenige_alte : ∃ B, ∀ n k (c : Cube n → Fin k) (X : Cube n) (F A : Finset (Fin k)),
    ¬ Diamond c → Stand c X F A → preis5 c X F A + 2 * X.card ≤ 2 * n → A.card ≤ 2 * B := by
  obtain ⟨B, h⟩ := ueberschuss_beschraenkt
  refine ⟨B, fun n k c X F A free s hp => ?_⟩
  obtain ⟨f, emb, above⟩ := CutPrice.upperCopy X
  have h1 := h _ _ _ (Cost.restrictFree c free f emb)
  have h2 := kosten_oben free s f emb above
  have h3 := card_le_univ X
  rw [Fintype.card_fin] at h3
  unfold preis5 at hp
  split_ifs at hp <;> omega

end Gross
