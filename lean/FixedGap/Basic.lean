/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Finset
import Mathlib.Tactic.Linarith

/-! Cubes, colorings, forks and costs (Section 2 of the article), and three auxiliary lemmas. -/

namespace Reduction
open Finset

/-- The Boolean lattice of dimension n. -/
abbrev Cube (n : ℕ) := Finset (Fin n)

/-- Monochromatic induced copy of D₆: bottom l, top u and six incomparable sets between them. -/
def Diamond {n m : ℕ} (c : Cube n → Fin m) : Prop :=
  ∃ (l u : Cube n) (p : Fin 6 → Cube n), c l = c u ∧
    (∀ i, c (p i) = c l) ∧ (∀ i, l ⊂ p i ∧ p i ⊂ u) ∧
    ∀ i j, i ≠ j → ¬ p i ⊆ p j

end Reduction

namespace Envelope
open Finset

/-- At most 5V elements lie in fibers with fewer than six elements if f takes at most V values. -/
theorem thin {α β : Type} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (f : α → β) (V : ℕ) (size : (S.image f).card ≤ V) :
    (S.filter fun a => (S.filter fun b => f b = f a).card < 6).card ≤ V*5 := by
  let T := S.filter fun a => (S.filter fun b => f b = f a).card < 6
  let F := fun y => T.filter fun b => f b = y
  have cap (y) (_ : y ∈ S.image f) : (F y).card ≤ 5 := by
    by_cases h : (F y).Nonempty
    · obtain ⟨a, ha⟩ := h
      obtain ⟨at', eq⟩ := mem_filter.mp ha
      have small := (mem_filter.mp at').2
      have sub : F y ⊆ S.filter fun b => f b = f a := by
        intro b hb
        obtain ⟨bt, eb⟩ := mem_filter.mp hb
        exact mem_filter.mpr ⟨(mem_filter.mp bt).1, eb.trans eq.symm⟩
      exact Nat.le_of_lt_succ (lt_of_le_of_lt (card_le_card sub) small)
    · simp [not_nonempty_iff_eq_empty.mp h]
  have sub : T ⊆ (S.image f).biUnion F := by
    intro a ha
    exact mem_biUnion.mpr ⟨f a, mem_image_of_mem f (mem_filter.mp ha).1,
      mem_filter.mpr ⟨ha,rfl⟩⟩
  exact (card_le_card sub).trans ((card_biUnion_le_card_mul _ F 5 cap).trans
    (Nat.mul_le_mul_right _ size))

/-- Union bound: some x avoids all exceptional sets. -/
theorem sample {α β γ : Type} [DecidableEq α] (S : Finset α)
    (I : Finset β) (P : Finset γ) (bad : β → Finset α) (few : γ → Finset α)
    (ne : 0 < S.card) (edges : 4 * (∑ e ∈ I, (bad e).card) ≤ S.card)
    (vertices : 4 * (∑ j ∈ P, (few j).card) ≤ S.card) :
    ∃ x ∈ S, (∀ e ∈ I, x ∉ bad e) ∧ (∀ j ∈ P, x ∉ few j) := by
  have a : (I.biUnion bad).card ≤ ∑ e ∈ I, (bad e).card := card_biUnion_le
  have b : (P.biUnion few).card ≤ ∑ j ∈ P, (few j).card := card_biUnion_le
  have u := card_union_le (I.biUnion bad) (P.biUnion few)
  have ex : ¬ S ⊆ (I.biUnion bad) ∪ (P.biUnion few) := by
    intro h
    have := card_le_card h
    omega
  obtain ⟨x,hx,out⟩ := not_subset.mp ex
  exact ⟨x,hx,fun e he h => out (mem_union_left _ (mem_biUnion.mpr ⟨e,he,h⟩)),
    fun j hj h => out (mem_union_right _ (mem_biUnion.mpr ⟨j,hj,h⟩))⟩

end Envelope

namespace Stack
open Finset Reduction
variable {n h r : ℕ}

/-- The sets with property H contain an induced D₆ with bottom l and top u. -/
def Ends (H : Cube n → Prop) (l u : Cube n) : Prop :=
  H l ∧ H u ∧ ∃ p : Fin 6 → Cube n, (∀ i, H (p i)) ∧
    (∀ i, l ⊂ p i ∧ p i ⊂ u) ∧ ∀ i j, i ≠ j → ¬ p i ⊆ p j

/-- The color b contains a fork: six pairwise incomparable sets of color b below a set of color b. -/
def ForkAt {m : ℕ} (c : Cube n → Fin m) (b : Fin m) : Prop :=
  ∃ z, c z = b ∧ ∃ x : Fin 6 → Cube n, (∀ i, c (x i) = b ∧ x i ⊂ z) ∧
    ∀ i j, i ≠ j → ¬ x i ⊆ x j

open scoped Classical in
/-- The colors that contain a fork. -/
noncomputable def forks {m : ℕ} (c : Cube n → Fin m) : Finset (Fin m) :=
  univ.filter (ForkAt c)

open scoped Classical in
/-- The colors that occur. -/
noncomputable def used {m : ℕ} (c : Cube n → Fin m) : Finset (Fin m) := univ.filter (fun b => ∃ x, c x = b)

/-- In a D₆-free coloring, the color of a set below an embedded lattice has no fork in it. -/
theorem noBottom {m : ℕ} {c : Cube n → Fin m}
    (free : ∀ b l u, ¬ Ends (fun x => c x = b) l u)
    (f : Cube h → Cube n) (emb : ∀ x y, f x ⊆ f y ↔ x ⊆ y)
    {l : Cube n} (low : ∀ y, l ⊆ f y) :
    ¬ ForkAt (c ∘ f) (c l) := by
  rintro ⟨z,hz,x,hx,anti⟩
  refine free _ l (f z) ⟨rfl,hz,f ∘ x,fun i => (hx i).1,fun i => ?_,?_⟩
  · have ne : ¬ f (x i) ⊆ l := by
      intro sub
      obtain ⟨j,hj⟩ := exists_ne i
      exact anti i j (Ne.symm hj) ((emb _ _).mp (Subset.trans sub (low (x j))))
    exact ⟨⟨low _,ne⟩,⟨(emb _ _).mpr (hx i).2.1,fun s => (hx i).2.2 ((emb _ _).mp s)⟩⟩
  · exact fun i j ij sub => anti i j ij ((emb _ _).mp sub)

end Stack

namespace Cost
open Finset Reduction Stack
variable {n h k : ℕ}

/-- The cost of a coloring: number of colors that occur plus number of forked colors. -/
noncomputable def price (c : Cube n → Fin k) := (used c).card + (forks c).card

/-- Restricting to an embedded lattice preserves D₆-freeness. -/
theorem restrictFree (c : Cube n → Fin k) (free : ¬ Diamond c)
    (f : Cube h → Cube n) (emb : ∀ x y, f x ⊆ f y ↔ x ⊆ y) :
    ¬ Diamond (c ∘ f) := by
  rintro ⟨l,u,p,e,t,r,a⟩
  have strict {x y} (s : x ⊂ y) : f x ⊂ f y :=
    ⟨(emb _ _).mpr s.1, fun q => s.2 ((emb _ _).mp q)⟩
  exact free ⟨f l,f u,f ∘ p,e,t,fun i => ⟨strict (r i).1,strict (r i).2⟩,
    fun i j ij s => a i j ij ((emb _ _).mp s)⟩

/-- If each color in A occurs below the embedded lattice, the cost there is at most 2k − |A|. -/
theorem anchorCost (c : Cube n → Fin k) (free : ¬ Diamond c)
    (f : Cube h → Cube n) (emb : ∀ x y, f x ⊆ f y ↔ x ⊆ y)
    (A : Finset (Fin k)) (low : ∀ b ∈ A, ∃ l, c l = b ∧ ∀ y, l ⊆ f y) :
    price (c ∘ f) + A.card ≤ 2*k := by
  classical
  have clean : ∀ b l u, ¬ Ends (fun x => c x = b) l u := by
    rintro b l u ⟨hl,hu,p,hp,r,a⟩
    exact free ⟨l,u,p,hl.trans hu.symm,fun i => (hp i).trans hl.symm,r,a⟩
  have sep : Disjoint (forks (c ∘ f)) A := by
    refine disjoint_left.mpr ?_
    intro b hb ha
    obtain ⟨l,rfl,below⟩ := low b ha
    exact noBottom clean f emb below (mem_filter.mp hb).2
  have upper (S : Finset (Fin k)) : S.card ≤ k := by
    simpa using card_le_univ S
  have one := upper (used (c ∘ f))
  have two := upper (forks (c ∘ f) ∪ A)
  rw [card_union_of_disjoint sep] at two
  unfold price
  omega

end Cost

namespace CutPrice
open Finset Reduction Stack
variable {d k : ℕ}

open scoped Classical in
/-- L(X): colors that occur, but not on or above X. -/
noncomputable def missing (c : Cube d → Fin k) (X : Cube d) :=
  (used c).filter fun b => ¬ ∃ y, X ⊆ y ∧ c y = b

open scoped Classical in
/-- P(X): forked colors that occur on or below X. -/
noncomputable def paid (c : Cube d → Fin k) (X : Cube d) :=
  (forks c).filter fun b => ∃ y, y ⊆ X ∧ c y = b

/-- loss(X) = |L(X)| + |P(X)|. -/
noncomputable def loss (c : Cube d → Fin k) (X : Cube d) :=
  (missing c X).card + (paid c X).card

theorem memUsed {c : Cube d → Fin k} {b : Fin k} :
    b ∈ used c ↔ ∃ x, c x = b := by simp [used]

/-- The Boolean lattice of dimension d − |X| embeds into the interval above X. -/
theorem upperCopy (X : Cube d) :
    ∃ f : Cube (d-X.card) → Cube d, (∀ x y, f x ⊆ f y ↔ x ⊆ y) ∧ ∀ x, X ⊆ f x := by
  let e : Fin (d-X.card) ≃ ↥(Xᶜ : Cube d) :=
    (equivFinOfCardEq (by simp [card_compl])).symm
  let g := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ Xᶜ))
  refine ⟨fun x => x.map g ∪ X, ?_, fun _ => subset_union_right⟩
  intro x y
  constructor
  · intro h
    apply (map_subset_map (f := g)).mp
    intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hz
    exact (mem_union.mp (h (mem_union_left _ (mem_map.mpr ⟨i,hi,rfl⟩)))).resolve_right
      (mem_compl.mp (e i).property)
  · exact fun sub => union_subset_union (map_subset_map.mpr sub) (Subset.refl X)

/-- Passing to the interval above X saves at least loss(X). -/
theorem upperPrice (c : Cube d → Fin k) (free : ¬ Diamond c) (X : Cube d)
    {n : ℕ} (f : Cube n → Cube d) (emb : ∀ x y, f x ⊆ f y ↔ x ⊆ y)
    (above : ∀ x, X ⊆ f x) :
    Cost.price (c ∘ f) + loss c X ≤ Cost.price c := by
  classical
  have clean : ∀ b l u, ¬ Ends (fun x => c x = b) l u := by
    rintro b l u ⟨hl,hu,p,hp,r,a⟩
    exact free ⟨l,u,p,hl.trans hu.symm,fun i => (hp i).trans hl.symm,r,a⟩
  have um : missing c X ⊆ used c := filter_subset _ _
  have fm : paid c X ⊆ forks c := filter_subset _ _
  have one : used (c ∘ f) ⊆ used c \ missing c X := by
    intro b hb
    obtain ⟨x,hx⟩ := memUsed.mp hb
    refine mem_sdiff.mpr ⟨memUsed.mpr ⟨f x,hx⟩,fun h => ?_⟩
    exact (mem_filter.mp h).2 ⟨f x,above x,hx⟩
  have two : forks (c ∘ f) ⊆ forks c \ paid c X := by
    intro b hb
    apply mem_sdiff.mpr
    constructor
    · obtain ⟨_,z,hz,x,hx,anti⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨mem_univ _,f z,hz,f ∘ x,fun i => ⟨(hx i).1,
        (emb _ _).mpr (hx i).2.1,fun rev => (hx i).2.2 ((emb _ _).mp rev)⟩,
        fun i j ij sub => anti i j ij ((emb _ _).mp sub)⟩
    · intro h
      obtain ⟨_,l,sub,rfl⟩ := mem_filter.mp h
      exact noBottom clean f emb (fun y => sub.trans (above y)) (mem_filter.mp hb).2
  have hu := card_le_card one
  have hf := card_le_card two
  rw [card_sdiff_of_subset um] at hu
  rw [card_sdiff_of_subset fm] at hf
  have := card_le_card um
  have := card_le_card fm
  unfold Cost.price loss
  omega

end CutPrice

namespace Repaint
open Finset Reduction
variable {N k n : ℕ}

/-- Five incomparable sets above l and inside u need |u| ≥ |l| + 4. -/
theorem width {ι : Type} [Fintype ι] {l u : Cube N} {p : ι → Cube N}
    (many : 5 ≤ Fintype.card ι)
    (mid : ∀ i, l ⊂ p i ∧ p i ⊆ u) (anti : ∀ i j, i ≠ j → ¬ p i ⊆ p j) :
    l.card + 4 ≤ u.card := by
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
  obtain ⟨z,hz,h0⟩ := exists_of_ssubset (mid i₀).1
  have zu := (mid i₀).2 hz
  have sub : l ⊆ u.erase z := by
    intro x hx
    exact mem_erase.mpr ⟨by rintro rfl; exact h0 hx, (mid i₀).2 ((mid i₀).1.1 hx)⟩
  let f (i : ι) : ↥(Icc l (u.erase z)) :=
    ⟨(p i).erase z, mem_Icc.mpr ⟨fun x hx =>
      mem_erase.mpr ⟨by rintro rfl; exact h0 hx, (mid i).1.1 hx⟩,
      erase_subset_erase _ (mid i).2⟩⟩
  have inj : Function.Injective f := by
    intro i j eq
    have same : (p i).erase z = (p j).erase z := congrArg Subtype.val eq
    by_contra ne
    by_cases h : z ∈ p j
    · apply anti i j ne
      intro x hx
      by_cases xz : x = z
      · exact xz.symm ▸ h
      · exact (mem_erase.mp (same ▸ mem_erase.mpr ⟨xz,hx⟩ : x ∈ (p j).erase z)).2
    · apply anti j i (Ne.symm ne)
      rw [← erase_eq_of_notMem h, ← same]
      exact erase_subset _ _
  have bound := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe,card_Icc_finset sub,card_erase_of_mem zu] at bound
  by_contra! h
  have small := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show u.card-1-l.card ≤ 2 by omega)
  omega

end Repaint
