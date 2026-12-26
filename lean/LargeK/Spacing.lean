/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import LargeK.Setup

/-! The spacing rule in one row. Both ends may lie outside the row, which allows an old witness
below or a further set above. -/

open Finset Reduction
namespace Gross.B
variable {n k : ℕ} {c : Cube n → Fin k} {X W T I : Cube n}

noncomputable def teil (W : Cube n) (i : ℕ) : Cube n :=
  if h : i ≤ W.card then (exists_subset_card_eq h).choose else ∅

theorem teil_spec {i : ℕ} (h : i ≤ W.card) :
    teil W i ⊆ W ∧ (teil W i).card = i := by
  rw [teil, dite_eq_left h]
  exact (exists_subset_card_eq h).choose_spec

noncomputable def farbe (c : Cube n → Fin k) (X W : Cube n) (i : ℕ) :=
  c (X ∪ teil W i)

theorem rang (r : Reihe c X W) (h : I ⊆ W) {i : ℕ} (hi : I.card = i) :
    c (X ∪ I) = farbe c X W i := by
  obtain ⟨sub, sz⟩ := teil_spec (hi ▸ card_le_card h : i ≤ W.card)
  exact r _ _ h sub (hi.trans sz.symm)

theorem null (r : Reihe c X W) : farbe c X W 0 = c X := by
  simpa using (rang r (empty_subset W) rfl).symm

/-- In the interior only the immediate neighbors of the two ends remain possible.
From distance six on, these are excluded too. -/
def Eng (a i b : ℕ) : Prop :=
  b ≤ a + 5 ∧ (i ≤ a + 1 ∨ b ≤ i + 1)

theorem choose6 {a i b : ℕ} (ai : a < i) (ib : i < b)
    (wide : ¬ Eng a i b) : 6 ≤ (b-a).choose (i-a) := by
  unfold Eng at wide
  by_cases h : i = a+1
  · rw [show i-a = 1 by omega, Nat.choose_one_right]
    omega
  by_cases g : b = i+1
  · rw [show i-a = b-a-1 by omega, Nat.choose_symm (by omega), Nat.choose_one_right]
    omega
  have two : ∀ x y : ℕ, 2 ≤ x → 2 ≤ y → 6 ≤ (y+x).choose x := by
    intro x y hx hy
    calc
      6 = (2+2).choose 2 := by decide
      _ ≤ (2+x).choose 2 := Nat.choose_le_choose 2 (by omega)
      _ = (2+x).choose x := by
        rw [← Nat.choose_symm (show 2 ≤ 2+x by omega), Nat.add_sub_cancel_left]
      _ ≤ (y+x).choose x := Nat.choose_le_choose _ (by omega)
  exact (show b-i+(i-a) = b-a by omega) ▸ two (i-a) (b-i) (by omega) (by omega)

/-- The sets all contain I and choose the remaining points from T ∖ I. -/
theorem varianten {a i b d : ℕ} (it : I ⊆ T) (ca : I.card = a) (cb : T.card = b)
    (ai : a < i) (ib : i < b) (hd : d ≤ (b-a).choose (i-a)) :
    ∃ p : Fin d → Cube n, Function.Injective p ∧
      ∀ l, I ⊂ p l ∧ p l ⊂ T ∧ (p l).card = i := by
  let S := powersetCard (i-a) (T \ I)
  have size : d ≤ S.card := by
    unfold S
    rw [card_powersetCard, card_sdiff_of_subset it, cb, ca]
    exact hd
  obtain ⟨U, us, cu⟩ := exists_subset_card_eq size
  let q := (equivFinOfCardEq cu).symm
  have spec (l : Fin d) : (q l).val ⊆ T \ I ∧ (q l).val.card = i-a :=
    mem_powersetCard.mp (us (q l).property)
  have dis (l : Fin d) : Disjoint I (q l).val :=
    disjoint_of_subset_right (spec l).1 disjoint_sdiff
  refine ⟨fun l => I ∪ (q l).val, ?_, ?_⟩
  · intro l m e
    apply q.injective
    apply Subtype.ext
    simpa only [union_sdiff_cancel_left (dis l), union_sdiff_cancel_left (dis m)]
      using congrArg (fun Z => Z \ I) e
  · intro l
    dsimp only
    have sz : (I ∪ (q l).val).card = i := by
      rw [card_union_of_disjoint (dis l), ca, (spec l).2]
      omega
    exact ⟨⟨subset_union_left, fun h => by have := card_le_card h; omega⟩,
      ⟨union_subset it ((spec l).1.trans sdiff_subset),
       fun h => by have := card_le_card h; omega⟩, sz⟩

theorem anteil {Y J : Cube n} (dw : Disjoint Y W) (iw : I ⊆ W)
    (sub : X ∪ I ⊆ Y ∪ J) : I ⊆ J := by
  intro x hx
  exact (mem_union.mp (sub (mem_union_right _ hx))).resolve_left
    (disjoint_left.mp dw.symm (iw hx))

theorem echt {J : Cube n} (dw : Disjoint X W) (jw : J ⊆ W)
    (lt : I ⊂ J) : X ∪ I ⊂ X ∪ J :=
  ⟨union_subset_union (Subset.refl _) lt.1, fun h => lt.2 (anteil dw jw h)⟩

theorem abstand {a i b : ℕ} {L Y : Cube n}
    (free : ¬ Diamond c) (r : Reihe c X W) (dw : Disjoint X W)
    (it : I ⊆ T) (tw : T ⊆ W) (ca : I.card = a) (cb : T.card = b)
    (lo : L ⊆ X ∪ I) (hi : X ∪ T ⊆ Y)
    (cl : c L = farbe c X W i) (cy : c Y = farbe c X W i)
    (ai : a < i) (ib : i < b) : Eng a i b := by
  by_contra wide
  obtain ⟨p, inj, sp⟩ := varianten it ca cb ai ib (choose6 ai ib wide)
  have pw (l) := (sp l).2.1.1.trans tw
  refine free ⟨L, Y, fun l => X ∪ p l, cl.trans cy.symm,
    fun l => (rang r (pw l) (sp l).2.2).trans cl.symm,
    fun l => ⟨lo.trans_ssubset (echt dw (pw l) (sp l).1),
      (echt dw tw (sp l).2.1).trans_subset hi⟩, ?_⟩
  intro l m ne h
  exact ne (inj (eq_of_subset_of_card_le (anteil dw (pw l) h)
    (by rw [(sp l).2.2, (sp m).2.2])))

end Gross.B
