/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLKuerzFaser

open Finset
namespace ZL.Kuerz
variable {α β γ : Type*} [DecidableEq α] [DecidableEq γ]
  {I H D b : ℕ} {Y : Finset β} {V : Finset α} {R : β → Finset α} {f : α → γ}

theorem feld (Y : Finset β) (V : Finset α) (R : β → Finset α) (sub : ∀ y ∈ Y, R y ⊆ V)
    (bound : ∀ x ∈ V, (Y.filter (fun y => x ∈ R y)).card ≤ H) :
    (∑ y ∈ Y, (R y).card) ≤ H * V.card := by
  rw [spalten Y V R sub,mul_comm, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum bound

theorem zwei (sub : ∀ y ∈ Y, R y ⊆ V) (ein : ∀ y ∈ Y, Eingang f (R y) I)
    (schnitt : ∀ x ∈ V, ∀ z ∈ V, f x ≠ f z →
      (Y.filter fun y => x ∈ R y ∧ z ∈ R y).card ≤ H)
    (aus : ∀ x ∈ V, (Y.filter (fun y => x ∈ R y)).card ≤ D)
    (schwelle : Y.card * H ≤ b^2) :
    (D+b) * ((∑ y ∈ Y, (R y).card) - b*V.card) ≤ Y.card * I * D := by
  have tief : (∑ y ∈ Y, (anders f (R y)).card) ≤ H*V.card^2 := by
    have le : (anders f V).card ≤ V.card^2 := by
      apply (card_le_card (filter_subset _ _)).trans
      rw [card_product,sq]
    apply le_trans _ (Nat.mul_le_mul_left H le)
    apply feld
    · intro y hy z hz
      obtain ⟨xz,ne⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨mem_product.mpr ⟨sub _ hy (mem_product.mp xz).1,
        sub _ hy (mem_product.mp xz).2⟩,ne⟩
    · intro z hz
      obtain ⟨xz,ne⟩ := mem_filter.mp hz
      apply le_trans _ (schnitt _ (mem_product.mp xz).1 _ (mem_product.mp xz).2 ne)
      exact card_le_card fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,
        mem_product.mp (mem_filter.mp (mem_filter.mp h).2).1⟩
  apply zwei_zahl _ ((feld Y V R sub aus).trans (mul_comm D V.card).le) schwelle
  have h := sum_le_sum (s := Y) fun y hy => paar (ein y hy)
  rw [sum_add_distrib,← mul_sum] at h
  have g : (∑ y ∈ Y, (R y).card)^2 ≤ Y.card * ∑ y ∈ Y, (R y).card^2 := by
    simpa only [Nat.cast_id] using sq_sum_le_card_mul_sum_sq (s := Y) (f := fun y => (R y).card)
  exact g.trans (Nat.mul_le_mul_left _ (h.trans (Nat.add_le_add_left tief _)))

theorem drei (sub : ∀ y ∈ Y, R y ⊆ V) (ein : ∀ y ∈ Y, Eingang f (R y) I)
    (schnitt : ∀ x ∈ V, ∀ z ∈ V, ∀ w ∈ V, f x ≠ f z → f w ≠ f x → f w ≠ f z →
      (Y.filter fun y => x ∈ R y ∧ z ∈ R y ∧ w ∈ R y).card ≤ H)
    (schwelle : Y.card^2 * H ≤ b^3) :
    (∑ y ∈ Y, (R y).card) - b*V.card ≤ 2 * Y.card * I := by
  apply drei_zahl _ _ _ schwelle
  apply (sum_le_sum (s := Y) fun y hy => tripel (ein y hy)).trans
  have le : (bunt f V).card ≤ V.card^3 := by
    apply (card_le_card (filter_subset _ _)).trans
    rw [card_product,pow_succ]
    apply Nat.mul_le_mul_right
    apply (card_le_card (filter_subset _ _)).trans
    rw [card_product,sq]
  apply le_trans _ (Nat.mul_le_mul_left H le)
  apply feld
  · intro y hy z hz
    obtain ⟨xz,ne⟩ := mem_filter.mp hz
    obtain ⟨h1,h2⟩ := mem_product.mp xz
    obtain ⟨xw,ab⟩ := mem_filter.mp h1
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr
      ⟨mem_product.mpr ⟨sub _ hy (mem_product.mp xw).1,sub _ hy (mem_product.mp xw).2⟩,ab⟩,
      sub _ hy h2⟩,ne⟩
  · intro z hz
    obtain ⟨xz,ne⟩ := mem_filter.mp hz
    obtain ⟨h1,h2⟩ := mem_product.mp xz
    obtain ⟨xw,ab⟩ := mem_filter.mp h1
    apply le_trans _ (schnitt _ (mem_product.mp xw).1 _ (mem_product.mp xw).2 _ h2 ab ne.1 ne.2)
    apply card_le_card
    intro y hy
    obtain ⟨yy,inr⟩ := mem_filter.mp hy
    obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp inr).1
    obtain ⟨u,v⟩ := mem_product.mp (mem_filter.mp a).1
    exact mem_filter.mpr ⟨yy,u,v,b⟩

end ZL.Kuerz
