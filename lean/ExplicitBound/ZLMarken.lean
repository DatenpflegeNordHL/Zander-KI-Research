/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLVier

open Finset
open scoped BigOperators
namespace ZL
variable {B d k i l : ℕ} {c : Finset (Fin d) → Fin k} {P L D : Finset (Fin k)}
  {S W T : Finset (Fin d)} {A : Finset (Finset (Fin d))}
  {F : Finset (Fin d) → Finset (Finset (Fin d))}

structure Nutzbar (c : Finset (Fin d) → Fin k) (L : Finset (Fin k)) (S T : Finset (Fin d))
    (i : ℕ) (A : Finset (Finset (Fin d))) : Prop extends Wahl c S T i A where
  lebt : ∀ X ∈ A, c X ∈ L \ tot c L (S ∪ T)
  zwei : A.Nonempty → 2 ≤ (tot c L (S ∪ T)).card

def ueber (A : Finset (Finset (Fin d))) : ℚ := (A.card - 5 : ℕ)

theorem Minimal.streichen (m : Minimal B c P L) (n : Nutzbar c L S T i A)
    (er : erlaubt L (fun X => tot c L (S ∪ X)) 3 T D) :
    ueber A ≤ ∑ b ∈ L \ D, ((fach c A b).card : ℚ) := by
  by_cases ne : A.Nonempty
  · have sub : L \ D ⊆ L \ tot c L (S ∪ T) := sdiff_subset_sdiff (Subset.refl _) er.1
    have eq : A.card = ∑ b ∈ L \ tot c L (S ∪ T), (fach c A b).card :=
      card_eq_sum_card_fiberwise (f := c) n.lebt
    rw [← sum_sdiff sub] at eq
    have le : (∑ b ∈ (L \ tot c L (S ∪ T)) \ (L \ D), (fach c A b).card) ≤
        ((L \ tot c L (S ∪ T)) \ (L \ D)).card * 5 := by
      rw [← smul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro b hb
      obtain ⟨hl, live⟩ := mem_sdiff.mp (mem_sdiff.mp hb).1
      refine m.breite hl live _ (fun X h => ⟨(mem_filter.mp h).2, n.ort _ (mem_filter.mp h).1⟩) ?_
      intro X hx Y hy
      obtain ⟨ax, cx⟩ := mem_filter.mp hx
      obtain ⟨ay, cy⟩ := mem_filter.mp hy
      exact n.anti _ ax _ ay (cx.trans cy.symm)
    rw [card_sdiff_of_subset sub, card_sdiff_of_subset (show tot c L (S ∪ T) ⊆ L from sdiff_subset),
      card_sdiff_of_subset er.2.1] at le
    have two := n.zwei ne
    have h := er.2.2
    dsimp at h
    have := card_le_card er.2.1
    unfold ueber
    norm_cast
    omega
  · simp [ueber, not_nonempty_iff_eq_empty.mp ne, fach]

theorem Minimal.markenEnde (m : Minimal B c P L) (ir : 2 ≤ i) (i6 : i ≤ 6) (rw' : 6 ≤ W.card)
    (n : ∀ T ∈ W.powersetCard 6, Nutzbar c L S T i (F T))
    (arm : masse c L (S ∪ W) ≤ 600 * (S ∪ W).card) :
    rest L 6 (fun T b => ((fach c (F T) b).card : ℚ)) W (tot c L (S ∪ W)) ≤
      (Nat.choose 6 i : ℚ) * (3000 * ((S ∪ W).card : ℚ) / W.card.choose i) := by
  let R : ℚ := 5 * ((Nat.choose 6 i : ℚ) / W.card.choose i)
  have cost (b) (hb : b ∈ L \ tot c L (S ∪ W)) :
      (𝔼 T ∈ W.powersetCard 6, ((fach c (F T) b).card : ℚ)) ≤ beste c (S ∪ W) b * R := by
    by_cases ok : ∃ T ∈ W.powersetCard 6, (fach c (F T) b).Nonempty
    · obtain ⟨T, ht, X, hx⟩ := ok
      obtain ⟨ax, eq⟩ := mem_filter.mp hx
      have h : Treffer c (S ∪ W) b {X} := by
        have xs := ((n T ht).ort X ax).trans
          (union_subset_union (Subset.refl _) (mem_powersetCard.mp ht).1)
        have sz := (ir.trans ((n T ht).gross X ax)).trans
          (card_le_card (show X \ S ⊆ X from sdiff_subset))
        exact ⟨by simp [eq, xs], by simpa using sz, by simp⟩
      have pos : (1:ℚ) ≤ beste c (S ∪ W) b := by exact_mod_cast (show 1 ≤ _ by simpa using h.le)
      exact (m.schatten hb i6 rw' (fun T ht => (n T ht).toWahl)).trans
        (le_mul_of_one_le_left (by positivity) pos)
    · push Not at ok
      rw [expect_eq_zero (fun T ht => by rw [ok T ht]; simp)]
      unfold R
      positivity
  apply (sum_le_sum cost).trans
  rw [← sum_mul, ← Nat.cast_sum]
  have h : (masse c L (S ∪ W) : ℚ) ≤ 600 * ((S ∪ W).card : ℚ) := by exact_mod_cast arm
  apply (mul_le_mul_of_nonneg_right h (by unfold R; positivity : 0 ≤ R)).trans
  unfold R
  exact le_of_eq (by ring)

theorem Rahmen.marken (a : Rahmen B c P L S W Tafel.zwei) (i : ℕ) (hi : i=3 ∨ i=4)
    (test : Tafel.zwei.test i 6 3 3000 (Nat.choose 6 i) l)
    (n : ∀ T ∈ W.powersetCard 6, Nutzbar c L S T i (F T)) :
    (𝔼 T ∈ W.powersetCard 6, ueber (F T)) ≤ (l:ℚ) / skala := by
  have i6 : 5 ≤ Nat.choose 6 i := by rcases hi with rfl|rfl <;> decide
  have ic := i6.trans (Nat.choose_le_choose i (by decide : 6 ≤ Tafel.zwei.cap))
  apply Tafel.zwei.auswertung (H := fun X => tot c L (S ∪ X))
    (f := fun T b => ((fach c (F T) b).card : ℚ)) (by omega : 2 ≤ i)
    (by omega : i ≤ 6) (by decide) a.cn a.wn ic test
  · refine ⟨fun _ => sdiff_subset, fun _ xy _ => tot_mono (union_subset_union (Subset.refl _) xy),
      fun _ _ _ => by unfold w; positivity, ?_⟩
    intro X xw rx b hb
    have h := a.m.schatten (F := F) hb (by omega : i ≤ 6) rx (fun T ht =>
      (n T (mem_powersetCard.mpr ⟨(mem_powersetCard.mp ht).1.trans xw,
        (mem_powersetCard.mp ht).2⟩)).toWahl)
    have hc : (5:ℚ) ≤ X.card.choose i := by exact_mod_cast i6.trans (Nat.choose_le_choose i rx)
    unfold w
    rw [min_eq_right ((div_le_iff₀ (by linarith : 0 < (X.card.choose i : ℚ))).mpr (by rw [one_mul]; exact hc))]
    exact h.trans (le_of_eq (by ring))
  · exact fun T ht _ er => a.m.streichen (n T ht) er
  · exact fun _ xw _ => a.halbe xw (by omega)
  · exact fun _ _ qc => a.ausfaelle 3 qc (a.satt (by omega) qc) (fun _ _ _ => rfl)
  · have h := a.m.markenEnde (by omega : 2 ≤ i) (by omega) (by
      rw [a.wn]; decide) n (a.arm _ (Subset.refl _))
    rw [card_union_of_disjoint a.dis, a.sp, a.wn, Nat.cast_add] at h
    exact h

end ZL
