/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLStein

open Finset
namespace ZL
variable {d : ℕ} {W T e : Finset (Fin d)} {E : Finset (Finset (Fin d))}
  {p : Fin d → ℚ} {q a v C M : ℚ}

theorem strahl_anti (sub : E ⊆ W.powersetCard 2) (hp : Zul W p)
    (x : Fin d) (f : Finset (Fin d) → ℚ) (hf : Antitone f) :
    zug W p (fun T => ((strahl E x T).card : ℚ) * f T) ≤
      zug W p (fun T => ((strahl E x T).card : ℚ)) * zug W p f := by
  let G := E.filter fun e => x ∈ e
  have eq (g : Finset (Fin d) → ℚ) (T : Finset (Fin d)) :
      ((strahl E x T).card:ℚ) * g T =
      ∑ e ∈ G, if e.erase x ⊆ T then g T else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    rfl
  have h (T) : ((strahl E x T).card:ℚ) =
      ∑ e ∈ G, if e.erase x ⊆ T then (1:ℚ) else 0 := by
    simpa using eq (fun _ => 1) T
  simp_rw [eq f,h]
  rw [zug_sum,zug_sum,sum_mul]
  apply sum_le_sum
  intro e he
  have ew := (erase_subset x e).trans (mem_powersetCard.mp (sub (mem_filter.mp he).1)).1
  rw [zug_ein ew,zug_enthaelt ew]
  exact mul_le_mul_of_nonneg_left (hp.mono fun _ _ => hf subset_union_right)
    (prod_nonneg fun _ ha => (hp _ (ew ha)).1)

structure Profil (a v M C : ℚ) where
  g : ℕ → ℚ
  l : ℕ → ℚ
  vp : 0 ≤ v
  schritt : ∀ i, 0 ≤ g (i+1) - g i ∧ g (i+1) - g i ≤ l i ∧ l (i+1) ≤ l i
  deckt : ∀ i : ℕ, (i:ℚ) ≤ Minimal.tax v i + i * g i -
    a * max 0 (g (i+1) + M * l (i+1) - C)

theorem Profil.abstand (s : Profil a v M C) {i j r : ℕ} (h : i ≤ j + r) :
    s.g i ≤ s.g j + (r:ℚ) * s.l j := by
  have mono : Monotone s.g := monotone_nat_of_le_succ (fun i => sub_nonneg.mp (s.schritt i).1)
  have anti : Antitone s.l := antitone_nat_of_succ_le (fun i => (s.schritt i).2.2)
  apply (mono h).trans
  clear h
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc, Nat.cast_succ]
    linarith only [ih, (s.schritt (j+r)).2.1,anti (Nat.le_add_right j r)]

theorem Profil.einsetzen (s : Profil a v M C) (sub : E ⊆ W.powersetCard 2)
    (hp : Zul W p) (rand : Randwert W p E M) (he : e ∈ E) :
    zug W p (fun T => s.g (auf E (e ∪ T)).card) ≤
    C + zug W p (fun T => max 0 (s.g ((auf E T).card+1) + M * s.l ((auf E T).card+1) - C)) := by
  obtain ⟨x,y,rfl,h⟩ := rand e he
  let f (T : Finset (Fin d)) := s.l ((auf E T).card+1)
  let g (T : Finset (Fin d)) := s.g ((auf E T).card+1)
  have hf : Antitone f := by
    have anti : Antitone s.l := antitone_nat_of_succ_le (fun i => (s.schritt i).2.2)
    intro A B hab
    apply anti
    apply Nat.succ_le_succ
    apply card_le_card
    exact fun e he => mem_filter.mpr ⟨(mem_filter.mp he).1,(mem_filter.mp he).2.trans hab⟩
  have fp : 0 ≤ zug W p f := by
    rw [← zug_const W p 0]
    exact hp.mono fun T _ => (s.schritt _).1.trans (s.schritt _).2.1
  have einst (T) :
      s.g (auf E ({x,y} ∪ T)).card ≤ g T +
      (((strahl E x T).card:ℚ) * f T + (strahl E y T).card * f T) := by
    simpa only [Nat.cast_add,add_mul] using s.abstand (strahl_plus sub x y T)
  apply (hp.mono (fun T _ => einst T)).trans
  rw [zug_add,zug_add]
  have low := add_le_add (strahl_anti sub hp x f hf) (strahl_anti sub hp y f hf)
  rw [← add_mul] at low
  apply (add_le_add le_rfl (low.trans (mul_le_mul_of_nonneg_right h fp))).trans
  rw [← zug_mul,← zug_add,← sub_le_iff_le_add']
  conv_lhs => rhs; rw [← zug_const W p C]
  rw [← zug_sub]
  exact hp.mono fun _ _ => le_max_right _ _

end ZL
