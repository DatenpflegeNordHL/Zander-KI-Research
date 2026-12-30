/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLZugPreis
import ExplicitBound.ZLMoment

open Finset
open scoped BigOperators
namespace ZL
variable {d D : ℕ} {W T e : Finset (Fin d)} {E : Finset (Finset (Fin d))}
  {p : Fin d → ℚ} {q a v l : ℚ} {x y : Fin d}

structure Stein (a v l : ℚ) where
  g : ℕ → ℚ
  vp : 0 ≤ v
  lp : 0 ≤ l
  pos : ∀ i, 0 ≤ g i
  schritt : ∀ i, 0 ≤ g (i+1) - g i ∧ g (i+1) - g i ≤ l
  deckt : ∀ i : ℕ, (i:ℚ) ≤ Minimal.tax v i + i * g i - a * g (i+1)

theorem Stein.abstand (s : Stein a v l) {i j r : ℕ} (h : i ≤ j + r) :
    s.g i ≤ s.g j + l * (r:ℚ) := by
  have mono : Monotone s.g := monotone_nat_of_le_succ (fun i => sub_nonneg.mp (s.schritt i).1)
  apply (mono h).trans
  clear h
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc, Nat.cast_succ]
    linarith only [ih, (s.schritt (j+r)).2]

def strahl (E : Finset (Finset (Fin d))) (x : Fin d) (T : Finset (Fin d)) :=
  (E.filter fun f => x ∈ f).filter fun f => f.erase x ⊆ T

theorem strahl_mittel (sub : E ⊆ W.powersetCard 2) (p : Fin d → ℚ)
    (gleich : ∀ f ∈ E, x ∈ f → ∀ y ∈ f, y ≠ x → p y = q) :
    zug W p (fun T => ((strahl E x T).card : ℚ)) =
      ((E.filter fun f => x ∈ f).card:ℚ) * q := by
  let G := E.filter fun f => x ∈ f
  have einst (f) (hf : f ∈ G) :
      zug W p (fun T => if f.erase x ⊆ T then 1 else 0) = q := by
    obtain ⟨fe,xf⟩ := mem_filter.mp hf
    obtain ⟨fw,cf⟩ := mem_powersetCard.mp (sub fe)
    have one : (f.erase x).card = 1 := by rw [card_erase_of_mem xf,cf]
    obtain ⟨y,yy⟩ := card_eq_one.mp one
    obtain ⟨ne,yf⟩ := mem_erase.mp (show y ∈ f.erase x by rw [yy]; exact mem_singleton_self _)
    rw [zug_enthaelt ((erase_subset x f).trans fw),yy,prod_singleton,gleich f fe xf y yf ne]
  have eq (T) : ((strahl E x T).card:ℚ) =
      ∑ f ∈ G, if f.erase x ⊆ T then (1:ℚ) else 0 := by
    rw [← sum_filter]
    simp [strahl,G]
  simp_rw [eq]
  rw [zug_sum, sum_congr rfl einst,sum_const,nsmul_eq_mul]

theorem strahl_plus (sub : E ⊆ W.powersetCard 2) (x y : Fin d) (T : Finset (Fin d)) :
    (auf E ({x,y} ∪ T)).card ≤
    (auf E T).card + 1 + ((strahl E x T).card + (strahl E y T).card) := by
  have inc : auf E ({x,y} ∪ T) ⊆ (auf E T ∪ {{x,y}}) ∪ (strahl E x T ∪ strahl E y T) := by
    intro f hf
    obtain ⟨fe,fs⟩ := mem_filter.mp hf
    have ff : ∀ w ∈ f, w = x ∨ w = y ∨ w ∈ T := by
      intro w hw
      simpa only [mem_union,mem_insert,mem_singleton,or_assoc] using fs hw
    by_cases xf : x ∈ f
    · by_cases yf : y ∈ f
      · have fh := (mem_powersetCard.mp (sub fe)).2
        by_cases ne : x = y
        · subst y
          exact mem_union_right _ (mem_union_left _ (mem_filter.mpr
            ⟨mem_filter.mpr ⟨fe,xf⟩,fun w hw => by
              obtain ⟨nx,fw⟩ := mem_erase.mp hw
              exact ((ff w fw).resolve_left nx).resolve_left nx⟩))
        · have eq := eq_of_subset_of_card_le (show ({x,y} : Finset (Fin d)) ⊆ f from
            insert_subset xf (singleton_subset_iff.mpr yf)) (by simp [fh,ne])
          exact mem_union_left _ (mem_union_right _ (mem_singleton.mpr eq.symm))
      · apply mem_union_right
        apply mem_union_left
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨fe,xf⟩,fun w hw => ?_⟩
        obtain ⟨nx,fw⟩ := mem_erase.mp hw
        exact ((ff w fw).resolve_left nx).resolve_left (fun h => yf (h ▸ fw))
    · by_cases yf : y ∈ f
      · apply mem_union_right
        apply mem_union_right
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨fe,yf⟩,fun w hw => ?_⟩
        obtain ⟨ny,fw⟩ := mem_erase.mp hw
        exact ((ff w fw).resolve_left (fun h => xf (h ▸ fw))).resolve_left ny
      · apply mem_union_left
        apply mem_union_left
        refine mem_filter.mpr ⟨fe,fun w fw => ?_⟩
        exact ((ff w fw).resolve_left (fun h => xf (h ▸ fw))).resolve_left (fun h => yf (h ▸ fw))
  apply (card_le_card inc).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add _ (card_union_le _ _)
  simpa only [card_singleton] using card_union_le (auf E T) ({{x,y}} : Finset (Finset (Fin d)))

end ZL
