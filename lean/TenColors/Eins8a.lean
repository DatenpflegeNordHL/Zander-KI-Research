/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Paarvier
import TenColors.Acht

open Finset
namespace Kern

set_option maxRecDepth 4096

theorem eins8_z1 : Aus 8 20 5 4 1 :=
  .frei einheit [0,0,7,4,4,5,5,6,6,7,7,6,6,4,6,1,7,6,0] (by decide +kernel)

theorem eins8_z2 : Aus 8 21 5 4 2 :=
  .frei einheit [0,6,10,1,7,5,7,8,8,8,10,10,8,8,6,8,1,10,8,0] (by decide +kernel)

theorem Auf.eins8_abzug {d n k p : ℕ} {c : Finset (Fin d) → Fin k} {P L H : Finset (Fin k)}
    (h : System c P L H) {B L' H' : Finset (Fin k)} {X Y : Finset (Fin d)}
    (XY : X ⊆ Y) (size : Y.card = X.card + n) (BP : B ⊆ P) (Pp : P.card = p + B.card)
    (weg : ∀ x, X ⊂ x → x ⊂ Y → c x ∉ B)
    (lB : ∀ t ∈ L', t ∉ B) (hB : ∀ t ∈ H', t ∉ B)
    (lo : ∀ t ∈ L', t ∈ L ∨ ∃ g, Offen g ∧ c g = t ∧ g ⊆ X)
    (hi : ∀ t ∈ H', t ∈ H ∨ ∃ g, Offen g ∧ c g = t ∧ Y ⊆ g)
    (aus : Aus p n L'.card H'.card (L' ∩ H').card) : False := by
  have lP : L' ⊆ P \ B := fun t ht => mem_sdiff.mpr ⟨by
    rcases lo t ht with a | ⟨g, o, rfl, _⟩
    · exact h.teilL a
    · exact h.farben g o, lB t ht⟩
  have hP : H' ⊆ P \ B := fun t ht => mem_sdiff.mpr ⟨by
    rcases hi t ht with a | ⟨g, o, rfl, _⟩
    · exact h.teilH a
    · exact h.farben g o, hB t ht⟩
  obtain ⟨e, _, _, st⟩ := h.intervall XY size lP hP (fun x a b =>
    ⟨offen_zwischen a b, mem_sdiff.mpr ⟨h.farben x (offen_zwischen a b), weg x a b⟩⟩) lo hi
  exact aus k _ _ _ _ st (by rw [card_sdiff_of_subset BP]; omega) rfl rfl rfl

section
variable {k : ℕ} {c : Finset (Fin 22) → Fin k} {P L H : Finset (Fin k)}

structure Eins8 (c : Finset (Fin 22) → Fin k) (P L H : Finset (Fin k)) : Prop where
  st : System c P L H
  p8 : P.card = 8
  l4 : L.card = 4
  h4 : H.card = 4
  s1 : (L ∩ H).card = 1

theorem Eins8.spiegel (h : Eins8 c P L H) : Eins8 (dual c) P H L :=
  ⟨h.st.spiegel, h.p8, h.h4, h.l4, by rw [inter_comm]; exact h.s1⟩

theorem Eins8.neu (h : Eins8 c P L H) {X : Finset (Fin 22)} {n : ℕ} (size : X.card + n = 22)
    (oX : Offen X) (cX : c X ∉ L)
    (aus : Aus 8 n 5 4 (if c X ∈ H then 2 else 1)) : False := by
  refine h.st.eins8_abzug (p := 8) (n := n) (B := ∅) (L' := insert (c X) L) (H' := H)
    (subset_univ X) (by rw [card_univ, Fintype.card_fin]; omega) (empty_subset _)
    (by simp [h.p8]) (by simp) (by simp) (by simp) (fun t ht => ?_) (fun t ht => .inl ht) ?_
  · rcases mem_insert.mp ht with rfl | ht
    · exact .inr ⟨X, oX, rfl, Subset.refl _⟩
    · exact .inl ht
  · rw [card_insert_of_notMem cX, h.l4, h.h4]
    convert aus using 1
    by_cases m : c X ∈ H
    · rw [insert_inter_of_mem m, card_insert_of_notMem fun a => cX (mem_inter.mp a).1, h.s1]
      simp [m]
    · rw [insert_inter_of_notMem m, h.s1]
      simp [m]

/-- **Singletons.** -/
theorem Eins8.einer (h : Eins8 c P L H) (x : Fin 22) : c {x} ∈ L := by
  by_contra cX
  refine h.neu (n := 21) (by simp) (offen_iff.mpr (by simp)) cX ?_
  split
  · exact eins8_z2
  · exact eins8_z1.dimension 1

/-- **Pairs.** -/
theorem Eins8.paar (h : Eins8 c P L H) {X : Finset (Fin 22)} (X2 : X.card = 2) (cL : c X ∉ L) :
    c X ∈ H := by
  by_contra cH
  refine h.neu (n := 20) (by omega) (offen_iff.mpr (by omega)) cL ?_
  rw [ite_eq_right cH]
  exact eins8_z1

end
end Kern
