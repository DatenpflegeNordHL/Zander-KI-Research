/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Oben

/-! A(2,2), A(3,2), A(4,2) and A(4,3), without further hypotheses. -/

open Finset
namespace Kern

/-! The five weight certificates. -/

theorem gabel1 : Aus 3 11 2 1 1 := .frei einheit [0,3,2,2,2,2,3,3,3,2] (by decide +kernel)
theorem gabel2 : Aus 3 10 2 2 1 := .frei einheit [0,3,2,1,2,1,2,3,0] (by decide +kernel)
theorem gabel3 : AusRand 2 9 2 1 1 3 :=
  .frei einheit [0,3,3,0,3,0,0,0] (by decide +kernel) (by decide)
theorem gabel4 : AusRand 3 13 2 1 0 3 :=
  .frei einheit [0,3,2,1,2,2,2,2,3,0,0,0] (by decide +kernel) (by decide)
theorem gabel5 : AusRand 3 13 2 1 1 3 :=
  .frei einheit [0,3,2,1,2,1,3,2,3,0,0,0] (by decide +kernel) (by decide)

/-- Impossible overlaps next to a boundary colour. -/
theorem AusRand.leer {p d l h s r : ℕ} (b : p + s < l + h) : AusRand p d l h s r := by
  rintro k c P L H q st _ _ rfl rfl rfl rfl
  have := card_union_add_card_inter (L.erase q) (H.erase q)
  have := card_le_card (union_subset (erase_subset_erase q st.teilL) (erase_subset_erase q st.teilH))
  omega

/-- The interval (14,2,2) with four colours, for every overlap. -/
theorem vier14 (s : ℕ) : Aus 4 14 2 2 s := by
  rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ 2 < s) with rfl | rfl | rfl | a
  · exact .frei einheit [0,12,12,8,10,12,13,12,10,8,12,12,0] (by decide +kernel)
  · exact .frei einheit [0,12,12,8,10,12,13,12,10,8,12,12,0] (by decide +kernel)
  · exact .frei einheit [0,12,12,8,10,12,13,12,10,8,12,12,0] (by decide +kernel)
  · exact .leer (by omega)

/-- Two common colours: at most ten of the fifteen pairs of a six-set. -/
theorem zwei6 : Aus 2 6 2 2 2 := .frei einheit [0,1,0,0,0] (by decide +kernel)

theorem vier12 (s : ℕ) : Aus 4 12 3 2 s := by
  rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ 2 < s) with rfl | rfl | rfl | a
  · exact .leer (by omega)
  · exact basis2
  · exact basis3
  · exact .leer (by omega)

/-- A(2,2): both colours are anchors, so all six-sets would have the top colour. -/
theorem anker22 : Anker 2 2 7 := by
  intro k c P L h hP hL
  obtain rfl : L = P := eq_of_subset_of_card_le h.teilL (by omega)
  have m := h.farben univ (univ_nichtleer (by omega))
  refine (h.einer (m := 6) (by omega) fun q hq ne => ?_).kein_anker h (by omega) m
  rw [hP, inter_eq_right.mpr (insert_subset hq (singleton_subset_iff.mpr m)), card_pair ne]
  exact zwei6

theorem anker32 : Anker 3 2 11 := by
  intro k c P L h hP hL
  by_cases a : c univ ∈ L
  · refine h.oberste (by omega) ?_
    rw [hP, hL, inter_singleton_of_mem a, card_singleton]
    exact gabel1
  refine h.abstieg (m := 7) (by omega) (p := 2) hP (fun q _ _ => ?_) (fun s hs => ?_)
    (by rw [hL]; exact anker22)
  · rw [hL]
    by_cases b : q ∈ L
    · rw [inter_insert_of_mem b, inter_singleton_of_notMem a]
      exact gabel2
    · rw [inter_insert_of_notMem b, inter_singleton_of_notMem a]
      exact .leer (by simp)
  · rw [hL]
    rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
    · exact .leer (by omega)
    · exact gabel3

theorem anker42 : Anker 4 2 15 := by
  intro k c P L h hP hL
  refine h.abstieg (m := 11) (by omega) (p := 3) hP (fun _ _ _ => by rw [hL]; exact vier14 _)
    (fun s hs => ?_) (by rw [hL]; exact anker32)
  rw [hL]
  rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
  · exact gabel4
  · exact gabel5

theorem anker43 : Anker 4 3 13 := by
  intro k c P L h hP hL
  refine h.abstieg (m := 9) (by omega) (p := 3) hP (fun _ _ _ => by rw [hL]; exact vier12 _)
    (fun s hs => ?_) (by rw [hL]; exact anker33)
  rw [hL]
  rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
  · exact .leer (by omega)
  · exact basis4

end Kern
