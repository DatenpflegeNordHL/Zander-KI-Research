/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.Z10Aussen

open Finset
namespace Kern.ZN.Z10
theorem null_oben : Aus 10 32 4 3 0 := by
  classical
  intro k c P L H h hP hL hH _
  have start : Start (Kern.dual c) P H L := ⟨h.spiegel,hP,hH,hL⟩
  have lokal : LokalB 32 := lokalB_ab (by decide)
  have three := p93
  have two := p82
  have a5 : Anker 8 4 27 := Anker.vier (q := 4) (by decide) p83 p72 anker74voll anker64
  have a9 := anker74voll
  let σ : ↥H ≃ Fin 3 := equivFinOfCardEq hH
  let f (x : Finset (Fin 32)) : Option (Fin 3) :=
    if g : Offen x ∧ c xᶜ ∈ H then some (σ ⟨c xᶜ, g.2⟩) else none
  let w (t : Fin 3) : Fin k := σ.symm t
  have wH (t) : w t ∈ H := (σ.symm t).property
  have winj {s t : Fin 3} (e : w s = w t) : s = t := σ.symm.injective (Subtype.ext e)
  have key (x t) : f x = some t ↔ Offen x ∧ c xᶜ = w t := by
    constructor
    · intro e
      by_cases g : Offen x ∧ c xᶜ ∈ H
      · simp only [f, dite_eq_left g, Option.some.injEq] at e
        exact ⟨g.1, by simp only [w, ← e, Equiv.symm_apply_apply]⟩
      · simp [f, dite_eq_right g] at e
    · rintro ⟨o, e⟩
      have g : Offen x ∧ c xᶜ ∈ H := ⟨o, e ▸ wH t⟩
      simp only [f, dite_eq_left g, Option.some.injEq]
      exact σ.symm.injective (Subtype.ext (by simpa using e))
  have some_of {x} (o : Offen x) (g : c xᶜ ∈ H) : ∃ t, f x = some t :=
    ⟨σ ⟨c xᶜ, g⟩, by simp [f, o, g]⟩
  have sechs {t X} (g : GesperrtAlle f t X) : Sechs c (w t) fun y => Offen y ∧ Xᶜ ⊂ y := by
    obtain ⟨F, six, hF, anti⟩ := g
    have s : Sechs (Kern.dual c) (w t) fun x => Offen x ∧ x ⊂ X :=
      ⟨F, six, fun x hx => by
        obtain ⟨o, e⟩ := (key x t).mp (hF x hx).1
        exact ⟨e, o, (hF x hx).2.2⟩, fun x hx y hy => anti x hx y hy⟩
    refine s.dual.mono fun y hy => ⟨by simpa using hy.1.compl, ?_⟩
    have := compl_ssubset_compl.mpr hy.2
    rwa [compl_compl] at this
  have nicht {t X} (g : GesperrtAlle f t X) : 0 < X.card := by
    refine Finset.card_pos.mpr (ne_empty_iff_nonempty.mp ?_)
    rintro rfl
    obtain ⟨F, six, hF, _⟩ := g
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
    exact not_ssubset_empty x (hF x hx).2.2
  have off {X : Finset (Fin 32)} (pos : 0 < X.card) (kl : X.card ≤ 6) : Offen X :=
    offen_iff.mpr ⟨pos, by omega⟩
  have sperre (X t) (g : GesperrtAlle f t X) : f X ≠ some t := fun e => by
    obtain ⟨o, e⟩ := (key X t).mp e
    refine h.oben Xᶜ o.compl (e ▸ wH t) ?_
    rw [e]
    exact sechs g
  have voll (X : Finset (Fin 32)) (j : ℕ) (kl : X.card ≤ j) (j9 : j ≤ 9) :
      ∃ Y, X ⊆ Y ∧ Y.card = j := by
    obtain ⟨Y, XY, _, cY⟩ := exists_subsuperset_card_eq (subset_univ X) kl
      (by rw [card_univ, Fintype.card_fin]; omega)
    exact ⟨Y, XY, cY⟩
  refine lokal ⟨f, sperre, fun X nX kl => ?_, fun X kl t g => ?_, fun X kl s t ne a b => ?_,
    fun X kl => ?_, fun X kl s => ?_⟩
  · have o := off (Finset.card_pos.mpr (ne_empty_iff_nonempty.mp nX)) (by omega)
    apply some_of o
    change Kern.dual c X ∈ H
    rcases (show X.card = 1 ∨ X.card = 2 by have := (offen_iff.mp o).1;omega) with one|two
    · obtain ⟨x,rfl⟩ := card_eq_one.mp one
      exact start.ein x
    · exact start.paare two
  · have o := off (nicht g) (by omega)
    obtain ⟨s, fs⟩ := some_of o (h.gesperrt_oben (m := 28) (B := {w t})
      (singleton_subset_iff.mpr (wH t)) o.compl (by omega)
      (fun r hr => by rw [mem_singleton.mp hr]; exact sechs g)
      (by rw [card_singleton, hP, hL, hH]; exact three))
    exact ⟨s, fun e => sperre X t g (e ▸ fs), fs⟩
  · have o := off (nicht a) (by omega)
    obtain ⟨r, fr⟩ := some_of o (h.gesperrt_oben (m := 26) (B := {w s, w t})
      (insert_subset (wH s) (singleton_subset_iff.mpr (wH t))) o.compl (by omega)
      (fun r hr => by
        rcases mem_insert.mp hr with rfl | hr
        · exact sechs a
        · rw [mem_singleton.mp hr]; exact sechs b)
      (by rw [card_pair fun e => ne (winj e), hP, hL, hH]; exact two))
    exact ⟨r, fun e => sperre X s a (e ▸ fr), fun e => sperre X t b (e ▸ fr), fr⟩
  · obtain ⟨Y, XY, cY⟩ := voll X 9 kl (by omega)
    obtain ⟨t, tH, no⟩ := h.nicht_gesperrt (m := 23) (Subset.refl H) (X := Y) (by omega) (by omega)
      (by rw [hP, hL, hH]; exact a9)
    refine ⟨σ ⟨t, tH⟩, fun g => no ?_⟩
    simpa only [w, Equiv.symm_apply_apply] using sechs (g.mono XY)
  · obtain ⟨Y, XY, cY⟩ := voll X 5 kl (by omega)
    obtain ⟨t, tH, no⟩ := h.nicht_gesperrt (m := 27) (erase_subset (w s) H) (X := Y) (by omega)
      (by omega) (by rw [card_erase_of_mem (wH s), hP, hL, hH]; exact a5)
    obtain ⟨ts, tH⟩ := mem_erase.mp tH
    refine ⟨σ ⟨t, tH⟩, fun e => ts ?_, fun g => no ?_⟩
    · simp only [w, ← e, Equiv.symm_apply_apply]
    · simpa only [w, Equiv.symm_apply_apply] using sechs (g.mono XY)

end Kern.ZN.Z10
