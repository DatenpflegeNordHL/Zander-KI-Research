/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Mehrheit
import SevenColors.Fuenf
import SevenColors.Anker3

/-! The interval (18,2,2) with five colours for every overlap, and A(5,2). -/

open Finset
namespace Kern

private theorem gewicht13 (i : ℕ) : gew [0,0,0,0,3,1,2,2,1,2,2,1,3,0,0,0,0] i ≠ 0 →
    5 ≤ i ∧ i ≤ 13 := by
  intro h
  by_contra out
  by_cases small : i < 18
  · exact h ((by decide : ∀ i < 18, ¬ (5 ≤ i ∧ i ≤ 13) →
      gew [0,0,0,0,3,1,2,2,1,2,2,1,3,0,0,0,0] i = 0) i small out)
  · obtain ⟨j, rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
    exact h (List.getD_eq_default _ _ (by simp; omega))

/-- Separated anchor pairs, one majority on each side. -/
theorem fuenf_z13 : Aus 5 18 2 2 0 := by
  intro k c P L H st hP hL hH hs
  have LH : Disjoint L H := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hs)
  have g : Stufe 5 16 2 2 0 := .alle fuenf16
  have s₁ := st.schutz (d := 16) (by rwa [hP, hL, hH, hs])
  have s₂ := st.schutz_oben (d := 16) (by rwa [hP, hL, hH, hs])
  obtain ⟨M, ML, maj⟩ := mehrheit_anker (c := c) (by omega) hL
    (fun x cx => s₁ x (offen_iff.mpr (by omega)) (by omega)) fun w cw =>
      st.sieben LH (by rw [card_sdiff_of_subset st.teilL, hP, hL, hH]; exact anker32) cw
  obtain ⟨N, NH, naj⟩ := mehrheit_anker (c := dual c) (by omega) hH
    (fun x cx => s₂ xᶜ (Offen.compl (offen_iff.mpr (by omega)))
      (by rw [card_compl, Fintype.card_fin]; omega)) fun w cw =>
      st.spiegel.sieben LH.symm
        (by rw [card_sdiff_of_subset st.teilH, hP, hL, hH]; exact anker32) cw
  obtain ⟨m₁, m₂⟩ := st.vierling (by omega) ML maj
  obtain ⟨n₁, n₂⟩ := st.vierling_oben (by omega) NH naj
  have MH : M ∉ H := disjoint_left.mp LH ML
  have NL : N ∉ L := disjoint_right.mp LH NH
  have ne : M ≠ N := fun e => NL (e ▸ ML)
  have eL : (L \ {M, N}).card = 1 := by
    rw [sdiff_insert, sdiff_singleton_eq_erase, erase_eq_of_notMem NL,
      card_erase_of_mem ML, hL]
  have eH : (H \ {M, N}).card = 1 := by
    rw [sdiff_insert, sdiff_singleton_eq_erase,
      erase_eq_of_notMem fun h => MH (mem_erase.mp h).2, card_erase_of_mem NH, hH]
  have sub : ({M, N} : Finset (Fin k)) ⊆ P :=
    insert_subset (st.teilL ML) (singleton_subset_iff.mpr (st.teilH NH))
  refine st.ausschluss_direkt (E := {M, N}) (u := 10000) (v := 50)
    (w := [0,0,0,0,3,1,2,2,1,2,2,1,3,0,0,0,0]) (g₁ := true) (g₂ := true) st.teilL st.teilH sub
    (fun x o _ => st.farben x o) (fun _ x o a _ => s₁ x o a) (fun _ x o a _ => s₂ x o a) ?_ rfl ?_
  · intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · refine masse_rang (q := 5) _ _ (by omega) (fun x hx nz => ?_) m₂ (by decide)
      obtain ⟨ox, cx⟩ := mem_treffer.mp hx
      have := m₁ x ox cx
      have := gewicht13 _ nz
      omega
    · obtain rfl := mem_singleton.mp ht
      refine masse_rang (q := 13) _ _ (by omega) (fun x hx nz => ?_) n₂ (by decide)
      obtain ⟨ox, cx⟩ := mem_treffer.mp hx
      have := n₁ x ox cx
      have := gewicht13 _ nz
      omega
  · have es : ((L \ {M, N}) ∩ (H \ {M, N})).card = 0 := by
      rw [card_eq_zero, ← disjoint_iff_inter_eq_empty]
      exact LH.mono sdiff_subset sdiff_subset
    rw [es, eL, eH, card_sdiff_of_subset sub, card_pair ne, hP]
    decide +kernel

/-- The interval (18,2,2) with five colours, every overlap. -/
theorem fuenf18voll (s : ℕ) : Aus 5 18 2 2 s := by
  rcases Nat.eq_zero_or_pos s with rfl | pos
  · exact fuenf_z13
  · exact fuenf18 s pos

/-- A(5,2). -/
theorem anker52 : Anker 5 2 19 := by
  intro k c P L h hP hL
  have E : EinerOben c := h.einer (m := 18) (by omega) fun _ _ _ => by
    rw [hP, hL]; exact fuenf18voll _
  have qL := E.kein_anker h (by omega)
  have nu : Nichtleer (univ : Finset (Fin 19)) := univ_nichtleer (by omega)
  -- A third lower colour on the first two ranks would contradict A(5,3).
  have unten (x : Finset (Fin 19)) (nx : Nichtleer x) (cx : x.card ≤ 2) : c x ∈ L := by
    by_contra fresh
    obtain ⟨X, xX, _, cX⟩ := exists_subsuperset_card_eq (subset_univ x) cx (by simp)
    obtain ⟨e, out, _, _⟩ := koordinaten (n := 17) (subset_univ X) (by simp [cX])
    have ne (z : Finset (Fin 17)) : Nichtleer (X ∪ z.map e) := fun e' => by
      have := card_le_card (e' ▸ subset_union_left : X ⊆ ∅)
      simp [cX] at this
    refine anker53 k _ P (insert (c x) L) (h.teilwuerfel out
      (insert_subset (h.farben x nx) h.teilL) (fun z _ => ⟨ne z, h.farben _ (ne z)⟩)
      fun t ht => ?_) hP (by rw [card_insert_of_notMem fresh, hL])
    rcases mem_insert.mp ht with rfl | ht
    · exact .inr ⟨x, nx, rfl, xX⟩
    · exact .inl ht
  obtain ⟨T, _, four⟩ := exists_subset_card_eq (s := (univ : Finset (Fin 19))) (n := 4) (by simp)
  obtain ⟨Q, _, two, ne⟩ := h.vierer (m := 15) qL hP (by rw [hL]; exact anker42) four
  have nQ : Nichtleer Qᶜ := compl_nichtleer (by omega)
  obtain ⟨e, out, top, _⟩ := koordinaten (n := 17) (empty_subset Qᶜ)
    (by rw [card_compl, Fintype.card_fin, two]; rfl)
  have nz (z : Finset (Fin 17)) (o : z ≠ ∅) : Nichtleer (∅ ∪ z.map e) := by simpa [Nichtleer] using o
  have cz (z : Finset (Fin 17)) : (∅ ∪ z.map e).card = z.card := by rw [empty_union, card_map]
  have st : System (teil c ∅ e) P L {c Qᶜ} := h.einschraenken out h.teilL
    (singleton_subset_iff.mpr (h.farben _ nQ)) (fun z o => ⟨nz z o.1, h.farben _ (nz z o.1)⟩)
    (fun t ht => .inl ht) fun t ht => .inr ⟨_, nQ, (mem_singleton.mp ht).symm, top.subset⟩
  have LP : L ⊆ P.erase (c univ) := fun t ht => mem_erase.mpr ⟨fun e => qL (e ▸ ht), h.teilL ht⟩
  have HP : {c Qᶜ} ⊆ P.erase (c univ) :=
    singleton_subset_iff.mpr (mem_erase.mpr ⟨ne, h.farben _ nQ⟩)
  have cP : (P.erase (c univ)).card = 4 := by rw [card_erase_of_mem (h.farben _ nu), hP]
  -- The top colour is confined to the last ranks.
  have used (z : Finset (Fin 17)) (o : Offen z) (kl : z.card ≤ 13) :
      teil c ∅ e z ∈ P.erase (c univ) :=
    mem_erase.mpr ⟨E.fehlt h (nz z o.1) (by rw [cz]; omega), h.farben _ (nz z o.1)⟩
  have s₁ (z : Finset (Fin 17)) (o : Offen z) (kl : z.card ≤ 2) : teil c ∅ e z ∈ L :=
    unten _ (nz z o.1) (by rwa [cz])
  by_cases D : c Qᶜ ∈ L
  · -- First case: the colour of the dual pair is a lower anchor.
    refine st.ausschluss (u := 10000) (w := [0,9,2,2,4,3,3,2,2,2,3,3,4,0,0,0]) (g₁ := true)
      (g₂ := false) LP HP (fun z o wt => used z o ?_) (fun _ z o a _ => s₁ z o a) (by simp) ?_
    · by_contra gr
      exact wt ((by decide : ∀ i < 17, ¬ i ≤ 13 →
        gew [0,9,2,2,4,3,3,2,2,2,3,3,4,0,0,0] i = 0) _ o.card_lt gr)
    · rw [cP, hL, card_singleton, inter_singleton_of_mem D, card_singleton]
      decide +kernel
  -- Second case: it is not a lower anchor.
  obtain ⟨M, ML, maj⟩ := mehrheit_anker (c := teil c ∅ e) (by omega) hL
    (fun z hz => s₁ z (offen_iff.mpr (by omega)) (by omega)) fun w cw => by
      obtain ⟨x, wx, xL⟩ := h.zwoelf_darueber (M := L) (S := ∅ ∪ w.map e)
        (by rw [card_sdiff_of_subset h.teilL, hP, hL]) (nz w fun e' => by simp [e'] at cw)
        (by rw [cz, cw])
      have big := card_le_card wx
      rw [cz, cw] at big
      refine ⟨_, xL, knapp_von fun s => h.unten x (fun e' => by simp [e'] at big) xL
        (s.heben out fun p hp => ?_)⟩
      refine ⟨nz p fun e' => by simp [e'] at hp, Finset.ssubset_iff_subset_ne.mpr
        ⟨((hebung_sub out).mpr hp.2).trans wx, fun e' => ?_⟩⟩
      have := cz p
      rw [e', hp.1] at this
      omega
  obtain ⟨m₁, m₂⟩ := st.vierling (by omega) ML maj
  refine st.ausschluss_direkt (E := {M}) (u := 10000) (v := 64)
    (w := [0,0,0,0,3,1,2,2,1,2,2,1,3,0,0,0]) (g₁ := true) (g₂ := false) LP HP
    (singleton_subset_iff.mpr (LP ML)) (fun z o wt => used z o ?_) (fun _ z o a _ => s₁ z o a)
    (by simp) ?_ rfl ?_
  · by_contra gr
    exact wt ((by decide : ∀ i < 17, ¬ i ≤ 13 →
      gew [0,0,0,0,3,1,2,2,1,2,2,1,3,0,0,0] i = 0) _ o.card_lt gr)
  · intro t ht
    obtain rfl := mem_singleton.mp ht
    refine masse_rang (q := 5) _ _ (by omega) (fun x hx wt => ?_) m₂ (by decide)
    obtain ⟨ox, cx⟩ := mem_treffer.mp hx
    have := m₁ x ox cx
    by_contra n5
    exact wt ((by decide : ∀ i < 5, gew [0,0,0,0,3,1,2,2,1,2,2,1,3,0,0,0] i = 0) _ (by omega))
  · have DM : c Qᶜ ≠ M := fun e' => D (e' ▸ ML)
    rw [sdiff_singleton_eq_erase, sdiff_singleton_eq_erase, sdiff_singleton_eq_erase,
      erase_eq_of_notMem (s := {c Qᶜ}) (fun m => DM (mem_singleton.mp m).symm),
      card_erase_of_mem ML, card_erase_of_mem (LP ML), cP, hL, card_singleton,
      card_singleton, inter_singleton_of_notMem fun m => D (mem_erase.mp m).2, card_empty]
    decide +kernel

end Kern
