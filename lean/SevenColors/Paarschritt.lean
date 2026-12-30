/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Dreier

open Finset
namespace Kern

/-- **From three upper anchors to two.**  The intervals below a dual pair (`drei`), below a dual
four-set (`zwei`) and below a dual seven-set (`sieben`) are excluded.  Here the upper anchors need
not be actual hits, unlike in `Auf.einer_oben`; the count on twenty points is the same. -/
theorem Aus.zwei_oben {m p l : ℕ} (gross : 13 ≤ m) (drei : ∀ s, Aus (p+2) (m+5) l 3 s)
    (zwei : ∀ s, Aus (p+1) (m+3) l 2 s) (sieben : Anker p l m) (s : ℕ) :
    Aus (p+2) (m+7) l 2 s := by
  intro k c P L H h hP hL hH _
  obtain ⟨a, b, ab, rfl⟩ := card_eq_two.mp hH
  have cc (x : Finset (Fin (m+7))) : xᶜ.card = m + 7 - x.card := by
    rw [card_compl, Fintype.card_fin]
  let e : Fin 20 ↪ Fin (m+7) := Fin.castLEEmb (by omega)
  let g := fun z : Finset (Fin 20) => (z.map e)ᶜ
  have cg (z) : (g z).card = m + 7 - z.card := by rw [cc, card_map]
  have og {z : Finset (Fin 20)} (z0 : 0 < z.card) (z7 : z.card ≤ 7) : Offen (g z) :=
    offen_iff.mpr (by rw [cg]; omega)
  have unter {x z : Finset (Fin 20)} (s : x ⊆ z) : g z ⊆ g x :=
    compl_subset_compl.mpr (map_subset_map.mpr s)
  -- six dual sets of one rank inside `w`, seen from below
  have sechser {t : Fin k} {r : ℕ} (r0 : 0 < r) {w : Finset (Fin 20)} (rw' : r < w.card)
      (w7 : w.card ≤ 7) (G : Finset (Finset (Fin 20))) (cG : G.card = 6)
      (hG : ∀ z ∈ G, (z ⊆ w ∧ z.card = r) ∧ c (g z) = t) :
      Sechs c t fun y => Offen y ∧ g w ⊂ y := by
    refine sechs_dual (j := r) (G.image (·.map e))
      (by rw [card_image_of_injective _ (map_injective e), cG]) ?_
    intro y hy
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    obtain ⟨⟨zw, cz⟩, tz⟩ := hG z hz
    refine ⟨by rw [card_map, cz], tz, og (by omega) (by omega),
      Finset.ssubset_iff_subset_ne.mpr ⟨unter zw, fun e' => ?_⟩⟩
    have := congrArg card e'
    change (g w).card = (g z).card at this
    rw [cg, cg] at this
    omega
  refine zwanzig (c := fun z => c (g z)) (a := a) (b := b) ?_ ?_ ?_
  · -- no third colour on a dual pair
    intro x cx
    by_contra! no
    have ox := og (z := x) (by omega) (by omega)
    have fresh : c (g x) ∉ ({a, b} : Finset (Fin k)) := by simp [no.1, no.2]
    obtain ⟨_, _, _, st⟩ := h.ausschnitt (n := m+5) (L' := L) (H' := insert (c (g x)) {a, b})
      (empty_subset (g x)) (by rw [cg, cx, card_empty]; omega) (fun t ht => .inl ht)
      (fun t ht => by
        rcases mem_insert.mp ht with rfl | ht
        · exact .inr ⟨_, ox, rfl, Subset.refl _⟩
        · exact .inl ht)
    exact drei _ k _ _ _ _ st hP hL (by rw [card_insert_of_notMem fresh, hH]) rfl
  · -- one of the two upper anchors is bounded on every dual seven-set
    intro w cw
    have ex : ∃ t ∈ ({a, b} : Finset (Fin k)),
        t ∈ L ∨ ∃ Y, Offen Y ∧ Y ⊆ g w ∧ c Y = t := by
      by_contra! no
      obtain ⟨e', out, top, _⟩ := koordinaten (n := m) (empty_subset (g w))
        (by rw [cg, cw, card_empty]; omega)
      have inn (z : Finset (Fin m)) : ∅ ∪ z.map e' ⊆ g w :=
        ((hebung_sub out).mpr (subset_univ z)).trans top.subset
      have off (z : Finset (Fin m)) (z0 : z ≠ ∅) : Offen (∅ ∪ z.map e') := by
        refine ⟨by simpa using z0, fun eq => ?_⟩
        have := card_le_card (inn z)
        rw [eq, card_univ, Fintype.card_fin, cg, cw] at this
        omega
      refine sieben k _ (P \ {a, b}) L (h.teilwuerfel out (fun t ht => mem_sdiff.mpr
        ⟨h.teilL ht, fun tH => (no t tH).1 ht⟩) (fun z z0 => ⟨off z z0, mem_sdiff.mpr
          ⟨h.farben _ (off z z0), fun tH => (no _ tH).2 _ (off z z0) (inn z) rfl⟩⟩)
        fun t ht => .inl ht) ?_ hL
      rw [card_sdiff_of_subset h.teilH, hP, hH]
      rfl
    obtain ⟨t, tH, tL⟩ := ex
    refine ⟨t, by simpa using tH, fun r hr => ?_⟩
    by_contra! big
    obtain ⟨G, Gs, cG⟩ := exists_subset_card_eq (Nat.succ_le_of_lt big)
    have six := sechser (t := t) (r := r) (by omega) (w := w) (by omega) (by omega) G cG
      fun z hz => by
        obtain ⟨a, b⟩ := mem_filter.mp (Gs hz)
        exact ⟨mem_powersetCard.mp a, b⟩
    rcases tL with l | ⟨Y, oY, Yw, rfl⟩
    · exact h.beide t l tH (six.mono fun y hy => hy.1)
    · exact h.oben Y oY tH (six.mono fun y hy => ⟨hy.1, Yw.trans_ssubset hy.2⟩)
  · -- a dual four-set with six pairs of one anchor colour has the other one
    intro s t hst F cF all
    have hs : s ∈ ({a, b} : Finset (Fin k)) := by simp; tauto
    have ht : t ∈ ({a, b} : Finset (Fin k)) := by simp; tauto
    have st : t ≠ s := by
      rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Ne.symm ab
      · exact ab
    have six := sechser (t := s) (r := 2) (by omega) (w := F) (by omega) (by omega)
      (powersetCard 2 F) (by rw [card_powersetCard, cF]; rfl) fun z hz =>
        ⟨mem_powersetCard.mp hz, all z (mem_powersetCard.mp hz).1 (mem_powersetCard.mp hz).2⟩
    have sL : s ∉ L := fun l => h.beide s l hs (six.mono fun y hy => hy.1)
    have fehlt (x) (ox : Offen x) (xF : x ⊆ g F) : c x ≠ s := by
      rintro rfl
      exact h.oben x ox hs (six.mono fun y hy => ⟨hy.1, xF.trans_ssubset hy.2⟩)
    have oF := og (z := F) (by omega) (by omega)
    have inP {x} (ox : Offen x) (xF : x ⊆ g F) : c x ∈ P.erase s :=
      mem_erase.mpr ⟨fehlt x ox xF, h.farben x ox⟩
    by_contra E
    obtain ⟨_, _, _, sys⟩ := h.intervall (n := m+3) (P' := P.erase s) (L' := L)
      (H' := {c (g F), t}) (empty_subset (g F)) (by rw [cg, cF, card_empty]; omega)
      (fun l hl => mem_erase.mpr ⟨fun e => sL (e ▸ hl), h.teilL hl⟩)
      (insert_subset (inP oF (Subset.refl _))
        (singleton_subset_iff.mpr (mem_erase.mpr ⟨st, h.teilH ht⟩)))
      (fun x x0 xF => ⟨offen_zwischen x0 xF, inP (offen_zwischen x0 xF) xF.subset⟩)
      (fun l hl => .inl hl) (fun l hl => by
        rcases mem_insert.mp hl with rfl | hl
        · exact .inr ⟨_, oF, rfl, Subset.refl _⟩
        · exact .inl (mem_singleton.mp hl ▸ ht))
    exact zwei _ k _ _ _ _ sys (by rw [card_erase_of_mem (h.teilH hs), hP]; rfl) hL
      (card_pair E) rfl

/-- **P(k,2)** from P(k,3), P(k-1,2) and A(k-2,4), with `k = q+4 ≥ 7`. -/
theorem paar_zwei {q : ℕ} (gross : 3 ≤ q) (p3 : ∀ s, Aus (q+4) (4*q+8) 4 3 s)
    (p2 : ∀ s, Aus (q+3) (4*q+6) 4 2 s) (a : Anker (q+2) 4 (4*q+3)) (s : ℕ) :
    Aus (q+4) (4*q+10) 4 2 s :=
  Aus.zwei_oben (m := 4*q+3) (p := q+2) (by omega) p3 p2 a s

/-- **A(k,4)** from P(k,3), P(k-1,2), A(k-1,4) and A(k-2,4), with `k = q+4 ≥ 7`.  P(k,2) is not
needed: `Auf.einer_oben` treats the nonblue dual singleton directly. -/
theorem Anker.vier {q : ℕ} (gross : 3 ≤ q) (p3 : ∀ s, Aus (q+4) (4*q+8) 4 3 s)
    (p2 : ∀ s, Aus (q+3) (4*q+6) 4 2 s) (a1 : Anker (q+3) 4 (4*q+7))
    (a2 : Anker (q+2) 4 (4*q+3)) : Anker (q+4) 4 (4*q+11) := fun _ _ _ _ st hP hL =>
  st.elf (m := 4*q+3) (p := q+2) (by omega) hP (by rw [hL]; exact a1) (by rw [hL]; exact p2)
    (by rw [hL]; exact a2)
    (st.einer_oben (m := 4*q+3) (p := q+2) (by omega) hP (by rw [hL]; exact p3)
      (by rw [hL]; exact p2) (by rw [hL]; exact a2))

/-- P(k,2) and A(k,4) for every `k = q+3 ≥ 6`, if P(k,3) holds for every `k ≥ 8`. -/
theorem paar_alle (h : ∀ q, 5 ≤ q → ∀ s, Aus (q+3) (4*q+4) 4 3 s) :
    ∀ q, 3 ≤ q → (∀ s, Aus (q+3) (4*q+6) 4 2 s) ∧ Anker (q+3) 4 (4*q+7) := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro three
    rcases (by omega : q = 3 ∨ 4 ≤ q) with rfl | four
    · exact ⟨sechs18, anker64⟩
    obtain ⟨r, rfl⟩ : ∃ r, q = r+1 := ⟨q-1, by omega⟩
    have old := ih r (by omega) (by omega)
    have p3 : ∀ s, Aus (r+4) (4*r+8) 4 3 s := by
      rcases (by omega : r = 3 ∨ 4 ≤ r) with rfl | big
      · exact sieben20voll
      · exact h (r+1) (by omega)
    have a2 : Anker (r+2) 4 (4*r+3) := by
      rcases (by omega : r = 3 ∨ 4 ≤ r) with rfl | big
      · exact anker54
      · obtain ⟨t, rfl⟩ : ∃ t, r = t+1 := ⟨r-1, by omega⟩
        exact (ih t (by omega) (by omega)).2
    exact ⟨paar_zwei (by omega) p3 old.1 a2, Anker.vier (by omega) p3 old.1 old.2 a2⟩

/-- **`Rₖ(D₅) = Rₖ(D₆) = 4k` for every `k`**, under two hypotheses that are only assumed here: the finite exclusion
`Lokal25b` and P(k,3), four lower and three upper anchors in dimension `4k-8`, for every
`k = q+3 ≥ 8`. -/
theorem formel_paar (lokal : Lokal25b) (h : ∀ q, 5 ≤ q → ∀ s, Aus (q+3) (4*q+4) 4 3 s) (k : ℕ) :
    IsLeast (dimensionen k 5) (4*k) ∧ IsLeast (dimensionen k 6) (4*k) :=
  formel4 lokal (fun q five => (paar_alle h q (by omega)).2) k

end Kern
