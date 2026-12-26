/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Anker52

/-! R₄(D₆) ≤ 16 and R₅(D₆) ≤ 20 from A(4,2), A(5,2) and R₃(D₆) ≤ 12.  A colouring of the full
cube is a system without anchors on the region `True`; the palette `P` may be smaller than the
ambient set of colours.  "Red" is the colour of the empty set, "blue" that of the full set. -/

open Finset
namespace Kern
variable {n m k : ℕ}

/-- No colouring of all subsets of `Fin m` with a palette of `p` colours avoids `D₆`. -/
def Voll (p m : ℕ) : Prop :=
  ∀ (k : ℕ) (c : Finset (Fin m) → Fin k) (P : Finset (Fin k)),
    Auf (fun _ => True) c P ∅ ∅ → P.card = p → False

theorem voll3 : Voll 3 12 := fun _ _ _ => drei12

/-- The statement for a palette contains the one for all colourings with `k` colours. -/
theorem Voll.raute (h : Voll k m) (c : Finset (Fin m) → Fin k) : Raute 6 c := by
  by_contra no
  exact h k c univ (Auf.wuerfel no) (by simp)

/-- **Above a set.**  If all colours but those of `M` are too few for the `m` points outside `S`,
a colour of `M` occurs on `S` or above. -/
theorem Auf.darueber {D : Finset (Fin n) → Prop} {c : Finset (Fin n) → Fin k}
    {P L H M : Finset (Fin k)} (h : Auf D c P L H) (A : Voll (P \ M).card m) {S : Finset (Fin n)}
    (dom : ∀ x, S ⊆ x → D x) (size : n = S.card + m) : ∃ x, S ⊆ x ∧ c x ∈ M := by
  by_contra! ex
  obtain ⟨e, out, _, _⟩ := koordinaten (n := m) (subset_univ S) (by simpa using size)
  have nx (z : Finset (Fin m)) := dom (S ∪ z.map e) subset_union_left
  refine A k (teil c S e) (P \ M) ?_ rfl
  exact {
    teilL := empty_subset _
    teilH := empty_subset _
    farben := fun z _ => mem_sdiff.mpr ⟨h.farben _ (nx z), ex _ subset_union_left⟩
    frei := fun a b _ _ eq s => h.frei _ _ (nx a) (nx b) eq (s.heben out fun z hz =>
      ⟨nx z, (hebung_ssub out).mpr hz.2.1, (hebung_ssub out).mpr hz.2.2⟩)
    unten := fun _ _ x => by simp at x
    oben := fun _ _ x => by simp at x
    beide := fun _ x => by simp at x }

/-! ### Both boundaries -/

section
variable {c : Finset (Fin n) → Fin k} {P : Finset (Fin k)}

/-- All singletons are red if A(p,2) holds with one point less. -/
theorem Auf.einer_rot {c : Finset (Fin (n+1)) → Fin k} (h : Auf (fun _ => True) c P ∅ ∅)
    (A : Anker P.card 2 n) (i : Fin (n+1)) : c {i} = c ∅ := by
  by_contra ne
  obtain ⟨e, out, _, _⟩ := koordinaten (n := n) (subset_univ ({i} : Finset (Fin (n+1))))
    (by simp [Nat.add_comm])
  refine A k _ P {c {i}, c ∅} (h.teilwuerfel out ?_ (fun z _ => ⟨trivial, h.farben _ trivial⟩)
    fun t ht => .inr ?_) rfl (card_pair ne)
  · exact insert_subset (h.farben _ trivial) (singleton_subset_iff.mpr (h.farben _ trivial))
  · rcases mem_insert.mp ht with rfl | ht
    · exact ⟨{i}, trivial, rfl, Subset.refl _⟩
    · exact ⟨∅, trivial, (mem_singleton.mp ht).symm, empty_subset _⟩

/-- Then red is absent from rank six on. -/
theorem Auf.rot_fehlt (h : Auf (fun _ => True) c P ∅ ∅) (E : ∀ i, c {i} = c ∅)
    {x : Finset (Fin n)} (gr : 6 ≤ x.card) : c x ≠ c ∅ := by
  intro eq
  obtain ⟨S, Sx, cS⟩ := exists_subset_card_eq gr
  refine h.frei ∅ x trivial trivial eq.symm (sechs_rang (j := 1) (S.image fun j => {j})
    (by rw [card_image_of_injective _ singleton_injective, cS]) fun g hg => ?_)
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hg
  refine ⟨card_singleton j, E j, trivial, by simp, ?_⟩
  exact Finset.ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr (Sx hj), fun e => by
    rw [← e, card_singleton] at gr; omega⟩

/-- Every four-set contains a pair that is not red. -/
theorem Auf.paar_nichtrot (h : Auf (fun _ => True) c P ∅ ∅) (A : Voll (P.card-1) m)
    (size : n = m+4) {T : Finset (Fin n)} (four : T.card = 4) :
    ∃ Q ⊆ T, Q.card = 2 ∧ c Q ≠ c ∅ := by
  by_contra! all
  obtain ⟨x, Tx, cx⟩ := h.darueber (M := {c ∅}) (S := T) (m := m)
    (by rwa [sdiff_singleton_eq_erase, card_erase_of_mem (h.farben _ trivial)])
    (fun _ _ => trivial) (by omega)
  refine h.frei ∅ x trivial trivial (mem_singleton.mp cx).symm
    (sechs_rang (j := 2) (powersetCard 2 T) (by rw [card_powersetCard, four]; rfl) fun g hg => ?_)
  obtain ⟨gT, cg⟩ := mem_powersetCard.mp hg
  refine ⟨cg, all g gT cg, trivial, empty_ssubset.mpr (card_pos.mp (by omega)), ?_⟩
  exact Finset.ssubset_iff_subset_ne.mpr ⟨gT.trans Tx, fun e => by
    have := card_le_card Tx
    rw [← e] at this
    omega⟩

/-- Two different colours other than red on subsets of a five-set contradict A(p-1,2). -/
theorem Auf.fuenf_einfarbig (h : Auf (fun _ => True) c P ∅ ∅) (E : ∀ i, c {i} = c ∅)
    (A : Anker (P.card-1) 2 m) (size : n = m+5) {W x y : Finset (Fin n)} (five : W.card = 5)
    (xW : x ⊆ W) (yW : y ⊆ W) (rx : c x ≠ c ∅) (ry : c y ≠ c ∅) : c x = c y := by
  by_contra ne
  obtain ⟨e, out, _, _⟩ := koordinaten (n := m) (subset_univ W)
    (by rw [card_univ, Fintype.card_fin]; omega)
  refine A k _ (P.erase (c ∅)) {c x, c y} (h.teilwuerfel out ?_ (fun z hz => ⟨trivial, ?_⟩)
    fun t ht => .inr ?_) (card_erase_of_mem (h.farben _ trivial)) (card_pair ne)
  · exact insert_subset (mem_erase.mpr ⟨rx, h.farben _ trivial⟩)
      (singleton_subset_iff.mpr (mem_erase.mpr ⟨ry, h.farben _ trivial⟩))
  · have := card_pos.mpr (ne_empty_iff_nonempty.mp hz)
    exact mem_erase.mpr ⟨h.rot_fehlt E (by rw [hebung_card out]; omega), h.farben _ trivial⟩
  · rcases mem_insert.mp ht with rfl | ht
    · exact ⟨x, trivial, rfl, xW⟩
    · exact ⟨y, trivial, (mem_singleton.mp ht).symm, yW⟩

/-- **The middle interval.**  All singletons are red and all dual singletons blue.  Between a
pair `X` that is not red and a dual pair `Y` that is not blue, red and blue avoid the inner ranks
four to `d-4`.  A weight list supported there excludes the remaining colours. -/
theorem Auf.mitte {d : ℕ} (h : Auf (fun _ => True) c P ∅ ∅) (E : ∀ i, c {i} = c ∅)
    (F : ∀ i, c {i}ᶜ = c univ) (size : n = d+4) (big : 4 ≤ d) {X Y : Finset (Fin n)}
    (cX : X.card = 2) (cY : Y.card = 2)
    (XY : X ⊆ Yᶜ) (rX : c X ≠ c ∅) (bY : c Yᶜ ≠ c univ) {w : List ℕ}
    (null : ∀ i < d, gew w i ≠ 0 → 4 ≤ i ∧ i + 4 ≤ d)
    (z : pruef 10000 (P.card-2) d 1 1 (({c X} : Finset (Fin k)) ∩ {c Yᶜ}).card false false w = true) :
    False := by
  have red {x : Finset (Fin n)} (gr : 6 ≤ x.card) : c x ≠ c ∅ := h.rot_fehlt E gr
  have blue {x : Finset (Fin n)} (kl : x.card + 6 ≤ n) : c x ≠ c univ := by
    have := (h.dual : Auf (fun _ => True) (Kern.dual c) P ∅ ∅).rot_fehlt
      (fun i => by simpa [Kern.dual] using F i) (x := xᶜ)
      (by rw [card_compl, Fintype.card_fin]; omega)
    simpa [Kern.dual] using this
  have cYc : Yᶜ.card = n-2 := by rw [card_compl, Fintype.card_fin, cY]
  obtain ⟨e, out, top, _⟩ := koordinaten (n := d) XY (by omega)
  have st : System (teil c X e) P {c X} {c Yᶜ} := h.einschraenken out
    (singleton_subset_iff.mpr (h.farben _ trivial)) (singleton_subset_iff.mpr (h.farben _ trivial))
    (fun _ _ => ⟨trivial, h.farben _ trivial⟩)
    (fun t ht => .inr ⟨X, trivial, (mem_singleton.mp ht).symm, Subset.refl _⟩)
    (fun t ht => .inr ⟨Yᶜ, trivial, (mem_singleton.mp ht).symm, top.subset⟩)
  have rb : c univ ≠ c ∅ := red (by rw [card_univ, Fintype.card_fin]; omega)
  have cQ : ((P.erase (c ∅)).erase (c univ)).card = P.card-2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨rb, h.farben _ trivial⟩),
      card_erase_of_mem (h.farben _ trivial)]
    omega
  have mem {x : Finset (Fin n)} (r : c x ≠ c ∅) (b : c x ≠ c univ) :
      c x ∈ (P.erase (c ∅)).erase (c univ) :=
    mem_erase.mpr ⟨b, mem_erase.mpr ⟨r, h.farben _ trivial⟩⟩
  refine st.ausschluss (Q := (P.erase (c ∅)).erase (c univ)) (u := 10000) (w := w)
    (g₁ := false) (g₂ := false) ?_ ?_ (fun x o wt => ?_) (by simp) (by simp) ?_
  · exact singleton_subset_iff.mpr (mem rX (blue (by omega)))
  · exact singleton_subset_iff.mpr (mem (red (by omega)) bY)
  · have := null _ o.card_lt wt
    have := hebung_card out x
    exact mem (red (by omega)) (blue (by omega))
  · rw [cQ, card_singleton, card_singleton]
    exact z

end

/-! ### The two values -/

private theorem ende {p m : ℕ} (A : Anker p 2 (m+3)) (V : Voll (p-1) m) {c : Finset (Fin (m+4)) → Fin k}
    {P : Finset (Fin k)} (h : Auf (fun _ => True) c P ∅ ∅) (cP : P.card = p) (big : 2 ≤ m) :
    (∀ i, c {i} = c ∅) ∧ (∀ i, c {i}ᶜ = c univ) ∧ ∃ X Y : Finset (Fin (m+4)), X.card = 2 ∧
      Y.card = 2 ∧ X ⊆ Yᶜ ∧ c X ≠ c ∅ ∧ c Yᶜ ≠ c univ := by
  subst cP
  have h' : Auf (fun _ => True) (dual c) P ∅ ∅ := h.dual
  have F (i) : c {i}ᶜ = c univ := by simpa [dual] using h'.einer_rot A i
  obtain ⟨T, _, cT⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (m+4)))) (n := 4) (by simp)
  obtain ⟨Y, _, cY, bY⟩ := h'.paar_nichtrot V rfl cT
  obtain ⟨S, SY, cS⟩ := exists_subset_card_eq (s := Yᶜ) (n := 4)
    (by rw [card_compl, Fintype.card_fin, cY]; omega)
  obtain ⟨X, XS, cX, rX⟩ := h.paar_nichtrot V rfl cS
  exact ⟨h.einer_rot A, F, X, Y, cX, cY, XS.trans SY, rX, by simpa [dual] using bY⟩

/-- Four colours on sixteen points, for any palette. -/
theorem voll4 : Voll 4 16 := by
  intro k c P h cP
  obtain ⟨E, F, X, Y, cX, cY, XY, rX, bY⟩ := ende (m := 12) anker42 voll3 h cP (by omega)
  by_cases same : c X = c Yᶜ
  · refine h.mitte (d := 12) E F rfl (by omega) cX cY XY rX bY (w := [0,0,0,1,1,1,1,1,0,0,0])
      (by decide) ?_
    rw [cP, same, inter_self, card_singleton]
    decide +kernel
  · refine h.mitte (d := 12) E F rfl (by omega) cX cY XY rX bY (w := [0,0,0,1,0,1,0,1,0,0,0])
      (by decide) ?_
    rw [cP, inter_singleton_of_notMem (by simpa using Ne.symm same), card_empty]
    decide +kernel

/-- Five colours on twenty points, for any palette. -/
theorem voll5 : Voll 5 20 := by
  intro k c P h cP
  obtain ⟨E, F, X, Y, cX, cY, XY, rX, bY⟩ := ende (m := 16) anker52 voll4 h cP (by omega)
  by_cases same : c X = c Yᶜ
  · -- All pairs that are not red have one colour, which also occurs on the dual pair `Y`.
    have uni {W x y : Finset (Fin 20)} (five : W.card ≤ 5) (xW : x ⊆ W) (yW : y ⊆ W)
        (rx : c x ≠ c ∅) (ry : c y ≠ c ∅) : c x = c y := by
      obtain ⟨W', WW, _, cW⟩ := exists_subsuperset_card_eq (subset_univ W) five (by simp)
      exact h.fuenf_einfarbig E (m := 15) (by rw [cP]; exact anker42) rfl cW (xW.trans WW)
        (yW.trans WW) rx ry
    obtain ⟨Z, ZY, cZ⟩ := exists_subset_card_eq (s := Yᶜ) (n := 17)
      (by rw [card_compl, Fintype.card_fin, cY]; omega)
    have h' : Auf (fun _ => True) (dual c) P ∅ ∅ := h.dual
    refine h'.graph17 cZ (fun _ _ _ _ => trivial) (c ∅) (.inr ⟨trivial, by simp [dual]⟩)
      (fun S _ cS => ?_) (fun Q _ cQ rQ => .inr ⟨Y, trivial, ?_, ?_⟩) (fun Q T QT _ cQ cT rQ => ?_)
    · simpa [dual] using h.paar_nichtrot (m := 16) (by rw [cP]; exact voll4) rfl cS
    · exact ZY
    · simp only [dual, compl_compl] at rQ ⊢
      rw [← same]
      exact uni (W := X ∪ Q) ((card_union_le _ _).trans (by omega)) subset_union_left
        subset_union_right rX rQ
    · simp only [dual, compl_compl] at rQ ⊢
      by_contra! no
      exact no.2 (uni (W := T) (by omega) (Subset.refl _) QT no.1 rQ)
  · -- Weight certificate for the remaining colours.
    refine h.mitte (d := 16) E F rfl (by omega) cX cY XY rX bY
      (w := [0,0,0,6,1,4,3,3,3,4,1,6,0,0,0]) (by decide) ?_
    rw [cP, inter_singleton_of_notMem (by simpa using Ne.symm same), card_empty]
    decide +kernel

/-- R₄(D₆) ≤ 16. -/
theorem vier16 : ∀ c : Finset (Fin 16) → Fin 4, Raute 6 c := voll4.raute

/-- R₅(D₆) ≤ 20. -/
theorem fuenf20 : ∀ c : Finset (Fin 20) → Fin 5, Raute 6 c := voll5.raute

/-- Four remaining colours: one of `M` occurs on or above every nonempty set missing 16 points. -/
theorem Auf.sechzehn_darueber {c : Finset (Fin n) → Fin k} {P L M : Finset (Fin k)}
    (h : Auf Nichtleer c P L ∅) (four : (P \ M).card = 4) {S : Finset (Fin n)}
    (ne : Nichtleer S) (size : n = S.card + 16) : ∃ x, S ⊆ x ∧ c x ∈ M :=
  h.darueber (by rw [four]; exact voll4) (fun _ Sx e => ne (subset_empty.mp (e ▸ Sx))) size

/-- Five remaining colours: one of `M` occurs on or above every nonempty set missing 20 points. -/
theorem Auf.zwanzig_darueber {c : Finset (Fin n) → Fin k} {P L M : Finset (Fin k)}
    (h : Auf Nichtleer c P L ∅) (five : (P \ M).card = 5) {S : Finset (Fin n)}
    (ne : Nichtleer S) (size : n = S.card + 20) : ∃ x, S ⊆ x ∧ c x ∈ M :=
  h.darueber (by rw [five]; exact voll5) (fun _ Sx e => ne (subset_empty.mp (e ▸ Sx))) size

end Kern
