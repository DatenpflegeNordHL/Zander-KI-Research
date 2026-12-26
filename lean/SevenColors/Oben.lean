/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Anker

/-! The upper boundary of a colouring of the nonempty subsets of `Fin n`.
`c univ` is the top colour, called "blue" below.  A dual singleton is `{j}ᶜ`, a dual pair `Qᶜ`
with `Q.card = 2`.  Number of colours, number of anchors and dimension are parameters. -/

open Finset
namespace Kern
variable {n m k : ℕ}

/-- The nonempty sets: the region of `Anker`. -/
abbrev Nichtleer (x : Finset (Fin n)) : Prop := x ≠ ∅

theorem univ_nichtleer (pos : 0 < n) : Nichtleer (univ : Finset (Fin n)) := fun e => by
  have := congrArg card e
  simp at this
  omega

theorem compl_nichtleer {Q : Finset (Fin n)} (lt : Q.card < n) : Nichtleer Qᶜ := fun e => by
  have := congrArg card e
  rw [card_compl, Fintype.card_fin, card_empty] at this
  omega

/-! ### Restriction including the new top -/

/-- Like `Auf.einschraenken`, for the half-open interval: the top of the subcube stays, its
bottom is dropped.  The result has the shape required by `Anker`. -/
theorem Auf.teilwuerfel {D : Finset (Fin n) → Prop} {c : Finset (Fin n) → Fin k}
    {P L H P' L' : Finset (Fin k)} (h : Auf D c P L H) {X : Finset (Fin n)} {e : Fin m ↪ Fin n}
    (out : ∀ i, e i ∉ X) (LP : L' ⊆ P')
    (dom : ∀ z, Nichtleer z → D (X ∪ z.map e) ∧ c (X ∪ z.map e) ∈ P')
    (lo : ∀ t ∈ L', t ∈ L ∨ ∃ g, D g ∧ c g = t ∧ g ⊆ X) :
    Auf Nichtleer (teil c X e) P' L' ∅ where
  teilL := LP
  teilH := empty_subset _
  farben z hz := (dom z hz).2
  frei a b ha hb eq s := h.frei _ _ (dom a ha).1 (dom b hb).1 eq
    (s.heben out fun z hz => ⟨(dom z hz.1).1, (hebung_ssub out).mpr hz.2.1, (hebung_ssub out).mpr hz.2.2⟩)
  unten b hb mem s := by
    rcases lo _ mem with old | ⟨g, Dg, cg, gX⟩
    · exact h.unten _ (dom b hb).1 old
        (s.heben out fun z hz => ⟨(dom z hz.1).1, (hebung_ssub out).mpr hz.2⟩)
    · refine h.frei g _ Dg (dom b hb).1 cg ?_
      rw [cg]
      refine s.heben out fun z hz => ⟨(dom z hz.1).1, gX.trans_ssubset ?_, (hebung_ssub out).mpr hz.2⟩
      have := (hebung_ssub out (a := ∅) (b := z)).mpr
        (empty_ssubset.mpr (ne_empty_iff_nonempty.mp hz.1))
      simpa using this
  oben a _ x := by simp at x
  beide t _ x := by simp at x

/-- A smaller case applies below `Y` once every nonempty subset of `Y` has a colour in `P'`. -/
theorem Auf.unter_menge {c : Finset (Fin n) → Fin k} {P L P' : Finset (Fin k)}
    (h : Auf Nichtleer c P L ∅) {Y : Finset (Fin n)} (LP : L ⊆ P')
    (dom : ∀ x, Nichtleer x → x ⊆ Y → c x ∈ P') (A : Anker P'.card L.card Y.card) : False := by
  obtain ⟨e, out, top, _⟩ := koordinaten (n := Y.card) (empty_subset Y) (by simp)
  have ne (z : Finset (Fin Y.card)) (hz : Nichtleer z) : Nichtleer (∅ ∪ z.map e) := by
    simpa [Nichtleer] using hz
  refine A k _ P' L (h.teilwuerfel out LP (fun z hz => ⟨ne z hz, dom _ (ne z hz) ?_⟩)
    fun t ht => .inl ht) rfl rfl
  exact ((hebung_sub out).mpr (subset_univ z)).trans top.subset

/-- The open interval from the empty set to `Y`; hits at or above `Y` give upper anchors. -/
theorem Auf.bis {c : Finset (Fin n) → Fin k} {P L H' : Finset (Fin k)}
    (h : Auf Nichtleer c P L ∅) {Y : Finset (Fin n)} (size : Y.card = m)
    (hi : ∀ t ∈ H', ∃ g, Nichtleer g ∧ c g = t ∧ Y ⊆ g) :
    ∃ e : Fin m ↪ Fin n, ∅ ∪ univ.map e = Y ∧ System (teil c ∅ e) P L H' := by
  have ne {x : Finset (Fin n)} (a : ∅ ⊂ x) : Nichtleer x :=
    ne_empty_iff_nonempty.mpr (empty_ssubset.mp a)
  obtain ⟨e, _, top, st⟩ := h.intervall (n := m) (P' := P) (L' := L) (H' := H') (empty_subset Y)
    (by simp [size]) h.teilL (fun t ht => by
      obtain ⟨g, a, rfl, _⟩ := hi t ht
      exact h.farben g a) (fun x a _ => ⟨ne a, h.farben x (ne a)⟩) (fun t ht => .inl ht)
    (fun t ht => .inr (hi t ht))
  exact ⟨e, top, st⟩

/-! ### Six sets below the top -/

/-- Six dual sets of one size are pairwise incomparable. -/
theorem sechs_dual {c : Finset (Fin n) → Fin k} {t : Fin k} {Q : Finset (Fin n) → Prop} {j : ℕ}
    (G : Finset (Finset (Fin n))) (six : G.card = 6)
    (hG : ∀ g ∈ G, g.card = j ∧ c gᶜ = t ∧ Q gᶜ) : Sechs c t Q := by
  refine ⟨G.image (·ᶜ), by rw [card_image_of_injective _ compl_injective, six], ?_, ?_⟩
  · intro x hx
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hx
    exact (hG g hg).2
  · intro x hx y hy ne sub
    obtain ⟨a, ha, rfl⟩ := mem_image.mp (mem_coe.mp hx)
    obtain ⟨b, hb, rfl⟩ := mem_image.mp (mem_coe.mp hy)
    exact ne (by rw [eq_of_subset_of_card_le (compl_subset_compl.mp sub)
      (by rw [(hG a ha).1, (hG b hb).1])])

/-- All dual singletons have the top colour. -/
def EinerOben (c : Finset (Fin n) → Fin k) : Prop := ∀ j, c {j}ᶜ = c univ

/-- All dual pairs inside `T` have the top colour. -/
def PaareOben (c : Finset (Fin n) → Fin k) (T : Finset (Fin n)) : Prop :=
  ∀ Q, Q ⊆ T → Q.card = 2 → c Qᶜ = c univ

private theorem unter_univ {Q : Finset (Fin n)} (pos : 0 < Q.card) : Qᶜ ⊂ univ :=
  ssubset_univ_iff.mpr fun e => by
    have : Q = ∅ := by rw [← compl_compl Q, e, compl_univ]
    simp [this] at pos

/-- Six dual singletons of the top colour avoiding `x`. -/
theorem EinerOben.sechs {c : Finset (Fin n) → Fin k} (E : EinerOben c) {x : Finset (Fin n)}
    (small : x.card + 6 ≤ n) :
    Sechs c (c univ) fun y => Nichtleer y ∧ x ⊂ y ∧ y ⊂ univ := by
  obtain ⟨S, Sx, cS⟩ := exists_subset_card_eq (s := xᶜ) (n := 6)
    (by rw [card_compl, Fintype.card_fin]; omega)
  refine sechs_dual (j := 1) (S.image fun j => {j})
    (by rw [card_image_of_injective _ singleton_injective, cS]) ?_
  intro g hg
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hg
  have jx : j ∉ x := mem_compl.mp (Sx hj)
  refine ⟨card_singleton j, E j, compl_nichtleer (by rw [card_singleton]; omega), ?_,
    unter_univ (by simp)⟩
  refine Finset.ssubset_iff_subset_ne.mpr ⟨fun a ha => ?_, fun e => ?_⟩
  · simp only [mem_compl, mem_singleton]
    rintro rfl
    exact jx ha
  · have := congrArg card e
    rw [card_compl, Fintype.card_fin, card_singleton] at this
    omega

/-- Then the top colour is no lower anchor. -/
theorem EinerOben.kein_anker {c : Finset (Fin n) → Fin k} {P L : Finset (Fin k)}
    (E : EinerOben c) (h : Auf Nichtleer c P L ∅) (big : 6 ≤ n) : c univ ∉ L := fun a =>
  h.unten univ (univ_nichtleer (by omega)) a
    ((E.sechs (x := ∅) (by simpa using big)).mono fun _ hy => ⟨hy.1, hy.2.2⟩)

/-- Then the top colour is absent from the nonempty sets missing at least six points. -/
theorem EinerOben.fehlt {c : Finset (Fin n) → Fin k} {P L : Finset (Fin k)}
    (E : EinerOben c) (h : Auf Nichtleer c P L ∅) {x : Finset (Fin n)} (ne : Nichtleer x)
    (small : x.card + 6 ≤ n) : c x ≠ c univ := fun e =>
  h.frei x univ ne (univ_nichtleer (by omega)) e (by rw [e]; exact E.sechs small)

/-- If all dual pairs in a four-set `T` have the top colour, it is absent from the nonempty
sets avoiding `T`.  Nothing is assumed on the dual singletons. -/
theorem PaareOben.fehlt {c : Finset (Fin n) → Fin k} {P L : Finset (Fin k)}
    {T : Finset (Fin n)} (E : PaareOben c T) (h : Auf Nichtleer c P L ∅) (four : T.card = 4)
    {x : Finset (Fin n)} (ne : Nichtleer x) (off : x ⊆ Tᶜ) : c x ≠ c univ := by
  intro e
  have cx := card_le_card off
  have pos := card_pos.mpr (ne_empty_iff_nonempty.mp ne)
  rw [card_compl, Fintype.card_fin, four] at cx
  refine h.frei x univ ne (univ_nichtleer (by omega)) e ?_
  rw [e]
  refine sechs_dual (j := 2) (T.powersetCard 2) (by rw [card_powersetCard, four]; rfl) ?_
  intro Q hQ
  obtain ⟨QT, cQ⟩ := mem_powersetCard.mp hQ
  refine ⟨cQ, E Q QT cQ, compl_nichtleer (by omega), ?_, unter_univ (by omega)⟩
  refine Finset.ssubset_iff_subset_ne.mpr ⟨off.trans (compl_subset_compl.mpr QT), fun e => ?_⟩
  have := congrArg card e
  rw [card_compl, Fintype.card_fin, cQ] at this
  omega

/-! ### The three steps of the descent -/

/-- **Dual singleton.**  One of a colour other than the top colour leaves `m` free points, the
same lower anchors and two upper anchors. -/
theorem Auf.einer {c : Finset (Fin (m+1)) → Fin k} {P L : Finset (Fin k)}
    (h : Auf Nichtleer c P L ∅) (pos : 0 < m)
    (A : ∀ q ∈ P, q ≠ c univ → Aus P.card m L.card 2 (L ∩ {q, c univ}).card) :
    EinerOben c := by
  intro j
  by_contra ne
  have nj : Nichtleer ({j}ᶜ : Finset (Fin (m+1))) := compl_nichtleer (by rw [card_singleton]; omega)
  obtain ⟨e, _, st⟩ := h.bis (m := m) (Y := {j}ᶜ) (H' := {c {j}ᶜ, c univ})
    (by rw [card_compl, Fintype.card_fin, card_singleton]; omega) (fun t ht => by
      rcases mem_insert.mp ht with rfl | ht
      · exact ⟨_, nj, rfl, Subset.refl _⟩
      · exact ⟨univ, univ_nichtleer (by omega), (mem_singleton.mp ht).symm, subset_univ _⟩)
  exact A _ (h.farben _ nj) ne k _ P L _ st rfl rfl (card_pair ne) rfl

/-- **Dual pair.**  If all dual singletons have the top colour and a dual pair does not, the
top colour lies only on the last three inner ranks below the pair. -/
theorem Auf.paar {c : Finset (Fin (m+2)) → Fin k} {P L : Finset (Fin k)}
    (h : Auf Nichtleer c P L ∅) (big : 4 ≤ m) (E : EinerOben c) {p : ℕ} (cP : P.card = p+1)
    {Q : Finset (Fin (m+2))} (two : Q.card = 2)
    (A : AusRand p m L.card 1 (L ∩ {c Qᶜ}).card 3) : c Qᶜ = c univ := by
  by_contra ne
  have qL := E.kein_anker h (by omega)
  have nu : Nichtleer (univ : Finset (Fin (m+2))) := univ_nichtleer (by omega)
  have nQ : Nichtleer Qᶜ := compl_nichtleer (by omega)
  obtain ⟨e, _, st⟩ := h.bis (m := m) (Y := Qᶜ) (H' := {c Qᶜ})
    (by rw [card_compl, Fintype.card_fin, two]; omega)
    (fun t ht => ⟨_, nQ, (mem_singleton.mp ht).symm, Subset.refl _⟩)
  have er : ({c Qᶜ} : Finset (Fin k)).erase (c univ) = {c Qᶜ} :=
    erase_eq_of_notMem (by simpa using Ne.symm ne)
  refine A k _ P L _ (c univ) st (h.farben _ nu) (fun x ox cx => ?_)
    (by rw [card_erase_of_mem (h.farben _ nu), cP]; rfl) (by rw [erase_eq_of_notMem qL])
    (by rw [er, card_singleton]) (by rw [er, erase_eq_of_notMem qL])
  by_contra small
  refine E.fehlt h (x := ∅ ∪ x.map e) ?_ ?_ cx
  · simpa [Nichtleer] using ox.1
  · rw [empty_union, card_map]; omega

/-- **Dual four-set.**  If the top colour is no lower anchor and one colour less is excluded
in dimension `m`, every four-set contains a dual pair of another colour. -/
theorem Auf.vierer {c : Finset (Fin (m+4)) → Fin k} {P L : Finset (Fin k)}
    (h : Auf Nichtleer c P L ∅) (qL : c univ ∉ L) {p : ℕ} (cP : P.card = p+1)
    (A : Anker p L.card m) {T : Finset (Fin (m+4))} (four : T.card = 4) :
    ∃ Q, Q ⊆ T ∧ Q.card = 2 ∧ c Qᶜ ≠ c univ := by
  by_contra! E
  have E : PaareOben c T := E
  refine h.unter_menge (Y := Tᶜ) (P' := P.erase (c univ))
    (fun t ht => mem_erase.mpr ⟨fun e => qL (e ▸ ht), h.teilL ht⟩)
    (fun x ne off => mem_erase.mpr ⟨E.fehlt h four ne off, h.farben x ne⟩) ?_
  rw [card_erase_of_mem (h.farben _ (univ_nichtleer (by omega))), cP, card_compl,
    Fintype.card_fin, four]
  exact A

/-- **Descent.**  The three steps together.  The overlap in `E` is the actual one, so a caller
may use what is known about the top colour. -/
theorem Auf.abstieg {c : Finset (Fin (m+4)) → Fin k} {P L : Finset (Fin k)}
    (h : Auf Nichtleer c P L ∅) (big : 2 ≤ m) {p : ℕ} (cP : P.card = p+1)
    (E : ∀ q ∈ P, q ≠ c univ → Aus (p+1) (m+3) L.card 2 (L ∩ {q, c univ}).card)
    (R : ∀ s ≤ 1, AusRand p (m+2) L.card 1 s 3) (A : Anker p L.card m) : False := by
  have E := h.einer (m := m+3) (by omega) (by rwa [cP])
  obtain ⟨T, _, four⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (m+4)))) (n := 4) (by simp)
  obtain ⟨Q, _, two, ne⟩ := h.vierer (E.kein_anker h (by omega)) cP A four
  exact ne (h.paar (m := m+2) (by omega) E cP two
    (R _ ((card_le_card inter_subset_right).trans (card_singleton _).le)))

/-- The top colour as the only upper anchor on the open cube. -/
theorem Auf.oberste {c : Finset (Fin n) → Fin k} {P L : Finset (Fin k)}
    (h : Auf Nichtleer c P L ∅) (pos : 0 < n)
    (A : Aus P.card n L.card 1 (L ∩ {c univ}).card) : False := by
  obtain ⟨e, _, st⟩ := h.bis (m := n) (Y := univ) (H' := {c univ}) (by simp)
    (fun t ht => ⟨univ, univ_nichtleer pos, (mem_singleton.mp ht).symm, subset_univ _⟩)
  exact A k _ P L _ st rfl rfl (card_singleton _) rfl

end Kern
