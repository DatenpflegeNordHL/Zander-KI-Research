/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Ramsey45
import SevenColors.Anker52

/-! From two anchors to the diagonal.

A colouring of the full cube on `4m` points without `D₆` has all singletons in the colour of the
empty set ("red") and all dual singletons in the colour of the full set ("blue").  At most one
further colour `C` occurs on ranks up to five, and one colour `D` on the last ranks.
* `C = D`: six intervals of dimension `4m-12` with pairwise incomparable members lie between two
  hits, so one of them avoids `C`; red and blue are missing there as well.
* `C ≠ D`, four or five colours: a chain weight between a `C` pair and a dual `D` pair.
* at least 23 points: double counting of pairs, triples and five-sets (red five-sets are
  treated by `Auf.fuenfer_rot`). -/

open Finset
namespace Kern
variable {n k : ℕ}

theorem voll_null (n : ℕ) : Voll 0 n := fun k c P h e => by
  have := h.farben ∅ trivial
  rw [card_eq_zero.mp e] at this
  simp at this

/-- A set of `Finset (Fin n)` is determined up to `⊂` by inclusion and size. -/
theorem echt {a b : Finset (Fin n)} (s : a ⊆ b) (lt : a.card < b.card) : a ⊂ b :=
  Finset.ssubset_iff_subset_ne.mpr ⟨s, fun e => by rw [e] at lt; omega⟩

section
variable {c : Finset (Fin n) → Fin k} {P : Finset (Fin k)}

/-- An antichain of one colour strictly between two hits has at most five members. -/
theorem Auf.breite (h : Auf (fun _ => True) c P ∅ ∅) {a b : Finset (Fin n)} (eq : c a = c b)
    (F : Finset (Finset (Fin n))) (hF : ∀ x ∈ F, c x = c a ∧ a ⊂ x ∧ x ⊂ b)
    (anti : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n)))) : F.card ≤ 5 := by
  by_contra! big
  obtain ⟨G, GF, six⟩ := exists_subset_card_eq (show 6 ≤ F.card from big)
  exact h.frei a b trivial trivial eq ⟨G, six, fun x hx => ⟨(hF x (GF hx)).1, trivial,
    (hF x (GF hx)).2⟩, anti.subset (coe_subset.mpr GF)⟩

/-- The same on one rank. -/
theorem Auf.breite_rang (h : Auf (fun _ => True) c P ∅ ∅) {a b : Finset (Fin n)} {j : ℕ}
    (eq : c a = c b) (F : Finset (Finset (Fin n)))
    (hF : ∀ x ∈ F, c x = c a ∧ a ⊆ x ∧ x ⊆ b ∧ x.card = j) (aj : a.card < j) (jb : j < b.card) :
    F.card ≤ 5 :=
  h.breite eq F (fun x hx => by
    obtain ⟨e, p, q, r⟩ := hF x hx
    exact ⟨e, echt p (by omega), echt q (by omega)⟩) fun x hx y hy ne s =>
      ne (eq_of_subset_of_card_le s (by rw [(hF x hx).2.2.2, (hF y hy).2.2.2]))

/-- A closed interval whose colours lie in `P'` is no smaller counterexample. -/
theorem Auf.voll_intervall (h : Auf (fun _ => True) c P ∅ ∅) {X Y : Finset (Fin n)} (XY : X ⊆ Y)
    {m : ℕ} (size : Y.card = X.card + m) {P' : Finset (Fin k)}
    (dom : ∀ x, X ⊆ x → x ⊆ Y → c x ∈ P') (V : Voll P'.card m) : False := by
  obtain ⟨e, out, top, _⟩ := koordinaten XY size
  refine V k (teil c X e) P' ?_ rfl
  exact {
    teilL := empty_subset _
    teilH := empty_subset _
    farben := fun z _ => dom _ subset_union_left
      (((hebung_sub out).mpr (subset_univ z)).trans top.subset)
    frei := fun a b _ _ eq s => h.frei _ _ trivial trivial eq (s.heben out fun z hz =>
      ⟨trivial, (hebung_ssub out).mpr hz.2.1, (hebung_ssub out).mpr hz.2.2⟩)
    unten := fun _ _ x => by simp at x
    oben := fun _ _ x => by simp at x
    beide := fun _ x => by simp at x }

/-- Two colours of `P'` at or below `X`, and all colours strictly above `X` in `P'`. -/
theorem Auf.zwei_anker (h : Auf (fun _ => True) c P ∅ ∅) {X p q : Finset (Fin n)} {m : ℕ}
    (size : n = X.card + m) (pX : p ⊆ X) (qX : q ⊆ X) (ne : c p ≠ c q) {P' : Finset (Fin k)}
    (pP : c p ∈ P') (qP : c q ∈ P') (dom : ∀ x, X ⊂ x → c x ∈ P') (A : Anker P'.card 2 m) :
    False := by
  obtain ⟨e, out, _, _⟩ := koordinaten (n := m) (subset_univ X) (by simpa using size)
  refine A k _ P' {c p, c q} (h.teilwuerfel out
    (insert_subset pP (singleton_subset_iff.mpr qP)) (fun z hz => ⟨trivial, dom _ ?_⟩)
    fun t ht => .inr ?_) rfl (card_pair ne)
  · have := (hebung_ssub out (a := ∅) (b := z)).mpr
      (empty_ssubset.mpr (ne_empty_iff_nonempty.mp hz))
    simpa using this
  · rcases mem_insert.mp ht with rfl | ht
    · exact ⟨p, trivial, rfl, pX⟩
    · exact ⟨q, trivial, (mem_singleton.mp ht).symm, qX⟩

/-! ### The lower ranks -/

/-- What the anchors say about the first ranks: `C` is the only colour besides the bottom colour
up to rank five, it occurs on a pair in each four-set, and the bottom colour ends at rank five. -/
structure Rand (c : Finset (Fin n) → Fin k) (C : Fin k) : Prop where
  neu : C ≠ c ∅
  einer : ∀ i, c {i} = c ∅
  tief : ∀ x, x.card ≤ 5 → c x = c ∅ ∨ c x = C
  paar : ∀ F, F.card = 4 → ∃ p, p ⊆ F ∧ p.card = 2 ∧ c p = C
  weg : ∀ x, 6 ≤ x.card → c x ≠ c ∅

end

theorem Auf.rand {M p : ℕ} {c : Finset (Fin (M+5)) → Fin k} {P : Finset (Fin k)}
    (h : Auf (fun _ => True) c P ∅ ∅) (cP : P.card = p+1) (A₂ : Anker (p+1) 2 (M+4))
    (A₁ : Anker p 2 M) (V : Voll p (M+1)) : ∃ C ∈ P, Rand c C := by
  have fP (x) : c x ∈ P := h.farben x trivial
  have einer (i) : c {i} = c ∅ := by
    by_contra ne
    exact h.zwei_anker (X := {i}) (m := M+4) (by rw [card_singleton]; omega) (Subset.refl _)
      (empty_subset _) ne (fP _) (fP _) (fun x _ => fP x) (by rwa [cP])
  have weg (x : Finset (Fin (M+5))) (gr : 6 ≤ x.card) : c x ≠ c ∅ := by
    intro eq
    have := h.breite_rang (j := 1) eq.symm (x.image fun i => {i}) (fun g hg => by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hg
      exact ⟨einer i, empty_subset _, singleton_subset_iff.mpr hi, card_singleton i⟩)
      (by simp) (by omega)
    rw [card_image_of_injective _ singleton_injective] at this
    omega
  have cR : (P.erase (c ∅)).card = p := by rw [card_erase_of_mem (fP _), cP]; rfl
  have paar (F : Finset (Fin (M+5))) (four : F.card = 4) :
      ∃ q, q ⊆ F ∧ q.card = 2 ∧ c q ≠ c ∅ := by
    by_contra! all
    refine h.voll_intervall (m := M+1) (subset_univ F)
      (by rw [card_univ, Fintype.card_fin, four]; omega) (P' := P.erase (c ∅))
      (fun x Fx _ => mem_erase.mpr ⟨fun eq => ?_, fP x⟩) (by rwa [cR])
    have big := card_le_card Fx
    have := h.breite_rang (j := 2) eq.symm (powersetCard 2 F) (fun g hg => by
      obtain ⟨gF, cg⟩ := mem_powersetCard.mp hg
      exact ⟨all g gF cg, empty_subset _, gF.trans Fx, cg⟩) (by simp) (by omega)
    rw [card_powersetCard, four] at this
    exact absurd this (by decide)
  -- Two colours other than red below a five-set give two anchors.
  have gleich {x y : Finset (Fin (M+5))} (sm : (x ∪ y).card ≤ 5) (nx : c x ≠ c ∅)
      (ny : c y ≠ c ∅) : c x = c y := by
    by_contra ne
    obtain ⟨W, xW, _, cW⟩ := exists_subsuperset_card_eq (subset_univ (x ∪ y)) sm (by simp)
    exact h.zwei_anker (X := W) (m := M) (by omega) (subset_union_left.trans xW)
      (subset_union_right.trans xW) ne (P' := P.erase (c ∅)) (mem_erase.mpr ⟨nx, fP _⟩)
      (mem_erase.mpr ⟨ny, fP _⟩)
      (fun z Wz => mem_erase.mpr ⟨weg z (by have := card_lt_card Wz; omega), fP z⟩) (by rwa [cR])
  by_cases klein : M = 0
  · -- No room: a five-set of the whole cube still contains a pair.
    subst klein
    obtain ⟨F, _, cF⟩ := exists_subset_card_eq
      (s := (univ : Finset (Fin (0+5)))) (n := 4) (by simp)
    obtain ⟨q, _, _, nq⟩ := paar F cF
    have le (x : Finset (Fin (0+5))) : x.card ≤ 5 := by simpa using card_le_univ x
    have all (x) (nx : c x ≠ c ∅) : c x = c q := gleich (le _) nx nq
    exact ⟨c q, fP q, nq, einer, fun x _ => or_iff_not_imp_left.mpr (all x), fun F cF => by
      obtain ⟨r, rF, cr, nr⟩ := paar F cF
      exact ⟨r, rF, cr, all r nr⟩, weg⟩
  obtain ⟨F, _, cF⟩ := exists_subset_card_eq
    (s := (univ : Finset (Fin (M+5)))) (n := 4) (by simp)
  obtain ⟨q, _, cq, nq⟩ := paar F cF
  have paar' (r : Finset (Fin (M+5))) (cr : r.card = 2) (nr : c r ≠ c ∅) : c r = c q :=
    gleich (by have := card_union_le r q; omega) nr nq
  refine ⟨c q, fP q, nq, einer, fun x kl => or_iff_not_imp_left.mpr fun nx => ?_, fun F cF => ?_,
    weg⟩
  · obtain ⟨W, xW, _, cW⟩ := exists_subsuperset_card_eq (subset_univ x) kl (by simp)
    obtain ⟨F, FW, cF⟩ := exists_subset_card_eq (show 4 ≤ W.card by omega)
    obtain ⟨r, rF, cr, nr⟩ := paar F cF
    exact (gleich ((card_le_card (union_subset xW (rF.trans FW))).trans cW.le) nx nr).trans
      (paar' r cr nr)
  · obtain ⟨r, rF, cr, nr⟩ := paar F cF
    exact ⟨r, rF, cr, paar' r cr nr⟩

section
variable {c : Finset (Fin n) → Fin k} {P : Finset (Fin k)} {C D : Fin k}

/-- The four colours at the two ends; `C = D` is still possible. -/
theorem Rand.enden (u : Rand c C) (o : Rand (dual c) D) (big : 8 ≤ n) :
    c univ ≠ c ∅ ∧ C ≠ c univ ∧ D ≠ c ∅ ∧ D ≠ c univ ∧
      (∀ x : Finset (Fin n), x.card + 6 ≤ n → c x ≠ c univ) := by
  have ob (x : Finset (Fin n)) (kl : x.card + 6 ≤ n) : c x ≠ c univ := by
    have := o.weg xᶜ (by rw [card_compl, Fintype.card_fin]; omega)
    simpa [dual] using this
  obtain ⟨F, _, cF⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := 4) (by simp; omega)
  obtain ⟨p, _, cp, rfl⟩ := u.paar F cF
  obtain ⟨q, _, cq, rfl⟩ := o.paar F cF
  refine ⟨u.weg _ (by simp; omega), ob _ (by omega), u.weg _ ?_, ?_, ob⟩
  · rw [card_compl, Fintype.card_fin]; omega
  · have := o.neu
    simpa [dual] using this

/-- **`C = D`.**  Four points separate six intervals; one of them contains no `C`. -/
theorem Auf.gleiche_enden (h : Auf (fun _ => True) c P ∅ ∅) (u : Rand c C) (o : Rand (Kern.dual c) C)
    {m : ℕ} (size : n = m+12) (CP : C ∈ P) (V : Voll (P.card - 3) m) : False := by
  obtain ⟨rb, Cb, _, _, ob⟩ := u.enden o (by omega)
  obtain ⟨F, _, cF⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := 4) (by simp; omega)
  obtain ⟨F', dF, cF'⟩ := exists_subset_card_eq (s := Fᶜ) (n := 4)
    (by rw [card_compl, Fintype.card_fin]; omega)
  obtain ⟨G, dG, cG⟩ := exists_subset_card_eq (s := (F ∪ F')ᶜ) (n := 4)
    (by rw [card_compl, Fintype.card_fin]; have := card_union_le F F'; omega)
  have FF' : Disjoint F F' := (disjoint_left.mpr fun a ha hb => mem_compl.mp (dF hb) ha)
  have GF : Disjoint G (F ∪ F') := disjoint_left.mpr fun a ha => mem_compl.mp (dG ha)
  obtain ⟨p, pF, cp, ep⟩ := u.paar F cF
  obtain ⟨q, qF, cq, eq⟩ := o.paar F' cF'
  have eq : c qᶜ = C := eq
  have hit (x : Finset (Fin n)) (hx : x ∈ powersetCard 2 G) :
      ∃ z, F ∪ x ⊆ z ∧ z ⊆ (F' ∪ G \ x)ᶜ ∧ c z = C := by
    obtain ⟨xG, cx⟩ := mem_powersetCard.mp hx
    by_contra! no
    have dFx : Disjoint F x := (GF.mono_left xG).symm.mono_left subset_union_left
    have dF'x : Disjoint F' (G \ x) := (GF.mono_left sdiff_subset).symm.mono_left subset_union_right
    have c1 : (F ∪ x).card = 6 := by rw [card_union_of_disjoint dFx]; omega
    have c2 : (F' ∪ G \ x).card = 6 := by
      rw [card_union_of_disjoint dF'x, card_sdiff_of_subset xG]; omega
    have sub : F ∪ x ⊆ (F' ∪ G \ x)ᶜ := by
      rw [subset_compl_iff_disjoint_right, disjoint_union_left]
      refine ⟨disjoint_union_right.mpr ⟨FF', (GF.mono_left sdiff_subset).symm.mono_left
        subset_union_left⟩, disjoint_union_right.mpr ⟨(GF.mono_left xG).mono_right
        subset_union_right, disjoint_sdiff⟩⟩
    refine h.voll_intervall (m := m) sub (by rw [card_compl, Fintype.card_fin, c1, c2]; omega)
      (P' := ((P.erase (c ∅)).erase (c univ)).erase C) (fun z a b => ?_) ?_
    · have l1 := card_le_card a
      have l2 := card_le_card b
      rw [card_compl, Fintype.card_fin, c2] at l2
      exact mem_erase.mpr ⟨no z a b, mem_erase.mpr ⟨ob z (by omega), mem_erase.mpr
        ⟨u.weg z (by omega), h.farben z trivial⟩⟩⟩
    · rw [card_erase_of_mem (mem_erase.mpr ⟨Cb, mem_erase.mpr ⟨u.neu, CP⟩⟩),
        card_erase_of_mem (mem_erase.mpr ⟨rb, h.farben _ trivial⟩),
        card_erase_of_mem (h.farben _ trivial)]
      simpa [Nat.sub_sub] using V
  choose! z lo hi cz using hit
  have spur (x) (hx : x ∈ powersetCard 2 G) : z x ∩ G = x := by
    obtain ⟨xG, _⟩ := mem_powersetCard.mp hx
    ext a
    refine ⟨fun ha => ?_, fun ha => mem_inter.mpr ⟨lo x hx (mem_union_right _ ha), xG ha⟩⟩
    by_contra nx
    obtain ⟨az, aG⟩ := mem_inter.mp ha
    exact mem_compl.mp (hi x hx az) (mem_union_right _ (mem_sdiff.mpr ⟨aG, nx⟩))
  have vgl (x) (hx : x ∈ powersetCard 2 G) (y) (hy : y ∈ powersetCard 2 G) (s : z x ⊆ z y) :
      x = y := by
    have : x ⊆ y := by
      rw [← spur x hx, ← spur y hy]
      exact inter_subset_inter s (Subset.refl _)
    exact eq_of_subset_of_card_le this
      (by rw [(mem_powersetCard.mp hx).2, (mem_powersetCard.mp hy).2])
  have five := h.breite (a := p) (b := qᶜ) (ep.trans eq.symm) ((powersetCard 2 G).image z)
    (fun w hw => by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hw
      refine ⟨(cz x hx).trans ep.symm, ?_, ?_⟩
      · refine echt (pF.trans (subset_union_left.trans (lo x hx))) ?_
        have := card_le_card (subset_union_left.trans (lo x hx))
        omega
      · refine echt ((hi x hx).trans (compl_subset_compl.mpr (qF.trans subset_union_left))) ?_
        have := card_le_card ((hi x hx).trans
          (compl_subset_compl.mpr (subset_union_left : F' ⊆ F' ∪ G \ x)))
        rw [card_compl, Fintype.card_fin] at this ⊢
        omega)
    (fun a ha b hb ne s => by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp (mem_coe.mp ha)
      obtain ⟨y, hy, rfl⟩ := mem_image.mp (mem_coe.mp hb)
      exact ne (by rw [vgl x hx y hy s]))
  rw [card_image_of_injOn fun x hx y hy e => vgl x hx y hy (Eq.subset e), card_powersetCard,
    cG] at five
  exact absurd five (by decide)

/-- **`C ≠ D`, chain weight.**  Between a `C` pair and a dual `D` pair, dimension `n-4`. -/
theorem Auf.enden_gewicht (h : Auf (fun _ => True) c P ∅ ∅) (u : Rand c C)
    (o : Rand (Kern.dual c) D) (ne : C ≠ D) (CP : C ∈ P) (DP : D ∈ P) {d : ℕ} (size : n = d+4) (big : 8 ≤ d) (w : List ℕ)
    (null : ∀ i < d, ¬ (4 ≤ i ∧ i + 4 ≤ d) → gew w i = 0)
    (z : pruef 10000 (P.card - 2) d 1 1 0 true true w = true) : False := by
  obtain ⟨rb, Cb, Dr, Db, ob⟩ := u.enden o (by omega)
  obtain ⟨F, _, cF⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := 4) (by simp; omega)
  obtain ⟨F', dF, cF'⟩ := exists_subset_card_eq (s := Fᶜ) (n := 4)
    (by rw [card_compl, Fintype.card_fin]; omega)
  obtain ⟨p, pF, cp, ep⟩ := u.paar F cF
  obtain ⟨q, qF, cq, eq⟩ := o.paar F' cF'
  have eq : c qᶜ = D := eq
  have pq : p ⊆ qᶜ := fun a ha => mem_compl.mpr fun hb => mem_compl.mp (dF (qF hb)) (pF ha)
  have cq' : qᶜ.card = n-2 := by rw [card_compl, Fintype.card_fin, cq]
  obtain ⟨e, out, top, st⟩ := h.intervall (n := d) (P' := P) (L' := {C}) (H' := {D}) pq (by omega)
    (singleton_subset_iff.mpr CP) (singleton_subset_iff.mpr DP)
    (fun x _ _ => ⟨trivial, h.farben x trivial⟩)
    (fun t ht => .inr ⟨p, trivial, ep.trans (mem_singleton.mp ht).symm, Subset.refl _⟩)
    (fun t ht => .inr ⟨qᶜ, trivial, eq.trans (mem_singleton.mp ht).symm, Subset.refl _⟩)
  have cz (x : Finset (Fin d)) : (p ∪ x.map e).card = x.card + 2 := by
    rw [hebung_card out, cp]; omega
  set Q := (P.erase (c ∅)).erase (c univ) with hQ
  have mQ {t} : t ∈ Q ↔ t ≠ c univ ∧ t ≠ c ∅ ∧ t ∈ P := by rw [hQ, mem_erase, mem_erase]
  have hQc : Q.card = P.card - 2 := by
    rw [hQ, card_erase_of_mem (mem_erase.mpr ⟨rb, h.farben _ trivial⟩),
      card_erase_of_mem (h.farben _ trivial), Nat.sub_sub]
  refine st.ausschluss (Q := Q) (u := 10000) (w := w) (g₁ := true) (g₂ := true)
    (singleton_subset_iff.mpr (mQ.mpr ⟨Cb, u.neu, CP⟩))
    (singleton_subset_iff.mpr (mQ.mpr ⟨Db, Dr, DP⟩)) (fun x ox wt => ?_) (fun _ x ox kl m => ?_)
    (fun _ x ox gr m => ?_) ?_
  · have in4 : 4 ≤ x.card ∧ x.card + 4 ≤ d := by
      by_contra no
      exact wt (null _ ox.card_lt no)
    have := cz x
    exact mQ.mpr ⟨ob _ (by omega), u.weg _ (by omega), h.farben _ trivial⟩
  · refine mem_singleton.mpr ((u.tief _ ?_).resolve_left (mQ.mp m).2.1)
    rw [cz]; omega
  · have := o.tief (p ∪ x.map e)ᶜ (by rw [card_compl, Fintype.card_fin, cz]; omega)
    simp only [Kern.dual, compl_compl, compl_empty] at this
    exact mem_singleton.mpr (this.resolve_left (mQ.mp m).1)
  · rw [hQc, card_singleton, card_singleton, inter_singleton_of_notMem (by simpa using ne.symm),
      card_empty]
    exact z

/-! ### Double counting from 23 points on -/

/-- **A red five-set** contains at least as many incidences of a `C` pair in a `C` triple as `C`
pairs. -/
theorem Auf.fuenfer_rot (h : Auf (fun _ => True) c P ∅ ∅) (u : Rand c C) {W : Finset (Fin n)}
    (five : W.card = 5) (rot : c W = c ∅) :
    ((powersetCard 2 W).filter fun p => c p = C).card ≤
      ∑ p ∈ (powersetCard 2 W).filter (fun p => c p = C),
        ((powersetCard 3 W).filter fun t => p ⊆ t ∧ c t = C).card := by
  set A := powersetCard 2 W with hA
  set B := powersetCard 3 W with hB
  set R := B.filter fun t => c t = c ∅ with hR
  have mA {p} : p ∈ A ↔ p ⊆ W ∧ p.card = 2 := mem_powersetCard
  have mR {t} : t ∈ R ↔ (t ⊆ W ∧ t.card = 3) ∧ c t = c ∅ := by
    rw [hR, mem_filter, hB, mem_powersetCard]
  have cA : A.card = 10 := by rw [hA, card_powersetCard, five]; rfl
  have nC (x : Finset (Fin n)) (kl : x.card ≤ 5) : c x ≠ C ↔ c x = c ∅ :=
    ⟨fun a => (u.tief x kl).resolve_right a, fun a b => u.neu (b.symm.trans a)⟩
  have split : (A.filter fun p => c p = C).card + (A.filter fun p => c p = c ∅).card = 10 := by
    rw [← cA, ← card_filter_add_card_filter_not (s := A) (fun p => c p = C)]
    congr 2
    exact filter_congr fun p hp => (nC p (by have := (mA.mp hp).2; omega)).symm
  -- incidences of all pairs with red triples
  have inc : ∑ p ∈ A, (R.filter fun t => p ⊆ t).card = 3 * R.card := by
    rw [count_swap, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun t ht => ?_
    obtain ⟨⟨tW, ct⟩, _⟩ := mR.mp ht
    have : A.filter (fun p => p ⊆ t) = powersetCard 2 t := by
      ext p
      rw [mem_filter, mA, mem_powersetCard]
      exact ⟨fun ⟨⟨_, a⟩, b⟩ => ⟨b, a⟩, fun ⟨b, a⟩ => ⟨⟨b.trans tW, a⟩, b⟩⟩
    rw [this, card_powersetCard, ct]
    rfl
  have teilung : ∑ p ∈ A.filter (fun p => c p = C), (R.filter fun t => p ⊆ t).card +
      ∑ p ∈ A.filter (fun p => c p = c ∅), (R.filter fun t => p ⊆ t).card = 3 * R.card := by
    rw [← inc, ← sum_filter_add_sum_filter_not A (fun p => c p = C)]
    congr 1
    refine sum_congr (filter_congr fun p hp => ?_) fun _ _ => rfl
    exact (nC p (by have := (mA.mp hp).2; omega)).symm
  -- three triples of `W` over each pair
  have drei : ∑ p ∈ A.filter (fun p => c p = C), (B.filter fun t => p ⊆ t ∧ c t = C).card +
      ∑ p ∈ A.filter (fun p => c p = C), (R.filter fun t => p ⊆ t).card =
      3 * (A.filter fun p => c p = C).card := by
    rw [← sum_add_distrib, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨pW, cp⟩ := mA.mp (mem_filter.mp hp).1
    have b3 : (band p W 3).card = 3 := by rw [card_band pW (by omega), five, cp]; rfl
    rw [← b3, ← card_filter_add_card_filter_not (s := band p W 3) (fun t => c t = C)]
    congr 2
    · ext t
      rw [mem_filter, mem_filter, mem_band, hB, mem_powersetCard]
      tauto
    · ext t
      rw [mem_filter, mR, mem_filter, mem_band]
      constructor
      · rintro ⟨⟨⟨a, b⟩, e⟩, f⟩
        exact ⟨⟨f, a, b⟩, (nC t (by omega)).mpr e⟩
      · rintro ⟨⟨f, a, b⟩, e⟩
        exact ⟨⟨⟨a, b⟩, (nC t (by omega)).mp e⟩, f⟩
  -- red pairs, and red triples with the red pairs outside them, are antichains
  have zwischen {x : Finset (Fin n)} (e : c x = c ∅) (xW : x ⊆ W) (a : 0 < x.card)
      (b : x.card < 5) : c x = c ∅ ∧ ∅ ⊂ x ∧ x ⊂ W :=
    ⟨e, echt (empty_subset _) (by simpa using a), echt xW (by omega)⟩
  have r5 : (A.filter fun p => c p = c ∅).card ≤ 5 :=
    h.breite_rang (a := ∅) (b := W) (j := 2) rot.symm _ (fun p hp => by
      obtain ⟨a, e⟩ := mem_filter.mp hp
      exact ⟨e, empty_subset _, (mA.mp a).1, (mA.mp a).2⟩) (by simp) (by omega)
  set O := (A.filter fun p => c p = c ∅).filter fun p => (R.filter fun t => p ⊆ t).card = 0 with hO
  have mO {p} (hp : p ∈ O) : p ⊆ W ∧ p.card = 2 ∧ c p = c ∅ ∧ ∀ t ∈ R, ¬ p ⊆ t := by
    obtain ⟨a, b⟩ := mem_filter.mp hp
    obtain ⟨a, e⟩ := mem_filter.mp a
    exact ⟨(mA.mp a).1, (mA.mp a).2, e, fun t ht s =>
      (filter_eq_empty_iff.mp (card_eq_zero.mp b)) ht s⟩
  have w5 : (R ∪ O).card ≤ 5 := by
    refine h.breite (a := ∅) (b := W) rot.symm _ (fun x hx => ?_) fun x hx y hy ne s => ?_
    · rcases mem_union.mp hx with hx | hx
      · obtain ⟨⟨a, b⟩, e⟩ := mR.mp hx
        exact zwischen e a (by omega) (by omega)
      · obtain ⟨a, b, e, _⟩ := mO hx
        exact zwischen e a (by omega) (by omega)
    · rcases mem_union.mp (mem_coe.mp hx) with hx | hx <;>
        rcases mem_union.mp (mem_coe.mp hy) with hy | hy
      · exact ne (eq_of_subset_of_card_le s (by rw [(mR.mp hx).1.2, (mR.mp hy).1.2]))
      · have := card_le_card s
        rw [(mR.mp hx).1.2, (mO hy).2.1] at this
        omega
      · exact (mO hx).2.2.2 y hy s
      · exact ne (eq_of_subset_of_card_le s (by rw [(mO hx).2.1, (mO hy).2.1]))
  have dis : Disjoint R O := disjoint_left.mpr fun x a b => by
    have := (mR.mp a).1.2
    have := (mO b).2.1
    omega
  rw [card_union_of_disjoint dis] at w5
  have deckt : (A.filter fun p => c p = c ∅).card ≤ O.card +
      ∑ p ∈ A.filter (fun p => c p = c ∅), (R.filter fun t => p ⊆ t).card := by
    rw [hO, card_filter _ (A.filter fun p => c p = c ∅), ← sum_add_distrib, card_eq_sum_ones]
    refine sum_le_sum fun p _ => ?_
    split <;> omega
  omega

/-- Over a `C` pair at most five triples have colour `C`. -/
theorem Auf.dreier_darueber (h : Auf (fun _ => True) c P ∅ ∅) (big : 8 ≤ n)
    (acht : ∀ S : Finset (Fin n), S.card = 8 → ∃ x, S ⊆ x ∧ c x = C) {p : Finset (Fin n)}
    (two : p.card = 2) (cp : c p = C) : ((band p univ 3).filter fun t => c t = C).card ≤ 5 := by
  by_contra! six
  obtain ⟨G, GF, cG⟩ := exists_subset_card_eq (show 6 ≤ _ from six)
  have mG {t} (ht : t ∈ G) : p ⊆ t ∧ t.card = 3 ∧ c t = C := by
    obtain ⟨a, e⟩ := mem_filter.mp (GF ht)
    exact ⟨(mem_band.mp a).1, (mem_band.mp a).2.2, e⟩
  have small : (p ∪ G.biUnion (· \ p)).card ≤ 8 := by
    refine (card_union_le _ _).trans ?_
    have : (G.biUnion (· \ p)).card ≤ G.card * 1 := card_biUnion_le_card_mul _ _ _ fun t ht => by
      rw [card_sdiff_of_subset (mG ht).1, (mG ht).2.1, two]
    omega
  obtain ⟨S, US, _, cS⟩ := exists_subsuperset_card_eq (subset_univ _) small (by simpa using big)
  obtain ⟨x, Sx, cx⟩ := acht S cS
  have := card_le_card Sx
  have := h.breite_rang (a := p) (b := x) (j := 3) (cp.trans cx.symm) G (fun t ht => ?_)
    (by omega) (by omega)
  · omega
  · refine ⟨(mG ht).2.2.trans cp.symm, (mG ht).1, fun a ha => Sx (US ?_), (mG ht).2.1⟩
    by_cases ap : a ∈ p
    · exact mem_union_left _ ap
    · exact mem_union_right _ (mem_biUnion.mpr ⟨t, ht, mem_sdiff.mpr ⟨ha, ap⟩⟩)

/-- Over a `C` pair at most a quarter of the five-sets have colour `C`. -/
theorem Auf.fuenfer_darueber (h : Auf (fun _ => True) c P ∅ ∅) (big : 8 ≤ n)
    (acht : ∀ S : Finset (Fin n), S.card = 8 → ∃ x, S ⊆ x ∧ c x = C) {p : Finset (Fin n)}
    (two : p.card = 2) (cp : c p = C) :
    4 * ((band p univ 5).filter fun w => c w = C).card ≤ (n-2).choose 3 := by
  set K := (band p univ 5).filter fun w => c w = C with hK
  have mK {w} : w ∈ K ↔ (p ⊆ w ∧ w.card = 5) ∧ c w = C := by
    rw [hK, mem_filter, mem_band]; simp
  have oben : ∑ S ∈ band p univ 8, (K.filter fun w => w ⊆ S).card ≤ (n-2).choose 6 * 5 := by
    have e : (band p univ 8).card = (n-2).choose 6 := by
      rw [card_band (subset_univ _) (by omega), card_univ, Fintype.card_fin, two]
    rw [← e]
    refine sum_le_card_nsmul _ _ 5 fun S hS => ?_
    obtain ⟨pS, _, cS⟩ := mem_band.mp hS
    obtain ⟨x, Sx, cx⟩ := acht S cS
    have := card_le_card Sx
    refine h.breite_rang (a := p) (b := x) (j := 5) (cp.trans cx.symm) _ (fun w hw => ?_)
      (by omega) (by omega)
    obtain ⟨a, wS⟩ := mem_filter.mp hw
    obtain ⟨⟨pw, cw⟩, e⟩ := mK.mp a
    exact ⟨e.trans cp.symm, pw, wS.trans Sx, cw⟩
  have unten : ∑ S ∈ band p univ 8, (K.filter fun w => w ⊆ S).card = K.card * (n-5).choose 3 := by
    rw [count_swap (band p univ 8) K (fun S w => w ⊆ S), ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun w hw => ?_
    obtain ⟨⟨pw, cw⟩, _⟩ := mK.mp hw
    have : (band p univ 8).filter (fun S => w ⊆ S) = band w univ 8 := by
      ext S
      simp only [mem_filter, mem_band]
      exact ⟨fun ⟨⟨_, a⟩, b⟩ => ⟨b, a⟩, fun ⟨b, a⟩ => ⟨⟨pw.trans b, a⟩, b⟩⟩
    rw [this, card_band (subset_univ _) (by omega), card_univ, Fintype.card_fin, cw]
  rw [unten] at oben
  have id := Nat.choose_mul (n := n-2) (k := 6) (s := 3) (by omega)
  rw [show n-2-3 = n-5 by omega, show Nat.choose 6 3 = 20 from rfl, show 6-3 = 3 from rfl] at id
  have pos : 0 < (n-5).choose 3 := Nat.choose_pos (by omega)
  refine Nat.le_of_mul_le_mul_right ?_ pos
  rw [← id]
  nlinarith

/-- **Counting.**  From 23 points on, `C` cannot occur above every eight-set. -/
theorem Auf.zaehlung (h : Auf (fun _ => True) c P ∅ ∅) (u : Rand c C) (big : 23 ≤ n)
    (acht : ∀ S : Finset (Fin n), S.card = 8 → ∃ x, S ⊆ x ∧ c x = C) : False := by
  set A := (powersetCard 2 (univ : Finset (Fin n))).filter fun p => c p = C with hA
  set Z := powersetCard 5 (univ : Finset (Fin n)) with hZ
  have mA {p} : p ∈ A ↔ p.card = 2 ∧ c p = C := by simp [hA, mem_powersetCard]
  have mZ {w} : w ∈ Z ↔ w.card = 5 := by simp [hZ, mem_powersetCard]
  have posA : 0 < A.card := by
    obtain ⟨F, _, cF⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := 4)
      (by simp; omega)
    obtain ⟨p, _, cp, e⟩ := u.paar F cF
    exact card_pos.mpr ⟨p, mA.mpr ⟨cp, e⟩⟩
  let g (p w : Finset (Fin n)) : ℕ := ((band p univ 3).filter fun t => c t = C).filter (· ⊆ w) |>.card
  -- each red five-set
  have lokal (w) (hw : w ∈ Z.filter fun w => c w = c ∅) :
      (A.filter (· ⊆ w)).card ≤ ∑ p ∈ A.filter (· ⊆ w), g p w := by
    obtain ⟨a, rot⟩ := mem_filter.mp hw
    have := h.fuenfer_rot u (mZ.mp a) rot
    have e : (powersetCard 2 w).filter (fun p => c p = C) = A.filter (· ⊆ w) := by
      ext p
      rw [mem_filter, mem_filter, mA, mem_powersetCard]
      tauto
    rw [e] at this
    refine this.trans (sum_le_sum fun p _ => card_le_card fun t ht => ?_)
    obtain ⟨a, b, e⟩ := mem_filter.mp ht
    obtain ⟨a, ct⟩ := mem_powersetCard.mp a
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_band.mpr ⟨b, subset_univ _, ct⟩, e⟩, a⟩
  -- red five-sets over a pair
  have links (p) (hp : p ∈ A) : 3 * (n-2).choose 3 ≤
      4 * ((Z.filter fun w => c w = c ∅).filter fun w => p ⊆ w).card := by
    obtain ⟨two, cp⟩ := mA.mp hp
    have quart := h.fuenfer_darueber (by omega) acht two cp
    have all : (band p univ 5).card = (n-2).choose 3 := by
      rw [card_band (subset_univ _) (by omega), card_univ, Fintype.card_fin, two]
    have teil := card_filter_add_card_filter_not (s := band p univ 5) (fun w => c w = C)
    have e : (band p univ 5).filter (fun w => ¬ c w = C) =
        (Z.filter fun w => c w = c ∅).filter fun w => p ⊆ w := by
      ext w
      rw [mem_filter, mem_filter, mem_filter, mem_band, mZ]
      constructor
      · rintro ⟨⟨a, _, b⟩, f⟩
        exact ⟨⟨b, (u.tief w b.le).resolve_right f⟩, a⟩
      · rintro ⟨⟨b, f⟩, a⟩
        exact ⟨⟨a, subset_univ _, b⟩, fun x => u.neu (x.symm.trans f)⟩
    rw [e, all] at teil
    omega
  -- all five-sets over the incidences of a pair
  have rechts (p) (hp : p ∈ A) :
      ∑ w ∈ Z.filter (fun w => p ⊆ w), g p w ≤ 5 * (n-3).choose 2 := by
    obtain ⟨two, cp⟩ := mA.mp hp
    refine le_trans ?_ (Nat.mul_le_mul_right _ (h.dreier_darueber (by omega) acht two cp))
    rw [count_swap (Z.filter fun w => p ⊆ w) ((band p univ 3).filter fun t => c t = C)
      (fun w t => t ⊆ w)]
    refine (sum_le_card_nsmul _ _ ((n-3).choose 2) fun t ht => ?_).trans_eq (smul_eq_mul _ _)
    have ct := (mem_band.mp (mem_filter.mp ht).1).2.2
    have e : (band t univ 5).card = (n-3).choose 2 := by
      rw [card_band (subset_univ _) (by omega), card_univ, Fintype.card_fin, ct]
    rw [← e]
    refine card_le_card fun w hw => ?_
    obtain ⟨a, tw⟩ := mem_filter.mp hw
    exact mem_band.mpr ⟨tw, subset_univ _, mZ.mp (mem_filter.mp a).1⟩
  have s1 := sum_le_sum lokal
  rw [count_swap (Z.filter fun w => c w = c ∅) A (fun w p => p ⊆ w)] at s1
  have s2 : ∑ w ∈ Z.filter (fun w => c w = c ∅), ∑ p ∈ A.filter (· ⊆ w), g p w ≤
      ∑ p ∈ A, ∑ w ∈ Z.filter (fun w => p ⊆ w), g p w := by
    refine (sum_le_sum_of_subset (filter_subset _ Z)).trans_eq ?_
    simp_rw [sum_filter]
    exact sum_comm
  have s3 := sum_le_sum links
  rw [sum_const, smul_eq_mul, ← mul_sum] at s3
  have s4 := sum_le_sum rechts
  rw [sum_const, smul_eq_mul] at s4
  have id := Nat.add_one_mul_choose_eq (n-3) 2
  rw [show n-3+1 = n-2 by omega] at id
  have pos : 0 < A.card * (n-3).choose 2 := Nat.mul_pos posA (Nat.choose_pos (by omega))
  have fin : A.card * (3 * (n-2).choose 3) ≤ 20 * (A.card * (n-3).choose 2) := by
    calc _ ≤ _ := s3
      _ ≤ 4 * (A.card * (5 * (n-3).choose 2)) := Nat.mul_le_mul_left 4 (s1.trans (s2.trans s4))
      _ = _ := by ring
  have e : A.card * (3 * (n-2).choose 3) = (n-2) * (A.card * (n-3).choose 2) := by
    calc _ = A.card * ((n-2).choose 3 * (2+1)) := by ring
      _ = A.card * ((n-2) * (n-3).choose 2) := by rw [← id]
      _ = _ := by ring
  rw [e] at fin
  have := Nat.le_of_mul_le_mul_right fin pos
  omega

end

/-! ### The inductive step -/

theorem voll_eins : Voll 1 4 := fun k c P h e => by
  have eq (x) : c x = c ∅ := card_le_one.mp e.le _ (h.farben x trivial) _ (h.farben ∅ trivial)
  have := h.breite_rang (a := ∅) (b := univ) (j := 2) (eq _).symm (powersetCard 2 univ)
    (fun x hx => ⟨eq x, empty_subset _, subset_univ _, (mem_powersetCard.mp hx).2⟩) (by simp)
    (by simp)
  simp at this
  exact absurd this (by decide)

/-- Two colours: rank at most two is red, rank at least six blue, rank four fits neither. -/
theorem voll_zwei : Voll 2 8 := fun k c P h e => by
  have key {c : Finset (Fin 8) → Fin k} (h : Auf (fun _ => True) c P ∅ ∅) :
      (∀ i, c {i} = c ∅) ∧ ∀ x, 6 ≤ x.card → c x ≠ c ∅ := by
    have einer (i) : c {i} = c ∅ := by
      by_contra ne
      exact h.zwei_anker (X := {i}) (m := 7) (by simp) (Subset.refl _) (empty_subset _) ne
        (h.farben _ trivial) (h.farben _ trivial) (fun x _ => h.farben x trivial)
        (by rw [e]; exact anker22)
    refine ⟨einer, fun x gr eq => ?_⟩
    have := h.breite_rang (j := 1) eq.symm (x.image fun i => {i}) (fun g hg => by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hg
      exact ⟨einer i, empty_subset _, singleton_subset_iff.mpr hi, card_singleton i⟩)
      (by simp) (by omega)
    rw [card_image_of_injective _ singleton_injective] at this
    omega
  have rb : c univ ≠ c ∅ := (key h).2 _ (by simp)
  have zwei (x) : c x = c ∅ ∨ c x = c univ := by
    have : P = {c univ, c ∅} := (eq_of_subset_of_card_le (insert_subset (h.farben _ trivial)
      (singleton_subset_iff.mpr (h.farben _ trivial))) (by rw [e, card_pair rb])).symm
    have m := h.farben x trivial
    rw [this, mem_insert, mem_singleton] at m
    exact m.symm
  -- a four-set is not red
  have rang4 {c : Finset (Fin 8) → Fin k} (h : Auf (fun _ => True) c P ∅ ∅)
      (zwei : ∀ x, c x = c ∅ ∨ c x = c univ) {F : Finset (Fin 8)} (cF : F.card = 4) :
      c F ≠ c ∅ := by
    intro eq
    have := h.breite_rang (a := ∅) (b := F) (j := 2) eq.symm (powersetCard 2 F) (fun g hg => by
      obtain ⟨gF, cg⟩ := mem_powersetCard.mp hg
      have := (key (c := dual c) h.dual).2 gᶜ (by rw [card_compl, cg]; simp)
      exact ⟨(zwei g).resolve_right (by simpa [dual] using this), empty_subset _, gF, cg⟩)
      (by simp) (by omega)
    rw [card_powersetCard, cF] at this
    exact absurd this (by decide)
  obtain ⟨F, _, cF⟩ := exists_subset_card_eq (s := (univ : Finset (Fin 8))) (n := 4) (by simp)
  have a := rang4 h zwei cF
  have b := rang4 (c := dual c) (F := Fᶜ) h.dual (fun x => by simpa [dual] using (zwei xᶜ).symm)
    (by rw [card_compl, cF]; simp)
  rcases zwei F with x | x
  · exact a x
  · exact b (by simpa [dual] using x)

/-- **Step with `q+3` colours** on `4q+12` points: the two anchor statements and the three
preceding diagonal values. -/
theorem voll_schritt (q : ℕ) (A₂ : Anker (q+3) 2 (4*q+11)) (A₁ : Anker (q+2) 2 (4*q+7))
    (V₁ : Voll (q+2) (4*q+8)) (V₂ : Voll (q+1) (4*q+4)) (V₃ : Voll q (4*q)) :
    Voll (q+3) (4*q+12) := by
  intro k c P h cP
  obtain ⟨C, CP, u⟩ := h.rand (M := 4*q+7) (p := q+2) cP A₂ A₁ V₁
  obtain ⟨D, DP, o⟩ := Auf.rand (M := 4*q+7) (p := q+2) (c := dual c) (P := P) h.dual cP A₂ A₁ V₁
  by_cases CD : C = D
  · subst CD
    exact h.gleiche_enden u o (m := 4*q) rfl CP (by rw [cP]; exact V₃)
  rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ 3 ≤ q) with rfl | rfl | rfl | big
  · obtain ⟨rb, Cb, Dr, Db, _⟩ := u.enden o (by omega)
    have sub : ({c ∅, c univ, C, D} : Finset (Fin k)) ⊆ P := by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact h.farben _ trivial
      · exact h.farben _ trivial
      · exact CP
      · exact DP
    have := card_le_card sub
    rw [card_insert_of_notMem, card_insert_of_notMem, card_pair CD, cP] at this
    · omega
    · simp only [mem_insert, mem_singleton, not_or]; exact ⟨Cb.symm, Db.symm⟩
    · simp only [mem_insert, mem_singleton, not_or]; exact ⟨rb.symm, u.neu.symm, Dr.symm⟩
  · exact h.enden_gewicht u o CD CP DP (d := 12) rfl (by omega) [0,0,0,1,1,1,1,1,0,0,0]
      (by decide) (by rw [cP]; decide +kernel)
  · exact h.enden_gewicht u o CD CP DP (d := 16) rfl (by omega) [0,0,0,4,1,3,2,3,2,3,1,4,0,0,0]
      (by decide) (by rw [cP]; decide +kernel)
  · refine h.zaehlung u (by omega) fun S cS => ?_
    by_contra! no
    refine h.voll_intervall (m := 4*q+4) (subset_univ S)
      (by rw [card_univ, Fintype.card_fin, cS]; omega) (P' := (P.erase (c ∅)).erase C)
      (fun x Sx _ => mem_erase.mpr ⟨no x Sx, mem_erase.mpr ⟨u.weg x ?_, h.farben x trivial⟩⟩) ?_
    · have := card_le_card Sx; omega
    · rw [card_erase_of_mem (mem_erase.mpr ⟨u.neu, CP⟩), card_erase_of_mem (h.farben _ trivial), cP]
      exact V₂

/-- The diagonal up to `m` colours from A(j,2) for `6 ≤ j ≤ m`. -/
theorem voll_bis (m : ℕ) (A : ∀ q, 4 ≤ q → q+2 ≤ m → Anker (q+2) 2 (4*q+7)) :
    ∀ j ≤ m, Voll j (4*j) := by
  have A' (q : ℕ) (le : q+2 ≤ m) : Anker (q+2) 2 (4*q+7) := by
    rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ 4 ≤ q) with rfl | rfl | rfl | rfl | b
    · exact anker22
    · exact anker32
    · exact anker42
    · exact anker52
    · exact A q b le
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro le
    have fall : j = 0 ∨ j = 1 ∨ j = 2 ∨ ∃ q, j = q+3 := by
      by_cases g : 3 ≤ j
      · exact .inr (.inr (.inr ⟨j-3, by omega⟩))
      · omega
    rcases fall with rfl | rfl | rfl | ⟨q, rfl⟩
    · exact voll_null _
    · exact voll_eins
    · exact voll_zwei
    · exact voll_schritt q (A' (q+1) (by omega)) (A' q (by omega)) (ih (q+2) (by omega) (by omega))
        (ih (q+1) (by omega) (by omega)) (ih q (by omega) (by omega))

/-- **Diagonal step** for `m = q+2 ≥ 6` colours: A(m,2) in dimension `4m-1` and A(m-1,2) in
dimension `4m-5`.  `klein` assumes the statement for fewer colours, from six on; it is empty
for `m = 6`. -/
theorem diagonale {q : ℕ} (sechs : 4 ≤ q) (h₂ : Anker (q+2) 2 (4*q+7))
    (h₁ : Anker (q+1) 2 (4*q+3))
    (klein : ∀ j, 6 ≤ j → j < q+2 → ∀ c : Finset (Fin (4*j)) → Fin j, Raute 6 c) :
    ∀ c : Finset (Fin (4*(q+2))) → Fin (q+2), Raute 6 c := by
  have V (j : ℕ) (lt : j < q+2) : Voll j (4*j) := by
    by_cases s : 6 ≤ j
    · -- from colourings with `Fin j` to palettes of size `j`
      intro k c P h cP
      let r := P.equivFinOfCardEq cP
      obtain ⟨lo, hi, m, a, b, d, e⟩ := klein j s lt fun x => r ⟨c x, h.farben x trivial⟩
      have inj {x y} (E : r ⟨c x, h.farben x trivial⟩ = r ⟨c y, h.farben y trivial⟩) : c x = c y :=
        congrArg Subtype.val (r.injective E)
      have mi : Function.Injective m := fun i j E => by
        by_contra ne
        exact e i j ne (Eq.subset E)
      have := h.breite (inj a) (univ.image m) (fun x hx => by
        obtain ⟨i, _, rfl⟩ := mem_image.mp hx
        exact ⟨inj (b i), d i⟩) fun x hx y hy ne s => by
          obtain ⟨i, _, rfl⟩ := mem_image.mp (mem_coe.mp hx)
          obtain ⟨j, _, rfl⟩ := mem_image.mp (mem_coe.mp hy)
          exact e i j (fun E => ne (by rw [E])) s
      rw [card_image_of_injective _ mi, card_univ, Fintype.card_fin] at this
      omega
    · exact voll_bis 5 (fun q a b => by omega) j (by omega)
  obtain ⟨r, rfl⟩ : ∃ r, q = r+1 := ⟨q-1, by omega⟩
  exact (voll_schritt r h₂ h₁ (V (r+2) (by omega)) (V (r+1) (by omega)) (V r (by omega))).raute

end Kern
