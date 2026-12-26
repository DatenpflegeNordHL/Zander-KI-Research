/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Anker2
import SevenColors.Graph17

/-! A(5,3) from A(4,3) and A(6,4) from A(5,4).
Both follow from one statement in which the number of colours and the dimension are parameters. -/

open Finset
namespace Kern

/-! `AusRand` treats one further colour confined to the last inner ranks; if that colour does
not occur inside, four colours remain. -/

theorem fuenf_z14 : AusRand 4 15 3 1 0 3 :=
  .frei 10000 [0,1,3,0,2,1,2,2,2,1,3,0,0,0] (by decide +kernel) (by decide)

/-! `vier12` covers the weight variants of `basis2` and `basis3`. -/

variable {n k : ℕ} {c : Finset (Fin n) → Fin k} {P L : Finset (Fin k)}

/-- If all dual `r`-sets below the dual set `S` have colour `β` and there are six of them, they lie
strictly between `Sᶜ` and the top. -/
private theorem sechs_drunter {β : Fin k} {S : Finset (Fin n)} {r : ℕ} (r0 : 0 < r) (rS : r < S.card)
    (six : S.card.choose r = 6) (bl : ∀ Q ⊆ S, Q.card = r → c Qᶜ = β) :
    Sechs c β fun y => y ≠ ∅ ∧ Sᶜ ⊂ y ∧ y ⊂ univ := by
  have s : Sechs (Kern.dual c) β fun x => x ⊂ S ∧ x ≠ ∅ := by
    refine ⟨powersetCard r S, by rw [card_powersetCard, six], fun x hx => ?_, fun x hx y hy ne s => ?_⟩
    · obtain ⟨a, b⟩ := mem_powersetCard.mp hx
      refine ⟨bl x a b, Finset.ssubset_iff_subset_ne.mpr ⟨a, fun e => ?_⟩, fun e => ?_⟩
      · rw [e] at b; omega
      · rw [e, card_empty] at b; omega
    · exact ne (eq_of_subset_of_card_le s
        (by rw [(mem_powersetCard.mp hx).2, (mem_powersetCard.mp hy).2]))
  refine s.dual.mono fun y hy => ?_
  have a : Sᶜ ⊂ y := by
    have := compl_ssubset_compl.mpr hy.1
    rwa [compl_compl] at this
  exact ⟨fun e => not_ssubset_empty _ (e ▸ a), a, ssubset_univ_iff.mpr fun e => hy.2 (by simp [e])⟩

/-- A(p,b) applies below any set `Y` of size `m` on which only colours of `P'` occur. -/
private theorem Anker.unterhalb {p b m : ℕ} (a : Anker p b m) (h : Auf (fun x => x ≠ ∅) c P L ∅)
    {P' : Finset (Fin k)} (LP : L ⊆ P') (hP : P'.card = p) (hL : L.card = b) {Y : Finset (Fin n)}
    (cY : Y.card = m) (dom : ∀ x, x ≠ ∅ → x ⊆ Y → c x ∈ P') : False := by
  obtain ⟨e, out, top, _⟩ := koordinaten (n := m) (empty_subset Y) (by simp [cY])
  have ne {z : Finset (Fin m)} (hz : z ≠ ∅) : ∅ ∪ z.map e ≠ ∅ := by simpa using hz
  refine a k (teil c ∅ e) P' L ⟨LP, empty_subset _, fun z hz => ?_, fun x y hx hy eq s => ?_,
    fun y hy m s => ?_, fun _ _ m => by simp at m, fun _ _ m => by simp at m⟩ hP hL
  · refine dom _ (ne hz) ?_
    rw [← top]
    exact (hebung_sub out).mpr (subset_univ z)
  · exact h.frei _ _ (ne hx) (ne hy) eq (s.heben out fun z hz =>
      ⟨ne hz.1, (hebung_ssub out).mpr hz.2.1, (hebung_ssub out).mpr hz.2.2⟩)
  · exact h.unten _ (ne hy) m (s.heben out fun z hz => ⟨ne hz.1, (hebung_ssub out).mpr hz.2⟩)

/-- Two different colours at or above `Y` are upper anchors of the interval below `Y`. -/
private theorem zwei_oben {p b m : ℕ} (a : ∀ s, Aus p m b 2 s) (h : Auf (fun x => x ≠ ∅) c P L ∅)
    {P' : Finset (Fin k)} (LP : L ⊆ P') (hP : P'.card = p) (hL : L.card = b) {Y f g : Finset (Fin n)}
    (cY : Y.card = m) (dom : ∀ x, x ≠ ∅ → x ⊂ Y → c x ∈ P') (f0 : f ≠ ∅) (g0 : g ≠ ∅)
    (Yf : Y ⊆ f) (Yg : Y ⊆ g) (fP : c f ∈ P') (gP : c g ∈ P') (ne : c f ≠ c g) : False := by
  obtain ⟨e, _, _, st⟩ := h.intervall (n := m) (P' := P') (L' := L) (H' := {c f, c g})
    (empty_subset Y) (by simp [cY]) LP (insert_subset fP (singleton_subset_iff.mpr gP))
    (fun x a b => ⟨fun e => by simp [e] at a, dom x (fun e => by simp [e] at a) b⟩)
    (fun t ht => .inl ht) (fun t ht => by
      rcases mem_insert.mp ht with rfl | ht
      · exact .inr ⟨f, f0, rfl, Yf⟩
      · exact .inr ⟨g, g0, (mem_singleton.mp ht).symm, Yg⟩)
  exact a _ k _ _ _ _ st hP hL (card_pair ne) rfl

/-- **Step from A(p,b) to A(p+1,b)** in dimension `m+5 ≥ 17`, blue being the colour of the top.
`einer` excludes a nonblue dual point, `vier` four points with only blue dual pairs, `farbe` a
nonblue dual pair in a colour outside the lower anchors, `dritte` a third colour below a dual
five-set.  What remains is the graph obstruction. -/
theorem Anker.graph {p b m : ℕ} (gross : 12 ≤ m) (einer : ∀ s, Aus (p+1) (m+4) b 2 s)
    (vier : Anker p b (m+1)) (farbe : AusRand p (m+3) b 1 0 3) (dritte : ∀ s, Aus p m b 2 s) :
    Anker (p+1) b (m+5) := by
  intro k c P L h hP hL
  have leer {x : Finset (Fin (m+5))} (h : 0 < x.card) : x ≠ ∅ := fun e => by simp [e] at h
  have cc (x : Finset (Fin (m+5))) : xᶜ.card = m + 5 - x.card := by
    rw [card_compl, Fintype.card_fin]
  have u0 : (univ : Finset (Fin (m+5))) ≠ ∅ := leer (by simp)
  set β := c univ with hβ
  have βP : β ∈ P := h.farben _ u0
  -- all dual points are blue
  have punkte (j : Fin (m+5)) : c {j}ᶜ = β := by
    by_contra ne
    have cj : ({j}ᶜ : Finset (Fin (m+5))).card = m + 4 := by rw [cc, card_singleton]; rfl
    have j0 := leer (x := {j}ᶜ) (by omega)
    exact zwei_oben einer h h.teilL hP hL cj (fun x x0 _ => h.farben x x0) j0 u0 (Subset.refl _)
      (subset_univ _) (h.farben _ j0) βP ne
  have sechser {S : Finset (Fin (m+5))} (cS : S.card = 6) :
      Sechs c β fun y => y ≠ ∅ ∧ Sᶜ ⊂ y ∧ y ⊂ univ :=
    sechs_drunter (r := 1) (by omega) (by omega) (by rw [cS]; rfl) fun Q _ cQ => by
      obtain ⟨j, rfl⟩ := card_eq_one.mp cQ
      exact punkte j
  have βL : β ∉ L := fun l => by
    obtain ⟨S, _, cS⟩ := exists_subset_card_eq (show 6 ≤ (univ : Finset (Fin (m+5))).card by
      rw [card_univ, Fintype.card_fin]; omega)
    exact h.unten univ u0 l ((sechser cS).mono fun y hy => ⟨hy.1, hy.2.2⟩)
  have hoch (x : Finset (Fin (m+5))) (x0 : x ≠ ∅) (bx : c x = β) : xᶜ.card ≤ 5 := by
    by_contra! big
    obtain ⟨S, Sx, cS⟩ := exists_subset_card_eq (show 6 ≤ xᶜ.card from big)
    refine h.frei x univ x0 u0 bx ?_
    rw [bx]
    refine (sechser cS).mono fun y hy => ⟨hy.1, ?_, hy.2.2⟩
    have := compl_subset_compl.mpr Sx
    rw [compl_compl] at this
    exact this.trans_ssubset hy.2.1
  have LP' : L ⊆ P.erase β := fun t ht => mem_erase.mpr ⟨fun e => βL (e ▸ ht), h.teilL ht⟩
  have hP' : (P.erase β).card = p := by rw [card_erase_of_mem βP, hP]; rfl
  obtain ⟨Z, _, cZ⟩ := exists_subset_card_eq (show 17 ≤ (univ : Finset (Fin (m+5))).card by
    rw [card_univ, Fintype.card_fin]; omega)
  refine h.graph17 cZ (fun x _ _ cx => leer (by rw [cc]; omega)) β (.inr ⟨u0, rfl⟩) ?_ ?_ ?_
  · -- every dual four-set contains a nonblue pair
    intro S _ cS
    by_contra! alle
    have six := sechs_drunter (c := c) (r := 2) (by omega) (by omega) (by rw [cS]; rfl) alle
    refine vier.unterhalb h LP' hP' hL (Y := Sᶜ) (by rw [cc, cS]; rfl) fun x x0 xS =>
      mem_erase.mpr ⟨fun bx => ?_, h.farben x x0⟩
    refine h.frei x univ x0 u0 bx ?_
    rw [bx]
    exact six.mono fun y hy => ⟨hy.1, xS.trans_ssubset hy.2.1, hy.2.2⟩
  · -- the colour of a nonblue pair is a lower anchor
    intro Q _ cQ nQ
    by_contra! no
    have cY : Qᶜ.card = m + 3 := by rw [cc, cQ]; rfl
    have Q0 := leer (x := Qᶜ) (by omega)
    obtain ⟨e, out, top, st⟩ := h.intervall (n := m+3) (P' := P) (L' := L) (H' := {β, c Qᶜ})
      (empty_subset Qᶜ) (by simp [cY]) h.teilL
      (insert_subset βP (singleton_subset_iff.mpr (h.farben _ Q0)))
      (fun x a _ => ⟨fun e => by simp [e] at a, h.farben x fun e => by simp [e] at a⟩)
      (fun t ht => .inl ht) (fun t ht => by
        rcases mem_insert.mp ht with rfl | ht
        · exact .inr ⟨univ, u0, rfl, subset_univ _⟩
        · exact .inr ⟨Qᶜ, Q0, (mem_singleton.mp ht).symm, Subset.refl _⟩)
    have eH : ({β, c Qᶜ} : Finset (Fin k)).erase β = {c Qᶜ} :=
      erase_insert (by simpa using Ne.symm nQ)
    refine farbe k _ P L _ β st βP (fun z hz bz => ?_) hP' (by rw [erase_eq_of_notMem βL, hL])
      (by rw [eH, card_singleton]) ?_
    · have := hoch _ (by simpa using hz.1) bz
      rw [cc, hebung_card out, card_empty] at this
      omega
    · rw [erase_eq_of_notMem βL, eH, inter_singleton_of_notMem no.1, card_empty]
  · -- no third colour on a triple or five-set above a nonblue pair
    intro Q T QT _ cQ cT nQ
    by_contra! no
    obtain ⟨F, TF, _, cF⟩ := exists_subsuperset_card_eq (subset_univ T) (show T.card ≤ 5 by omega)
      (by rw [card_univ, Fintype.card_fin]; omega)
    have Q0 := leer (x := Qᶜ) (by rw [cc]; omega)
    have T0 := leer (x := Tᶜ) (by rw [cc]; omega)
    refine zwei_oben dritte h LP' hP' hL (Y := Fᶜ) (by rw [cc, cF]; rfl) (fun x x0 xF => ?_) Q0 T0
      (compl_subset_compl.mpr (QT.trans TF)) (compl_subset_compl.mpr TF)
      (mem_erase.mpr ⟨nQ, h.farben _ Q0⟩) (mem_erase.mpr ⟨no.1, h.farben _ T0⟩) (Ne.symm no.2)
    refine mem_erase.mpr ⟨fun bx => ?_, h.farben x x0⟩
    have a := hoch x x0 bx
    have b := card_lt_card xF
    have := card_le_univ x
    rw [Fintype.card_fin] at this
    rw [cc] at a b
    omega

/-- A(5,3) from A(4,3). -/
theorem anker53 : Anker 5 3 17 :=
  Anker.graph (m := 12) le_rfl fuenf16 anker43 fuenf_z14 vier12

/-- A(6,4). -/
theorem anker64 : Anker 6 4 19 :=
  Anker.graph (m := 14) (by omega) sechs18 anker54 basis7 fuenf14

end Kern
