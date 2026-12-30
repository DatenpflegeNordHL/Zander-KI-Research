/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.Eins8h
import SevenColors.Neun

open Finset
namespace Kern

section
variable {k : ℕ} {c : Finset (Fin 22) → Fin k} {P L H : Finset (Fin k)} {t : Fin k}

/-- The new lower pairs. -/
def eins8Neu (c : Finset (Fin 22) → Fin k) (L : Finset (Fin k)) : Finset (Finset (Fin 22)) :=
  (univ.powersetCard 2).filter fun e => c e ∉ L

theorem eins8_mem_neu {e : Finset (Fin 22)} : e ∈ eins8Neu c L ↔ e.card = 2 ∧ c e ∉ L := by
  simp [eins8Neu, mem_powersetCard]

theorem eins8_offen {x : Finset (Fin 22)} (r : Stelle x) : Offen x :=
  offen_iff.mpr (by rcases r with r | r | r <;> omega)

theorem Eins8.zusatz (h : Eins8 c P L H) (hT : L ∩ H = {t}) {K : Finset (Fin k)} (KL : K ⊆ L)
    {B : Finset (Fin 22)} (hK : ∀ s ∈ K, ∃ e, e.card = 2 ∧ c eᶜ = s ∧ e ⊆ B) :
    ∃ E : Finset (Finset (Fin 22)), (∀ e ∈ E, e.card = 2) ∧ E.card ≤ 5 * (K.card + 1) ∧
      ∀ x ⊆ Bᶜ, Stelle x → c x ∈ insert t K → ∃ e ∈ E, e ⊆ x := by
  obtain ⟨tL, tH⟩ := Eins8.t_mem hT
  let M := (univ : Finset (Finset (Fin 22))).filter fun x =>
    (x ⊆ Bᶜ ∧ Stelle x ∧ c x ∈ insert t K) ∧ ∀ y, y ⊂ x → Stelle y → c y ≠ c x
  have memM {x} : x ∈ M ↔ (x ⊆ Bᶜ ∧ Stelle x ∧ c x ∈ insert t K) ∧
      ∀ y, y ⊂ x → Stelle y → c y ≠ c x := by
    simp only [M, mem_filter, mem_univ, true_and]
  have Mc : M.card ≤ 5 * (insert t K).card := by
    refine card_le_mul_card_image_of_maps_to (f := c) (fun x hx => (memM.mp hx).1.2.2) 5
      fun s hs => ?_
    by_contra! big
    obtain ⟨F, sub, F6⟩ := exists_subset_card_eq (show 6 ≤ _ from big)
    have inf (x) (hx : x ∈ F) := mem_filter.mp (sub hx)
    have six : Sechs c s fun x => Offen x ∧ x ⊆ Bᶜ ∧ Stelle x := by
      refine ⟨F, F6, fun x hx => ?_, fun x hx y hy ne xy => ?_⟩
      · obtain ⟨xM, cx⟩ := inf x hx
        obtain ⟨⟨a, b, _⟩, _⟩ := memM.mp xM
        exact ⟨cx, eins8_offen b, a, b⟩
      · obtain ⟨xM, cx⟩ := inf x hx
        obtain ⟨yM, cy⟩ := inf y hy
        exact (memM.mp yM).2 x (Finset.ssubset_iff_subset_ne.mpr ⟨xy, ne⟩) (memM.mp xM).1.2.1
          (cx.trans cy.symm)
    rcases mem_insert.mp hs with rfl | hs
    · exact h.st.beide _ tL tH (six.mono fun x hx => hx.1)
    · obtain ⟨e, e2, ce, eB⟩ := hK s hs
      have ec : eᶜ.card = 20 := by rw [card_compl, Fintype.card_fin, e2]
      refine h.st.unten eᶜ (offen_iff.mpr (by omega)) (by rw [ce]; exact KL hs) ?_
      rw [ce]
      refine six.mono fun x hx => ⟨hx.1, Finset.ssubset_iff_subset_ne.mpr
        ⟨hx.2.1.trans (compl_subset_compl.mpr eB), fun r => ?_⟩⟩
      have := hx.2.2
      rw [r] at this
      rcases this with r | r | r <;> omega
  have pick : ∀ x : Finset (Fin 22), ∃ e : Finset (Fin 22), x ∈ M → e ⊆ x ∧ e.card = 2 := by
    intro x
    by_cases hx : x ∈ M
    · obtain ⟨e, a, b⟩ := exists_subset_card_eq (show 2 ≤ x.card by
        rcases (memM.mp hx).1.2.1 with r | r | r <;> omega)
      exact ⟨e, fun _ => ⟨a, b⟩⟩
    · exact ⟨∅, fun a => (hx a).elim⟩
  choose f hf using pick
  refine ⟨M.image f, fun e he => ?_, (card_image_le.trans Mc).trans
    (Nat.mul_le_mul_left _ (card_insert_le _ _)), fun x xB rx cx => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp he
    exact (hf x hx).2
  · obtain ⟨y, hy, min⟩ := exists_min_image
      (x.powerset.filter fun y => Stelle y ∧ c y = c x) card
      ⟨x, mem_filter.mpr ⟨mem_powerset_self x, rx, rfl⟩⟩
    obtain ⟨yx, ry, cy⟩ := mem_filter.mp hy
    rw [mem_powerset] at yx
    have yM : y ∈ M := memM.mpr ⟨⟨yx.trans xB, ry, by rw [cy]; exact cx⟩, fun z zy rz cz => by
      have := min z (mem_filter.mpr ⟨mem_powerset.mpr (zy.subset.trans yx), rz, cz.trans cy⟩)
      have := card_lt_card zy
      omega⟩
    exact ⟨f y, mem_image_of_mem _ yM, (hf y yM).1.trans yx⟩

/-- Two colours: at most eight points. -/
theorem Eins8.acht (h : Eins8 c P L H) {a b : Fin k} (ab : a ≠ b) (aL : a ∈ L) (bL : b ∈ L)
    {Y : Finset (Fin 22)} (paar : ∀ e ⊆ Y, e.card = 2 → c e ∈ L)
    (nur : ∀ x ⊆ Y, Stelle x → c x ∈ L → c x = a ∨ c x = b) : Y.card ≤ 8 := by
  by_contra! big
  obtain ⟨Y', Y'Y, Y9⟩ := exists_subset_card_eq (show 9 ≤ Y.card from big)
  obtain ⟨S, SY', S6, hT, hF⟩ := neun (fun T => decide (c T = a)) Y9
  have SY := SY'.trans Y'Y
  have p2 (U) (US : U ⊆ S) (U2 : U.card = 2) : c U = a ∨ c U = b :=
    nur U (US.trans SY) (.inl U2) (paar U (US.trans SY) U2)
  have sechs (v : Bool) (r u : Fin k) (uL : u ∈ L)
      (tv : ∀ T, c T = a ∨ c T = b → (decide (c T = a) = v → c T = r) ∧
        (decide (c T = a) = !v → c T = u) ∧ (c T ≠ u → c T = r))
      (big : 6 ≤ (Zwei (fun T => decide (c T = a)) v S).card) :
      Sechs c r fun x => Offen x ∧ x ⊂ S := by
    obtain ⟨F, sub, F6⟩ := exists_subset_card_eq big
    refine ⟨F, F6, fun T hT => ?_, fun T hT U hU ne s => ?_⟩
    · obtain ⟨TS, h'⟩ := mem_zwei.mp (sub hT)
      have pr (n : T.card < 6) : T ⊂ S :=
        Finset.ssubset_iff_subset_ne.mpr ⟨TS, fun e => by rw [e] at n; omega⟩
      rcases h' with ⟨T2, e⟩ | ⟨T4, e⟩
      · exact ⟨(tv T (p2 T TS T2)).1 e, eins8_offen (.inl T2), pr (by omega)⟩
      · obtain ⟨x, y⟩ := h.vierer T4 uL (eins8_paarvierer T4 fun U UT U2 =>
          (tv U (p2 U (UT.trans TS) U2)).2.1 (e U UT U2))
        exact ⟨(tv T (nur T (TS.trans SY) (.inr (.inl T4)) x)).2.2 y,
          eins8_offen (.inr (.inl T4)), pr (by omega)⟩
    · obtain ⟨_, h1⟩ := mem_zwei.mp (sub (mem_coe.mp hT))
      obtain ⟨_, h2⟩ := mem_zwei.mp (sub (mem_coe.mp hU))
      have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨s, ne⟩)
      rcases h1 with ⟨T2, e⟩ | ⟨T4, _⟩ <;> rcases h2 with ⟨U2, _⟩ | ⟨U4, e'⟩
      · omega
      · have := e' T s T2
        rw [e] at this
        cases v <;> simp at this
      · omega
      · omega
  obtain ⟨x, y, z⟩ := h.sechser S6 aL bL ab
    (sechs true a b bL (fun T h => by rcases h with h | h <;> simp [h, ab, ab.symm]) hT)
    (sechs false b a aL (fun T h => by rcases h with h | h <;> simp [h, ab, ab.symm]) hF)
  exact (nur S SY (.inr (.inr S6)) x).elim y z

/-- One colour: at most three points. -/
theorem Eins8.dreier (h : Eins8 c P L H) {a : Fin k} (aL : a ∈ L) {Y : Finset (Fin 22)}
    (Y4 : Y.card = 4) (paar : ∀ e ⊆ Y, e.card = 2 → c e ∈ L)
    (nur : ∀ x ⊆ Y, Stelle x → c x ∈ L → c x = a) : False := by
  obtain ⟨x, y⟩ := h.vierer Y4 aL (eins8_paarvierer Y4 fun p pY p2 =>
    nur p pY (.inl p2) (paar p pY p2))
  exact y (nur Y (Subset.refl _) (.inr (.inl Y4)) x)

theorem Eins8.oben_neu (h : Eins8 c P L H) {e : Finset (Fin 22)} (e2 : e.card = 2)
    (neu : c eᶜ ∉ H) : c eᶜ ∈ L := h.spiegel.paar (X := e) e2 neu

theorem Eins8.ne_t (hT : L ∩ H = {t}) {s : Fin k} (sH : s ∉ H) : s ≠ t := fun e =>
  sH (e ▸ (Eins8.t_mem hT).2)

theorem Eins8.viele (h : Eins8 c P L H) (hT : L ∩ H = {t}) {e : Finset (Fin 22)}
    (e2 : e.card = 2) (neu : c eᶜ ∉ H) (B : Finset (Fin 22)) :
    6 ≤ ((eins8Neu c L).filter fun x => Disjoint x B).card + 2 * B.card := by
  obtain ⟨tL, tH⟩ := Eins8.t_mem hT
  have sL := h.oben_neu e2 neu
  have st := Eins8.ne_t hT neu
  obtain ⟨E, hE, E10, tr⟩ := h.zusatz hT (K := {c eᶜ}) (singleton_subset_iff.mpr sL) (B := e ∪ B)
    fun s hs => ⟨e, e2, (mem_singleton.mp hs).symm, subset_union_left⟩
  rw [card_singleton] at E10
  set V := (e ∪ B)ᶜ with hV
  have Vc : 20 ≤ V.card + B.card := by
    rw [hV, card_compl, Fintype.card_fin]
    have := card_union_le e B
    omega
  let X := (eins8Neu c L).filter fun x => x ⊆ V
  let E' := E.filter fun x => x ⊆ V
  obtain ⟨S, SV, frei, le⟩ := eins8_unabh 2 _ (V := V) (E := X ∪ E') rfl fun x hx => by
    rcases mem_union.mp hx with hx | hx
    · exact ⟨(eins8_mem_neu.mp (mem_filter.mp hx).1).1, (mem_filter.mp hx).2⟩
    · exact ⟨hE x (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩
  have c1 := card_union_le X E'
  have c2 : E'.card ≤ E.card := card_filter_le _ _
  have c3 : X.card ≤ ((eins8Neu c L).filter fun x => Disjoint x B).card := by
    refine card_le_card fun x hx => ?_
    obtain ⟨a, b⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨a, disjoint_left.mpr fun q qx qB =>
      mem_compl.mp (b qx) (mem_union_right _ qB)⟩
  have rest : (L \ {t, c eᶜ}).card = 2 := by
    rw [card_sdiff_of_subset (insert_subset tL (singleton_subset_iff.mpr sL)), h.l4,
      card_pair st.symm]
  obtain ⟨a, b, ab, Eab⟩ := card_eq_two.mp rest
  have aL := (mem_sdiff.mp (show a ∈ L \ {t, c eᶜ} by simp [Eab])).1
  have bL := (mem_sdiff.mp (show b ∈ L \ {t, c eᶜ} by simp [Eab])).1
  have S8 : S.card ≤ 8 := h.acht ab aL bL (fun p pS p2 => by
      by_contra pL
      exact frei p (mem_union_left _ (mem_filter.mpr ⟨eins8_mem_neu.mpr ⟨p2, pL⟩, pS.trans SV⟩)) pS)
    fun x xS rx xL => by
      have : c x ∈ L \ {t, c eᶜ} := mem_sdiff.mpr ⟨xL, fun m => by
        obtain ⟨p, pE, px⟩ := tr x (xS.trans SV) rx m
        exact frei p (mem_union_right _ (mem_filter.mpr ⟨pE, (px.trans xS).trans SV⟩))
          (px.trans xS)⟩
      simpa [Eab] using this
  omega

/-- **Two new upper colours** force five disjoint new pairs at the bottom. -/
theorem Eins8.fuenf (h : Eins8 c P L H) (hT : L ∩ H = {t}) {e f : Finset (Fin 22)}
    (e2 : e.card = 2) (f2 : f.card = 2) (ne : c eᶜ ∉ H) (nf : c fᶜ ∉ H) (ef : c eᶜ ≠ c fᶜ) :
    ∃ M ⊆ eins8Neu c L, M.card = 5 ∧ Eins8Disj M := by
  obtain ⟨tL, tH⟩ := Eins8.t_mem hT
  have eL := h.oben_neu e2 ne
  have fL := h.oben_neu f2 nf
  have et := Eins8.ne_t hT ne
  have ft := Eins8.ne_t hT nf
  obtain ⟨E, hE, E15, tr⟩ := h.zusatz hT (K := {c eᶜ, c fᶜ})
    (insert_subset eL (singleton_subset_iff.mpr fL)) (B := e ∪ f) fun s hs => by
      rcases mem_insert.mp hs with rfl | hs
      · exact ⟨e, e2, rfl, subset_union_left⟩
      · exact ⟨f, f2, (mem_singleton.mp hs).symm, subset_union_right⟩
  rw [card_pair ef] at E15
  have rest : (L \ {t, c eᶜ, c fᶜ}).card = 1 := by
    rw [card_sdiff_of_subset (insert_subset tL (insert_subset eL (singleton_subset_iff.mpr fL))),
      h.l4, card_insert_of_notMem (by simp [et.symm, ft.symm]), card_pair ef]
  obtain ⟨a, Ea⟩ := card_eq_one.mp rest
  have aL := (mem_sdiff.mp (show a ∈ L \ {t, c eᶜ, c fᶜ} by simp [Ea])).1
  refine eins8_fuenfer (V := (e ∪ f)ᶜ) ?_ (fun x hx => (eins8_mem_neu.mp hx).1) E15 hE
    fun S SV S4 => ?_
  · rw [card_compl, Fintype.card_fin]
    have := card_union_le e f
    omega
  · by_contra! frei
    refine h.dreier aL S4 (fun p pS p2 => ?_) fun x xS rx xL => ?_
    · by_contra pL
      exact frei p (mem_union_left _ (eins8_mem_neu.mpr ⟨p2, pL⟩)) pS
    · have : c x ∈ L \ {t, c eᶜ, c fᶜ} := mem_sdiff.mpr ⟨xL, fun m => by
        obtain ⟨p, pE, px⟩ := tr x (xS.trans SV) rx m
        exact frei p (mem_union_right _ pE) (px.trans xS)⟩
      simpa [Ea] using this

end
end Kern
