/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.Eins8c
import Mathlib.Combinatorics.Hall.Basic

open Finset
namespace Kern

section
variable {α : Type*} [DecidableEq α]

theorem eins8_kanten {j : ℕ} (j2 : 2 ≤ j) (p : Finset α → Finset α) : ∀ (n : ℕ)
    (W : Finset (Finset α)), W.card = n → (∀ w ∈ W, w.card = j + 1 ∧ p w ⊆ w ∧ 2 ≤ (p w).card) →
    ∃ Z : Finset α, Z.card ≤ n ∧ (∀ w ∈ W, ∃ a ∈ p w, a ∈ Z) ∧
      ∀ u ∈ W, ∀ v ∈ W, u ≠ v → (u ∩ v).card = j → ∃ a ∈ u ∩ v, a ∈ Z := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro W Wn hW
  by_cases kante : ∃ u ∈ W, ∃ v ∈ W, u ≠ v ∧ (u ∩ v).card = j
  · obtain ⟨u, uW, v, vW, uv, uj⟩ := kante
    have v' : v ∈ W.erase u := mem_erase.mpr ⟨uv.symm, vW⟩
    have cd : ((W.erase u).erase v).card = n - 2 := by
      rw [card_erase_of_mem v', card_erase_of_mem uW]; omega
    have n2 : 2 ≤ n := by
      have := card_le_card (show {u, v} ⊆ W from insert_subset uW (singleton_subset_iff.mpr vW))
      rw [card_pair uv] at this; omega
    obtain ⟨Z, Zn, hZ, hE⟩ := ih (n-2) (by omega) _ cd fun w hw =>
      hW w (mem_of_mem_erase (mem_of_mem_erase hw))

    have punkt {w} (hw : w ∈ W) (sub : u ∩ v ⊆ w) : ∃ a ∈ p w, a ∈ u ∩ v := by
      by_contra! no
      obtain ⟨cw, pw, p2⟩ := hW w hw
      have : p w ⊆ w \ (u ∩ v) := fun a ha => mem_sdiff.mpr ⟨pw ha, no a ha⟩
      have := card_le_card this
      rw [card_sdiff_of_subset sub] at this
      omega
    obtain ⟨a, ap, aX⟩ := punkt uW inter_subset_left
    obtain ⟨b, bp, bX⟩ := punkt vW inter_subset_right
    obtain ⟨e, abe, eX, e2⟩ := exists_subsuperset_card_eq (n := 2)
      (show {a, b} ⊆ u ∩ v from insert_subset aX (singleton_subset_iff.mpr bX))
      (card_le_two) (by omega)
    have ae : a ∈ e := abe (mem_insert_self _ _)
    have be : b ∈ e := abe (mem_insert_of_mem (mem_singleton_self _))

    have treff {w z : Finset α} (cw : w.card = j + 1) (ew : e ⊆ w) (wz : (w ∩ z).card = j) :
        ∃ x ∈ w ∩ z, x ∈ e ∪ Z := by
      by_contra! no
      have : e ⊆ w \ (w ∩ z) := fun x hx =>
        mem_sdiff.mpr ⟨ew hx, fun m => no x m (mem_union_left _ hx)⟩
      have := card_le_card this
      rw [card_sdiff_of_subset inter_subset_left] at this
      omega
    refine ⟨e ∪ Z, (card_union_le _ _).trans (by omega), fun w hw => ?_, fun x hx y hy ne xy => ?_⟩
    · by_cases wu : w = u
      · subst wu; exact ⟨a, ap, mem_union_left _ ae⟩
      by_cases wv : w = v
      · subst wv; exact ⟨b, bp, mem_union_left _ be⟩
      obtain ⟨z, zp, zZ⟩ := hZ w (mem_erase.mpr ⟨wv, mem_erase.mpr ⟨wu, hw⟩⟩)
      exact ⟨z, zp, mem_union_right _ zZ⟩
    · have eu := eX.trans inter_subset_left
      have ev := eX.trans inter_subset_right
      have dreh (h : ∃ a ∈ y ∩ x, a ∈ e ∪ Z) : ∃ a ∈ x ∩ y, a ∈ e ∪ Z := by rwa [inter_comm]
      have xy' : (y ∩ x).card = j := by rwa [inter_comm]
      by_cases xu : x = u
      · exact treff (hW x hx).1 (xu ▸ eu) xy
      by_cases xv : x = v
      · exact treff (hW x hx).1 (xv ▸ ev) xy
      by_cases yu : y = u
      · exact dreh (treff (hW y hy).1 (yu ▸ eu) xy')
      by_cases yv : y = v
      · exact dreh (treff (hW y hy).1 (yv ▸ ev) xy')
      obtain ⟨z, zp, zZ⟩ := hE x (mem_erase.mpr ⟨xv, mem_erase.mpr ⟨xu, hx⟩⟩) y
        (mem_erase.mpr ⟨yv, mem_erase.mpr ⟨yu, hy⟩⟩) ne xy
      exact ⟨z, zp, mem_union_right _ zZ⟩
  · push Not at kante
    have pick : ∀ w, ∃ a : Finset α, a.card ≤ 1 ∧ (w ∈ W → ∃ x ∈ p w, x ∈ a) := by
      intro w
      by_cases hw : w ∈ W
      · obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (p w).card by have := (hW w hw).2.2; omega)
        exact ⟨{x}, by simp, fun _ => ⟨x, hx, by simp⟩⟩
      · exact ⟨∅, by simp, fun a => (hw a).elim⟩
    choose f f1 hf using pick
    refine ⟨W.biUnion f, (card_biUnion_le_card_mul W f 1 fun x _ => f1 x).trans (by omega),
      fun w hw => ?_, fun u hu v hv ne e => (kante u hu v hv ne e).elim⟩
    obtain ⟨x, hx, xf⟩ := hf w hw
    exact ⟨x, hx, mem_biUnion.mpr ⟨w, hw, xf⟩⟩

theorem eins8_loeschen {j n : ℕ} (j2 : 2 ≤ j) (M W : Finset (Finset α))
    (hM : ∀ m ∈ M, 2 ≤ m.card) (hW : ∀ w ∈ W, w.card = j + 1)
    (breit : ∀ F ⊆ M ∪ W, (∀ x ∈ F, ∀ y ∈ F, x ⊆ y → x = y) → F.card ≤ n)
    (antiM : ∀ x ∈ M, ∀ y ∈ M, x ⊆ y → x = y) (dis : ∀ m ∈ M, ∀ w ∈ W, ¬ w ⊆ m) :
    ∃ Z : Finset α, Z.card ≤ n ∧ (∀ m ∈ M, ∃ a ∈ m, a ∈ Z) ∧ (∀ w ∈ W, ∃ a ∈ w, a ∈ Z) ∧
      ∀ u ∈ W, ∀ v ∈ W, u ≠ v → (u ∩ v).card = j → ∃ a ∈ u ∩ v, a ∈ Z := by
  have antiW : ∀ x ∈ W, ∀ y ∈ W, x ⊆ y → x = y := fun x hx y hy s =>
    eq_of_subset_of_card_le s (by rw [hW x hx, hW y hy])
  have Wn := breit W subset_union_right antiW

  let N (m : ↥M) : Finset (Finset α ⊕ Fin (n - W.card)) :=
    ((W.filter fun w => m.1 ⊆ w).image Sum.inl) ∪ univ.image Sum.inr
  obtain ⟨f, inj, hf⟩ := (all_card_le_biUnion_card_iff_exists_injective N).mp (by
    intro S
    rcases S.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
    · simp
    let S' : Finset (Finset α) := S.image Subtype.val
    have cS : S'.card = S.card := card_image_of_injective _ Subtype.val_injective
    let G := W.filter fun w => ∃ m ∈ S', m ⊆ w
    have S'M {m} (hm : m ∈ S') : m ∈ M := by
      obtain ⟨x, _, rfl⟩ := mem_image.mp hm; exact x.2
    have anti := breit (S' ∪ (W \ G)) (union_subset_union (fun m hm => S'M hm) sdiff_subset) (by
      intro x hx y hy s
      rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
      · exact antiM x (S'M hx) y (S'M hy) s
      · obtain ⟨yW, yG⟩ := mem_sdiff.mp hy
        exact (yG (mem_filter.mpr ⟨yW, x, hx, s⟩)).elim
      · exact (dis y (S'M hy) x (mem_sdiff.mp hx).1 s).elim
      · exact antiW x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1 s)
    have gl : (W \ G).card = W.card - G.card := card_sdiff_of_subset (filter_subset _ _)
    rw [card_union_of_disjoint (disjoint_left.mpr fun x a b =>
      dis x (S'M a) x (mem_sdiff.mp b).1 (Subset.refl _)), cS, gl] at anti
    have GW : G.card ≤ W.card := card_le_card (filter_subset _ _)
    have sub : (G.image Sum.inl ∪ univ.image Sum.inr : Finset (Finset α ⊕ Fin (n - W.card))) ⊆
        S.biUnion N := by
      intro z hz
      rcases mem_union.mp hz with hz | hz
      · obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
        obtain ⟨wW, m, hm, mw⟩ := mem_filter.mp hw
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hm
        exact mem_biUnion.mpr ⟨x, hx, mem_union_left _ (mem_image_of_mem _
          (mem_filter.mpr ⟨wW, mw⟩))⟩
      · exact mem_biUnion.mpr ⟨s₀, hs₀, mem_union_right _ hz⟩
    have := card_le_card sub
    rw [card_union_of_disjoint (disjoint_left.mpr fun x a b => by
      obtain ⟨_, _, rfl⟩ := mem_image.mp a
      obtain ⟨_, _, e⟩ := mem_image.mp b
      cases e), card_image_of_injective _ Sum.inl_injective,
      card_image_of_injective _ Sum.inr_injective, card_univ, Fintype.card_fin] at this
    omega)
  -- Every ten-set gets the minimal hit assigned to it, or itself.
  have wahl : ∀ w, ∃ q : Finset α, w ∈ W → q ⊆ w ∧ 2 ≤ q.card ∧ ∀ m : ↥M, f m = .inl w → q = m.1 := by
    intro w
    by_cases h : ∃ m : ↥M, f m = .inl w
    · obtain ⟨m, hm⟩ := h
      refine ⟨m.1, fun _ => ⟨?_, hM _ m.2, fun m' h' => ?_⟩⟩
      · have := hf m
        rw [hm] at this
        rcases mem_union.mp this with t | t
        · obtain ⟨x, hx, e⟩ := mem_image.mp t
          cases e
          exact (mem_filter.mp hx).2
        · obtain ⟨_, _, e⟩ := mem_image.mp t
          cases e
      · rw [inj (hm.trans h'.symm)]
    · push Not at h
      exact ⟨w, fun hw => ⟨Subset.refl _, by rw [hW w hw]; omega, fun m hm => (h m hm).elim⟩⟩
  choose p hp using wahl
  obtain ⟨Z, Zn, hZ, hE⟩ := eins8_kanten j2 p _ W rfl fun w hw =>
    ⟨hW w hw, (hp w hw).1, (hp w hw).2.1⟩
  -- The free places.
  have frei : ∀ i : Fin (n - W.card), ∃ a : Finset α, a.card ≤ 1 ∧
      ∀ m : ↥M, f m = .inr i → ∃ x ∈ m.1, x ∈ a := by
    intro i
    by_cases h : ∃ m : ↥M, f m = .inr i
    · obtain ⟨m, hm⟩ := h
      obtain ⟨x, hx⟩ := card_pos.mp (show 0 < m.1.card by have := hM _ m.2; omega)
      exact ⟨{x}, by simp, fun m' h' => ⟨x, by rwa [← inj (hm.trans h'.symm)], by simp⟩⟩
    · push Not at h
      exact ⟨∅, by simp, fun m hm => (h m hm).elim⟩
  choose a a1 ha using frei
  refine ⟨Z ∪ univ.biUnion a, ?_, fun m hm => ?_, fun w hw => ?_, fun u hu v hv ne e => ?_⟩
  · have := card_biUnion_le_card_mul univ a 1 fun x _ => a1 x
    rw [card_univ, Fintype.card_fin] at this
    have := card_union_le Z (univ.biUnion a)
    omega
  · rcases r : f ⟨m, hm⟩ with w | i
    · have wW : w ∈ W := by
        have := hf ⟨m, hm⟩
        rw [r] at this
        rcases mem_union.mp this with t | t
        · obtain ⟨x, hx, e⟩ := mem_image.mp t
          cases e
          exact (mem_filter.mp hx).1
        · obtain ⟨_, _, e⟩ := mem_image.mp t
          cases e
      obtain ⟨x, hx, xZ⟩ := hZ w wW
      rw [(hp w wW).2.2 _ r] at hx
      exact ⟨x, hx, mem_union_left _ xZ⟩
    · obtain ⟨x, hx, xa⟩ := ha i _ r
      exact ⟨x, hx, mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _, xa⟩)⟩
  · obtain ⟨x, hx, xZ⟩ := hZ w hw
    exact ⟨x, (hp w hw).1 hx, mem_union_left _ xZ⟩
  · obtain ⟨x, hx, xZ⟩ := hE u hu v hv ne e
    exact ⟨x, hx, mem_union_left _ xZ⟩

end

section
variable {k : ℕ} {c : Finset (Fin 22) → Fin k} {P L H : Finset (Fin k)} {t : Fin k}

theorem Eins8.loeschen (h : Eins8 c P L H) (hT : L ∩ H = {t}) :
    ∃ V : Finset (Fin 22), 17 ≤ V.card ∧ (∀ x ⊆ V, 2 ≤ x.card → Offen x → c x ≠ t) ∧
      ∀ X ⊆ V, X.card = 9 → ¬ Eins8Sperrt c L H X := by
  obtain ⟨tL, tH⟩ := Eins8.t_mem hT
  let D := (univ : Finset (Finset (Fin 22))).filter fun x => (Offen x ∧ c x = t) ∧ 2 ≤ x.card
  have memD {x} : x ∈ D ↔ (Offen x ∧ c x = t) ∧ 2 ≤ x.card := by
    simp only [D, mem_filter, mem_univ, true_and]
  let W := D.filter fun x => x.card = 9 + 1
  let M := D.filter fun x => (∀ y ∈ D, y ⊆ x → y = x) ∧ x.card ≠ 9 + 1 ∧ ∀ w ∈ W, ¬ w ⊆ x
  have MD {x} (hx : x ∈ M) := mem_filter.mp hx
  have WD {x} (hx : x ∈ W) := mem_filter.mp hx
  obtain ⟨Z, Z5, ZM, ZW, ZE⟩ := eins8_loeschen (j := 9) (n := 5) (by omega) M W
    (fun m hm => (memD.mp (MD hm).1).2) (fun w hw => (WD hw).2) (fun F sub anti => by
      have := h.st.antikette F (fun x hx => by
        have xD : x ∈ D := (mem_union.mp (sub hx)).elim (fun m => (MD m).1) fun m => (WD m).1
        exact ⟨(memD.mp xD).1.1, by rw [hT, mem_singleton]; exact (memD.mp xD).1.2⟩) anti
      rwa [h.s1] at this)
    (fun x hx y hy s => (MD hy).2.1 x (MD hx).1 s) (fun m hm w hw => (MD hm).2.2.2 w hw)
  have treff {x} (xZ : x ⊆ Zᶜ) (ox : Offen x) (x2 : 2 ≤ x.card) : c x ≠ t := by
    intro cx
    obtain ⟨y, hy, min⟩ := exists_min_image (D.filter fun y => y ⊆ x) card
      ⟨x, mem_filter.mpr ⟨memD.mpr ⟨⟨ox, cx⟩, x2⟩, Subset.refl _⟩⟩
    obtain ⟨yD, yx⟩ := mem_filter.mp hy
    have : ∃ a ∈ y, a ∈ Z := by
      by_cases y10 : y.card = 9 + 1
      · exact ZW y (mem_filter.mpr ⟨yD, y10⟩)
      have klein (z) (zD : z ∈ D) (zy : z ⊆ y) : z = y := eq_of_subset_of_card_le zy
        (min z (mem_filter.mpr ⟨zD, zy.trans yx⟩))
      exact ZM y (mem_filter.mpr ⟨yD, klein, y10, fun w hw s =>
        y10 (klein w (WD hw).1 s ▸ (WD hw).2)⟩)
    obtain ⟨a, ay, aZ⟩ := this
    exact mem_compl.mp (xZ (yx ay)) aZ
  refine ⟨Zᶜ, by rw [card_compl, Fintype.card_fin]; omega, fun x xZ x2 ox => treff xZ ox x2, fun X XZ X9 sp => ?_⟩
  have oX : Offen X := offen_iff.mpr (by omega)
  refine h.nah hT X9 sp (treff XZ oX (by omega)) ?_
  by_contra! two
  obtain ⟨a, ha, b, hb, ab⟩ := one_lt_card.mp two
  obtain ⟨aX, ca⟩ := mem_filter.mp ha
  obtain ⟨bX, cb⟩ := mem_filter.mp hb
  rw [mem_compl] at aX bX
  have W' {x} (xX : x ∉ X) (cx : c (insert x X) = t) : insert x X ∈ W := by
    have cd : (insert x X).card = 9 + 1 := by rw [card_insert_of_notMem xX, X9]
    exact mem_filter.mpr ⟨memD.mpr ⟨⟨offen_iff.mpr (by omega), cx⟩, by omega⟩, cd⟩
  have e : insert a X ∩ insert b X = X := by
    ext x
    simp only [mem_inter, mem_insert]
    constructor
    · rintro ⟨r | r, s | s⟩
      · exact (ab (r.symm.trans s)).elim
      · exact s
      · exact r
      · exact r
    · exact fun r => ⟨.inr r, .inr r⟩
  obtain ⟨x, hx, xZ⟩ := ZE _ (W' aX ca) _ (W' bX cb) (fun eq => by
    have : a ∈ insert b X := eq ▸ mem_insert_self a X
    exact (mem_insert.mp this).elim ab aX) (by rw [e, X9])
  rw [e] at hx
  exact mem_compl.mp (XZ hx) xZ

end
end Kern
