/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.Acht

open Finset
namespace Kern

section
variable {d k : ℕ} {c : Finset (Fin d) → Fin k} {P L H : Finset (Fin k)}

theorem Auf.vorrat (h : System c P L H) (V : Finset (Fin d)) {m : ℕ}
    (gross : 5 * (L ∩ H).card + m ≤ V.card) :
    ∃ S ⊆ V, S.card = m ∧ ∀ x ⊆ S, Offen x → c x ∉ L ∩ H := by
  let M := (univ : Finset (Finset (Fin d))).filter fun x =>
    (Offen x ∧ c x ∈ L ∩ H) ∧ ∀ y, y ⊂ x → Offen y → c y ∉ L ∩ H
  have memM {x} : x ∈ M ↔ (Offen x ∧ c x ∈ L ∩ H) ∧ ∀ y, y ⊂ x → Offen y → c y ∉ L ∩ H := by
    simp only [M, mem_filter, mem_univ, true_and]
  have M15 := h.antikette M (fun x hx => (memM.mp hx).1) fun x hx y hy s => by
    by_contra ne
    exact (memM.mp hy).2 x (Finset.ssubset_iff_subset_ne.mpr ⟨s, ne⟩) (memM.mp hx).1.1
      (memM.mp hx).1.2
  have pick : ∀ x : Finset (Fin d), ∃ Z : Finset (Fin d), Z.card ≤ 1 ∧ (x ∈ M → ∃ a ∈ x, a ∈ Z) := by
    intro x
    by_cases hx : x ∈ M
    · obtain ⟨a, ha⟩ := card_pos.mp (memM.mp hx).1.1.card_pos
      exact ⟨{a}, by simp, fun _ => ⟨a, ha, by simp⟩⟩
    · exact ⟨∅, by simp, fun a => (hx a).elim⟩
  choose Z Z1 hZ using pick
  have Zc : (M.biUnion Z).card ≤ M.card * 1 := card_biUnion_le_card_mul M Z 1 fun x _ => Z1 x
  have := le_card_sdiff (M.biUnion Z) V
  obtain ⟨S, SV, Sm⟩ := exists_subset_card_eq (show m ≤ (V \ M.biUnion Z).card by omega)
  refine ⟨S, SV.trans sdiff_subset, Sm, fun x xS ox cx => ?_⟩
  obtain ⟨y, hy, min⟩ := exists_min_image
    (x.powerset.filter fun y => Offen y ∧ c y ∈ L ∩ H) card
    ⟨x, mem_filter.mpr ⟨mem_powerset_self x, ox, cx⟩⟩
  obtain ⟨yx, oy, cy⟩ := mem_filter.mp hy
  have yM : y ∈ M := memM.mpr ⟨⟨oy, cy⟩, fun z zy oz cz => by
    have := min z (mem_filter.mpr ⟨mem_powerset.mpr (zy.subset.trans (mem_powerset.mp yx)), oz, cz⟩)
    have := card_lt_card zy
    omega⟩
  obtain ⟨a, ay, aZ⟩ := hZ y yM
  exact (mem_sdiff.mp (SV (xS (mem_powerset.mp yx ay)))).2 (mem_biUnion.mpr ⟨y, yM, aZ⟩)

theorem sechs_ebene {F : Finset (Finset (Fin d))} {t : Fin k} {Q : Finset (Fin d) → Prop} {r : ℕ}
    (six : 6 ≤ F.card) (hF : ∀ x ∈ F, c x = t ∧ Q x) (rk : ∀ x ∈ F, x.card = r) : Sechs c t Q := by
  obtain ⟨E, sub, E6⟩ := exists_subset_card_eq six
  exact ⟨E, E6, fun x hx => hF x (sub hx), fun x hx y hy ne s =>
    ne (eq_of_subset_of_card_le s (by rw [rk x (sub hx), rk y (sub hy)]))⟩

end

section
variable {k : ℕ} {c : Finset (Fin 22) → Fin k} {P L H : Finset (Fin k)} {l : Fin k}

structure Lage (c : Finset (Fin 22) → Fin k) (P L H : Finset (Fin k)) (l : Fin k) : Prop where
  st : System c P L H
  p8 : P.card = 8
  l4 : L.card = 4
  h4 : H.card = 4
  s3 : (L ∩ H).card = 3
  lL : l ∈ L
  lH : l ∉ H
  rest : ∀ t ∈ L, t ≠ l → t ∈ L ∩ H

theorem Lage.sperre (h : Lage c P L H l) {X : Finset (Fin 22)} {n : ℕ} (size : X.card + n = 22)
    (six : Sechs c l fun x => Offen x ∧ x ⊂ X) (N : Finset (Fin k))
    (neu : ∀ t ∈ N, t ∉ L ∧ ∃ g, Offen g ∧ c g = t ∧ g ⊆ X)
    (aus : ∀ s, Aus 7 n (3 + N.card) 4 s) : False := by
  refine h.st.abzug (p := 7) (n := n) (B := {l}) (L' := L.erase l ∪ N) (H' := H) (subset_univ X)
    (by rw [card_univ, Fintype.card_fin]; omega) (singleton_subset_iff.mpr (h.st.teilL h.lL))
    (by simp [h.p8]) ?_ ?_ ?_ ?_ (fun t ht => .inl ht) ?_
  · intro x a b m
    exact h.st.gesperrt h.lL six (offen_zwischen a b) a.subset (mem_singleton.mp m)
  · intro t ht m
    rw [mem_singleton.mp m] at ht
    rcases mem_union.mp ht with ht | ht
    · exact notMem_erase _ _ ht
    · exact (neu l ht).1 h.lL
  · intro t ht m
    exact h.lH (mem_singleton.mp m ▸ ht)
  · intro t ht
    rcases mem_union.mp ht with ht | ht
    · exact .inl (mem_of_mem_erase ht)
    · exact .inr (neu t ht).2
  · rw [card_union_of_disjoint (disjoint_left.mpr fun t a b =>
      (neu t b).1 (mem_of_mem_erase a)), card_erase_of_mem h.lL, h.l4, h.h4]
    exact aus

theorem Lage.vierer (h : Lage c P L H l) {Q : Finset (Fin 22)} (Q4 : Q.card = 4)
    (frei : ∀ x ⊆ Q, Offen x → c x ∉ L ∩ H) : ∃ X ⊆ Q, X.card = 2 ∧ c X ∉ L := by
  by_contra! alt
  have mono (X) (XQ : X ⊆ Q) (X2 : X.card = 2) : c X = l := by
    by_contra ne
    exact frei X XQ (offen_iff.mpr (by omega)) (h.rest _ (alt X XQ X2) ne)
  have oQ : Offen Q := offen_iff.mpr (by omega)
  have six : Sechs c l fun x => Offen x ∧ x ⊂ Q := by
    refine sechs_ebene (F := Q.powersetCard 2) (r := 2) (by rw [card_powersetCard, Q4]; decide)
      (fun x hx => ?_) fun x hx => (mem_powersetCard.mp hx).2
    obtain ⟨xQ, x2⟩ := mem_powersetCard.mp hx
    exact ⟨mono x xQ x2, offen_iff.mpr (by omega), Finset.ssubset_iff_subset_ne.mpr
      ⟨xQ, fun e => by rw [e] at x2; omega⟩⟩
  have cQ : c Q ∉ L := fun m => frei Q (Subset.refl _) oQ
    (h.rest _ m (h.st.gesperrt h.lL six oQ (Subset.refl _)))
  refine h.sperre (n := 18) (by omega) six {c Q} (fun t ht => ?_) sieben18voll
  rw [mem_singleton.mp ht]
  exact ⟨cQ, Q, oQ, rfl, Subset.refl _⟩

/-- The dual side. -/
theorem Lage.spiegel (h : Lage c P L H l) : ∃ m, Lage (dual c) P H L m := by
  have e := card_sdiff_add_card_inter H L
  rw [inter_comm, h.s3, h.h4] at e
  obtain ⟨m, hm⟩ := card_eq_one.mp (show (H \ L).card = 1 by omega)
  have mem : m ∈ H \ L := by simp [hm]
  exact ⟨m, h.st.spiegel, h.p8, h.h4, h.l4, by rw [inter_comm]; exact h.s3, (mem_sdiff.mp mem).1,
    (mem_sdiff.mp mem).2, fun t tH ne => mem_inter.mpr ⟨tH, by
      by_contra tL
      have : t ∈ H \ L := mem_sdiff.mpr ⟨tH, tL⟩
      rw [hm] at this
      exact ne (mem_singleton.mp this)⟩⟩

theorem Lage.einer (h : Lage c P L H l) (x : Fin 22) : c {x} ∈ L := by
  by_contra neu
  obtain ⟨m, h'⟩ := h.spiegel
  obtain ⟨Q, Qx, Q4, frei⟩ := h'.st.vorrat (univ.erase x) (m := 4) (by
    rw [h'.s3, card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin]; decide)
  obtain ⟨Y, YQ, Y2, cY⟩ := h'.vierer Q4 frei
  replace cY : c Yᶜ ∉ H := cY
  have xY : x ∉ Y := fun m => notMem_erase x _ (Qx (YQ m))
  have Yc : Yᶜ.card = 20 := by rw [card_compl, Fintype.card_fin, Y2]
  refine h.st.abzug (p := 8) (n := 19) (B := ∅) (X := {x}) (Y := Yᶜ) (L' := insert (c {x}) L)
    (H' := insert (c Yᶜ) H) (by simpa using xY) (by rw [Yc, card_singleton]) (empty_subset _)
    (by simp [h.p8]) (by simp) (by simp) (by simp) (fun t ht => ?_) (fun t ht => ?_) ?_
  · rcases mem_insert.mp ht with rfl | ht
    · exact .inr ⟨{x}, offen_iff.mpr (by simp), rfl, Subset.refl _⟩
    · exact .inl ht
  · rcases mem_insert.mp ht with rfl | ht
    · exact .inr ⟨Yᶜ, offen_iff.mpr (by omega), rfl, Subset.refl _⟩
    · exact .inl ht
  · rw [card_insert_of_notMem neu, card_insert_of_notMem cY, h.l4, h.h4]
    exact acht19m

theorem Lage.siebener (h : Lage c P L H l) : ∃ S : Finset (Fin 22), S.card = 7 ∧
    (∀ x ⊆ S, Offen x → c x ∉ L ∩ H) ∧ (∀ a ∈ S, c {a} = l) ∧ ∃ v, v ∉ L ∧
      (∀ U ⊆ S, U.card = 6 → c U = v) ∧ ∀ e ⊆ S, e.card = 2 → c e ∉ L → c e = v := by
  obtain ⟨S, _, S7, frei⟩ := h.st.vorrat univ (m := 7) (by rw [h.s3]; simp)
  have eins (a) (ha : a ∈ S) : c {a} = l := by
    by_contra ne
    exact frei {a} (singleton_subset_iff.mpr ha) (offen_iff.mpr (by simp)) (h.rest _ (h.einer a) ne)
  have six (U) (US : U ⊆ S) (U6 : U.card = 6) : Sechs c l fun x => Offen x ∧ x ⊂ U := by
    refine sechs_ebene (F := U.powersetCard 1) (r := 1) (by rw [card_powersetCard, U6]; decide)
      (fun x hx => ?_) fun x hx => (mem_powersetCard.mp hx).2
    obtain ⟨xU, x1⟩ := mem_powersetCard.mp hx
    obtain ⟨a, rfl⟩ := card_eq_one.mp x1
    exact ⟨eins a (US (xU (mem_singleton_self a))), offen_iff.mpr (by simp),
      Finset.ssubset_iff_subset_ne.mpr ⟨xU, fun e => by rw [← e] at U6; simp at U6⟩⟩
  have neu6 (U) (US : U ⊆ S) (U6 : U.card = 6) : c U ∉ L := fun m =>
    frei U US (offen_iff.mpr (by omega)) (h.rest _ m
      (h.st.gesperrt h.lL (six U US U6) (offen_iff.mpr (by omega)) (Subset.refl _)))

  have gleich (U) (US : U ⊆ S) (U6 : U.card = 6) (a b) (aU : a ⊆ U) (bU : b ⊆ U) (oa : Offen a)
      (ob : Offen b) (ca : c a ∉ L) (cb : c b ∉ L) : c a = c b := by
    by_contra ne
    refine h.sperre (n := 16) (by omega) (six U US U6) {c a, c b} (fun t ht => ?_)
      (by rw [card_pair ne]; exact sieben16)
    rcases mem_insert.mp ht with rfl | ht
    · exact ⟨ca, a, oa, rfl, aU⟩
    · rw [mem_singleton.mp ht]
      exact ⟨cb, b, ob, rfl, bU⟩
  have paar (U) (US : U ⊆ S) (U4 : 4 ≤ U.card) : ∃ e ⊆ U, e.card = 2 ∧ c e ∉ L := by
    obtain ⟨Q, QU, Q4⟩ := exists_subset_card_eq U4
    obtain ⟨e, eQ, r⟩ := h.vierer Q4 fun x hx => frei x (hx.trans (QU.trans US))
    exact ⟨e, eQ.trans QU, r⟩
  obtain ⟨e₀, e₀S, e₀2, ce₀⟩ := paar S (Subset.refl _) (by omega)
  have zwei (e) (eS : e ⊆ S) (e2 : e.card = 2) (ce : c e ∉ L) : c e = c e₀ := by
    obtain ⟨U, eU, US, U6⟩ := exists_subsuperset_card_eq (union_subset eS e₀S)
      ((card_union_le _ _).trans (show _ ≤ 6 by omega)) (by omega)
    exact gleich U US U6 e e₀ (subset_union_left.trans eU) (subset_union_right.trans eU)
      (offen_iff.mpr (by omega)) (offen_iff.mpr (by omega)) ce ce₀
  refine ⟨S, S7, frei, eins, c e₀, ce₀, fun U US U6 => ?_, zwei⟩
  obtain ⟨e, eU, e2, ce⟩ := paar U US (by omega)
  rw [← zwei e (eU.trans US) e2 ce]
  exact gleich U US U6 U e (Subset.refl _) eU (offen_iff.mpr (by omega))
    (offen_iff.mpr (by omega)) (neu6 U US U6) ce

theorem Lage.achter (h : Lage c P L H l) {S : Finset (Fin 22)} (S7 : S.card = 7)
    (frei : ∀ y ⊆ S, Offen y → c y ∉ L ∩ H) (eins : ∀ a ∈ S, c {a} = l) {v : Fin k} (vL : v ∉ L)
    (sechser : ∀ U ⊆ S, U.card = 6 → c U = v)
    (paare : ∀ e ⊆ S, e.card = 2 → c e ∉ L → c e = v) {x : Fin 22} (xS : x ∉ S)
    (wenig : (((insert x S).powersetCard 3).filter fun y => c y ∈ L ∩ H).card ≤ 4) :
    c (insert x S) ∈ L ∩ H := by
  by_contra nT
  have R8 : (insert x S).card = 8 := by rw [card_insert_of_notMem xS, S7]
  have oR : Offen (insert x S) := offen_iff.mpr (by omega)
  have paar (U) (US : U ⊆ S) (U4 : 4 ≤ U.card) : ∃ e ⊆ U, e.card = 2 ∧ c e = v := by
    obtain ⟨Q, QU, Q4⟩ := exists_subset_card_eq U4
    obtain ⟨e, eQ, e2, ce⟩ := h.vierer Q4 fun y hy => frei y (hy.trans (QU.trans US))
    exact ⟨e, eQ.trans QU, e2, paare e (eQ.trans (QU.trans US)) e2 ce⟩
  have kein : ¬ (v ∈ H ∨ ∃ y, insert x S ⊆ y ∧ Offen y ∧ c y = v) := by
    intro da

    have weg (e) (eS : e ⊆ S) (e2 : e.card = 2) (ce : c e = v) (z) (ez : e ⊆ z) (xz : x ∈ z)
        (zR : z ⊆ insert x S) (z6 : z.card ≤ 6) : c z ≠ v := by
      intro cz
      have xe : x ∉ e := fun m => xS (eS m)
      have oe : Offen e := offen_iff.mpr (by omega)
      let F := insert z ((S \ e).image fun a => S.erase a)
      have inF {y} (hy : y ∈ F) : y = z ∨ (x ∉ y ∧ e ⊆ y ∧ y ⊆ S ∧ y.card = 6) := by
        rcases mem_insert.mp hy with r | hy
        · exact .inl r
        · obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
          obtain ⟨aS, ae⟩ := mem_sdiff.mp ha
          exact .inr ⟨fun m => xS (mem_of_mem_erase m), fun i hi =>
            mem_erase.mpr ⟨fun e => ae (e ▸ hi), eS hi⟩, erase_subset _ _,
            by rw [card_erase_of_mem aS, S7]⟩
      have F6 : F.card = 6 := by
        have : z ∉ (S \ e).image fun a => S.erase a := fun m => by
          obtain ⟨a, _, r⟩ := mem_image.mp m
          exact xS (mem_of_mem_erase (r ▸ xz))
        rw [card_insert_of_notMem this, card_image_of_injOn, card_sdiff_of_subset eS, S7, e2]
        intro a ha b hb r
        by_contra ne
        have aS := (mem_sdiff.mp (mem_coe.mp ha)).1
        have : a ∈ S.erase b := mem_erase.mpr ⟨ne, aS⟩
        rw [← show S.erase a = S.erase b from r] at this
        exact notMem_erase _ _ this
      have info (y) (hy : y ∈ F) : c y = v ∧ Offen y ∧ e ⊂ y ∧ y ⊂ insert x S := by
        rcases inF hy with rfl | ⟨a, b, r, s⟩
        · have := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨ez, fun r => xe (by rw [r]; exact xz)⟩)
          exact ⟨cz, offen_iff.mpr (by omega), Finset.ssubset_iff_subset_ne.mpr
            ⟨ez, fun r => xe (by rw [r]; exact xz)⟩, Finset.ssubset_iff_subset_ne.mpr
            ⟨zR, fun r => by rw [r] at z6; omega⟩⟩
        · exact ⟨sechser y r s, offen_iff.mpr (by omega), Finset.ssubset_iff_subset_ne.mpr
            ⟨b, fun r => by rw [r] at e2; omega⟩, Finset.ssubset_iff_subset_ne.mpr
            ⟨r.trans (subset_insert _ _), fun r => by rw [r] at s; omega⟩⟩
      have anti : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin 22))) := by
        intro y hy w hw ne s
        have := card_le_card s
        rcases inF (mem_coe.mp hy) with rfl | ⟨a, _, _, b⟩ <;>
          rcases inF (mem_coe.mp hw) with rfl | ⟨a', _, _, b'⟩
        · exact ne rfl
        · exact a' (s xz)
        · exact ne (eq_of_subset_of_card_le s (by omega))
        · exact ne (eq_of_subset_of_card_le s (by omega))
      rcases da with vH | ⟨y, Ry, oy, cy⟩
      · refine h.st.oben e oe (by rw [ce]; exact vH) ⟨F, F6, fun y hy => ?_, anti⟩
        obtain ⟨a, b, r, _⟩ := info y hy
        exact ⟨a.trans ce.symm, b, r⟩
      · refine h.st.frei e y oe oy (ce.trans cy.symm) ⟨F, F6, fun w hw => ?_, anti⟩
        obtain ⟨a, b, r, s⟩ := info w hw
        exact ⟨a.trans ce.symm, b, r, s.trans_subset Ry⟩

    have dreier (e) (eS : e ⊆ S) (e2 : e.card = 2) (ce : c e = v) : c (insert x e) ∈ L := by
      have xe : x ∉ e := fun m => xS (eS m)
      have z3 : (insert x e).card = 3 := by rw [card_insert_of_notMem xe, e2]
      by_contra neu
      have ne := weg e eS e2 ce (insert x e) (subset_insert _ _) (mem_insert_self _ _)
        (insert_subset_insert _ eS) (by omega)
      refine h.st.abzug (p := 8) (n := 19) (B := ∅) (X := insert x e) (Y := univ)
        (L' := insert (c (insert x e)) (insert v L)) (H' := H) (subset_univ _)
        (by rw [card_univ, Fintype.card_fin, z3]) (empty_subset _)
        (by simp [h.p8]) (by simp) (by simp) (by simp) (fun t ht => ?_) (fun t ht => .inl ht) ?_
      · rcases mem_insert.mp ht with rfl | ht
        · exact .inr ⟨_, offen_iff.mpr (by omega), rfl, Subset.refl _⟩
        · rcases mem_insert.mp ht with rfl | ht
          · exact .inr ⟨e, offen_iff.mpr (by omega), ce, subset_insert _ _⟩
          · exact .inl ht
      · rw [card_insert_of_notMem (fun m => (mem_insert.mp m).elim ne neu),
          card_insert_of_notMem vL, h.l4, h.h4]
        exact acht19

    have alle (F) (FS : F ⊆ S) (F5 : F.card = 5) : c (insert x F) ∈ L ∩ H := by
      have xF : x ∉ F := fun m => xS (FS m)
      have W6 : (insert x F).card = 6 := by rw [card_insert_of_notMem xF, F5]
      have oW : Offen (insert x F) := offen_iff.mpr (by omega)
      let g (p : Finset (Fin 22)) := if c p = l then p else insert x p
      have gF (p) (hp : p ⊆ F) : g p ∩ F = p := by
        dsimp only [g]
        split
        · exact inter_eq_left.mpr hp
        · rw [insert_inter_of_notMem xF, inter_eq_left.mpr hp]
      have gi (p) (hp : p ∈ F.powersetCard 2) (q) (hq : q ∈ F.powersetCard 2) (s : g p ⊆ g q) :
          p = q := by
        obtain ⟨pF, p2⟩ := mem_powersetCard.mp hp
        obtain ⟨qF, q2⟩ := mem_powersetCard.mp hq
        refine eq_of_subset_of_card_le ?_ (by omega)
        rw [← gF p pF, ← gF q qF]
        exact inter_subset_inter s (Subset.refl _)
      have schlecht : ((F.powersetCard 2).filter fun p => c (g p) ≠ l).card ≤ 4 := by
        refine (card_le_card_of_injOn g (fun p hp => ?_) fun p hp q hq e => ?_).trans wenig
        · obtain ⟨hp, ne⟩ := mem_filter.mp (mem_coe.mp hp)
          obtain ⟨pF, p2⟩ := mem_powersetCard.mp hp
          have pS := pF.trans FS
          by_cases cp : c p = l
          · exact (ne (by simp only [g, cp, ite_true])).elim
          have gp : g p = insert x p := by simp only [g, cp, ite_false]
          have pL : c p ∉ L := fun m => frei p pS (offen_iff.mpr (by omega)) (h.rest _ m cp)
          rw [gp] at ne ⊢
          refine mem_coe.mpr (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset_insert _ pS, ?_⟩,
            h.rest _ (dreier p pS p2 (paare p pS p2 pL)) ne⟩)
          rw [card_insert_of_notMem fun m => xF (pF m), p2]
        · exact gi p (mem_filter.mp (mem_coe.mp hp)).1 q (mem_filter.mp (mem_coe.mp hq)).1
            (Eq.subset e)
      have ten := card_filter_add_card_filter_not (s := F.powersetCard 2) (fun p => c (g p) = l)
      rw [card_powersetCard, F5, show Nat.choose 5 2 = 10 from rfl] at ten
      have six : Sechs c l fun y => Offen y ∧ y ⊂ insert x F := by
        obtain ⟨E, sub, E6⟩ := exists_subset_card_eq
          (show 6 ≤ ((F.powersetCard 2).filter fun p => c (g p) = l).card by
            have : ((F.powersetCard 2).filter fun p => ¬ c (g p) = l).card ≤ 4 := schlecht
            omega)
        refine ⟨E.image g, ?_, fun y hy => ?_, fun y hy z hz ne s => ?_⟩
        · rw [card_image_iff.mpr fun p hp q hq e => gi p (mem_filter.mp (sub (mem_coe.mp hp))).1 q
            (mem_filter.mp (sub (mem_coe.mp hq))).1 (Eq.subset e), E6]
        · obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
          obtain ⟨hp, cp⟩ := mem_filter.mp (sub hp)
          obtain ⟨pF, p2⟩ := mem_powersetCard.mp hp
          have lo : p ⊆ g p := by
            dsimp only [g]; split
            · exact Subset.refl _
            · exact subset_insert _ _
          have hi : g p ⊆ insert x p := by
            dsimp only [g]; split
            · exact subset_insert _ _
            · exact Subset.refl _
          have a := card_le_card lo
          have b := (card_le_card hi).trans (card_insert_le _ _)
          exact ⟨cp, offen_iff.mpr (by omega), Finset.ssubset_iff_subset_ne.mpr
            ⟨hi.trans (insert_subset_insert _ pF), fun e => by rw [e] at b; omega⟩⟩
        · obtain ⟨p, hp, rfl⟩ := mem_image.mp (mem_coe.mp hy)
          obtain ⟨q, hq, rfl⟩ := mem_image.mp (mem_coe.mp hz)
          exact ne (by rw [gi p (mem_filter.mp (sub hp)).1 q (mem_filter.mp (sub hq)).1 s])
      obtain ⟨e, eF, e2, ce⟩ := paar F FS (by omega)
      have nv := weg e (eF.trans FS) e2 ce (insert x F) (eF.trans (subset_insert _ _))
        (mem_insert_self _ _) (insert_subset_insert _ FS) (by omega)
      refine h.rest _ ?_ (h.st.gesperrt h.lL six oW (Subset.refl _))
      by_contra neu
      refine h.sperre (n := 16) (by omega) six {c (insert x F), v} (fun t ht => ?_)
        (by rw [card_pair nv]; exact sieben16)
      rcases mem_insert.mp ht with rfl | ht
      · exact ⟨neu, _, oW, rfl, Subset.refl _⟩
      · rw [mem_singleton.mp ht]
        exact ⟨vL, e, offen_iff.mpr (by omega), ce, eF.trans (subset_insert _ _)⟩
    have xF {F} (hF : F ∈ S.powersetCard 5) : x ∉ F := fun m => xS ((mem_powersetCard.mp hF).1 m)
    have := h.st.antikette ((S.powersetCard 5).image (insert x)) (fun y hy => by
        obtain ⟨F, hF, rfl⟩ := mem_image.mp hy
        obtain ⟨FS, F5⟩ := mem_powersetCard.mp hF
        exact ⟨offen_iff.mpr (by rw [card_insert_of_notMem (xF hF), F5]; omega), alle F FS F5⟩)
      fun y hy z hz s => by
        obtain ⟨F, hF, rfl⟩ := mem_image.mp hy
        obtain ⟨G, hG, rfl⟩ := mem_image.mp hz
        exact eq_of_subset_of_card_le s (by
          rw [card_insert_of_notMem (xF hF), card_insert_of_notMem (xF hG),
            (mem_powersetCard.mp hF).2, (mem_powersetCard.mp hG).2])
    rw [h.s3, card_image_iff.mpr fun F hF G hG e => by
      rw [← erase_insert (xF (mem_coe.mp hF)), ← erase_insert (xF (mem_coe.mp hG)), e],
      card_powersetCard, S7] at this
    exact absurd this (by decide)
  push Not at kein
  obtain ⟨vH, oben⟩ := kein
  have six : Sechs c l fun y => Offen y ∧ y ⊂ insert x S := by
    refine sechs_ebene (F := S.powersetCard 1) (r := 1) (by rw [card_powersetCard, S7]; decide)
      (fun y hy => ?_) fun y hy => (mem_powersetCard.mp hy).2
    obtain ⟨yS, y1⟩ := mem_powersetCard.mp hy
    obtain ⟨a, rfl⟩ := card_eq_one.mp y1
    exact ⟨eins a (yS (mem_singleton_self a)), offen_iff.mpr (by simp),
      Finset.ssubset_iff_subset_ne.mpr ⟨yS.trans (subset_insert _ _), fun e => by
        rw [← e] at R8; simp at R8⟩⟩
  have cl := h.st.gesperrt h.lL six oR (Subset.refl _)
  have cL : c (insert x S) ∉ L := fun m => nT (h.rest _ m cl)
  have vl : v ≠ l := fun e => vL (e ▸ h.lL)
  obtain ⟨U, US, U6⟩ := exists_subset_card_eq (show 6 ≤ S.card by omega)
  refine h.st.abzug (p := 6) (n := 14) (B := {l, v}) (X := insert x S) (Y := univ)
    (L' := insert (c (insert x S)) (L.erase l)) (H' := H) (subset_univ _)
    (by rw [card_univ, Fintype.card_fin, R8]) (insert_subset (h.st.teilL h.lL)
      (singleton_subset_iff.mpr (by
        rw [← sechser U US U6]; exact h.st.farben U (offen_iff.mpr (by omega)))))
    (by rw [h.p8, card_pair vl.symm]) (fun y a b m => ?_) (fun t ht m => ?_) (fun t ht m => ?_)
    (fun t ht => ?_) (fun t ht => .inl ht) ?_
  · rcases mem_insert.mp m with m | m
    · exact h.st.gesperrt h.lL six (offen_zwischen a b) a.subset m
    · exact oben y a.subset (offen_zwischen a b) (mem_singleton.mp m)
  · rcases mem_insert.mp ht with rfl | ht
    · rcases mem_insert.mp m with m | m
      · exact cl m
      · exact oben _ (Subset.refl _) oR (mem_singleton.mp m)
    · rcases mem_insert.mp m with rfl | m
      · exact notMem_erase _ _ ht
      · exact vL (mem_singleton.mp m ▸ mem_of_mem_erase ht)
  · rcases mem_insert.mp m with rfl | m
    · exact h.lH ht
    · exact vH (mem_singleton.mp m ▸ ht)
  · rcases mem_insert.mp ht with rfl | ht
    · exact .inr ⟨_, oR, rfl, Subset.refl _⟩
    · exact .inl (mem_of_mem_erase ht)
  · rw [card_insert_of_notMem fun m => cL (mem_of_mem_erase m), card_erase_add_one h.lL, h.l4, h.h4]
    exact sechs14m

theorem Lage.seite (h : Lage c P L H l) :
    ∃ S : Finset (Fin 22), S.card = 7 ∧ ∀ x ∉ S, c (insert x S) ∈ L ∩ H := by
  obtain ⟨S, S7, frei, eins, v, vL, sechser, paare⟩ := h.siebener
  refine ⟨S, S7, ?_⟩
  have enth {x : Fin 22} {y : Finset (Fin 22)} (yR : y ⊆ insert x S) (oy : Offen y)
      (cy : c y ∈ L ∩ H) : x ∈ y := by
    by_contra xy
    exact frei y ((subset_insert_iff_of_notMem xy).mp yR) oy cy
  have treff : ∀ x, ∃ z, x ∉ S → z ⊆ insert x S ∧ Offen z ∧ c z ∈ L ∩ H := by
    intro x
    by_cases xS : x ∈ S
    · exact ⟨∅, fun a => (a xS).elim⟩
    by_contra! none
    have oR : Offen (insert x S) := offen_iff.mpr (by rw [card_insert_of_notMem xS]; omega)
    refine (none (insert x S)).2 (Subset.refl _) oR
      (h.achter S7 frei eins vL sechser paare xS ?_)
    rw [filter_eq_empty_iff.mpr fun y hy => ?_]
    · simp
    · obtain ⟨yR, y3⟩ := mem_powersetCard.mp hy
      exact (none y).2 yR (offen_iff.mpr (by omega))
  choose z hz using treff
  intro x xS
  refine h.achter S7 frei eins vL sechser paare xS ?_
  by_contra! viel
  obtain ⟨a, ha, b, hb, ab⟩ := one_lt_card.mp (Nat.lt_of_lt_of_le (by decide : 1 < 5) viel)
  obtain ⟨ha, ca⟩ := mem_filter.mp ha
  obtain ⟨hb, cb⟩ := mem_filter.mp hb
  obtain ⟨aR, a3⟩ := mem_powersetCard.mp ha
  obtain ⟨bR, b3⟩ := mem_powersetCard.mp hb
  have oa : Offen a := offen_iff.mpr (by omega)
  have ob : Offen b := offen_iff.mpr (by omega)
  let W := Sᶜ.erase x
  have memW {y} (hy : y ∈ W) : y ≠ x ∧ y ∉ S :=
    ⟨ne_of_mem_erase hy, mem_compl.mp (mem_of_mem_erase hy)⟩

  have info {y} (hy : y ∈ insert a (insert b (W.image z))) : (y = a ∨ y = b) ∨
      ∃ w ∈ W, y = z w := by
    rcases mem_insert.mp hy with r | hy
    · exact .inl (.inl r)
    rcases mem_insert.mp hy with r | hy
    · exact .inl (.inr r)
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
    exact .inr ⟨w, hw, rfl⟩
  have aussen {u w : Fin 22} {y y' : Finset (Fin 22)} (uS : u ∉ S) (uy : u ∈ y)
      (yR : y' ⊆ insert w S) (s : y ⊆ y') : u = w :=
    (mem_insert.mp (yR (s uy))).resolve_right uS
  have zin {w} (hw : w ∈ W) : w ∈ z w :=
    enth (hz w (memW hw).2).1 (hz w (memW hw).2).2.1 (hz w (memW hw).2).2.2
  have rand {y} (r : y = a ∨ y = b) : x ∈ y ∧ y ⊆ insert x S ∧ y.card = 3 ∧ Offen y ∧
      c y ∈ L ∩ H := by
    rcases r with rfl | rfl
    · exact ⟨enth aR oa ca, aR, a3, oa, ca⟩
    · exact ⟨enth bR ob cb, bR, b3, ob, cb⟩
  have zi (u) (hu : u ∈ W) (w) (hw : w ∈ W) (s : z u ⊆ z w) : u = w :=
    aussen (memW hu).2 (zin hu) (hz w (memW hw).2).1 s
  have fremd {y w} (r : y = a ∨ y = b) (hw : w ∈ W) : y ≠ z w := fun e =>
    (memW hw).1 (aussen (memW hw).2 (zin hw) (rand r).2.1 (Eq.subset e.symm))
  have F16 : (insert a (insert b (W.image z))).card = 16 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_image_iff.mpr fun u hu w hw e =>
        zi u (mem_coe.mp hu) w (mem_coe.mp hw) (Eq.subset e),
      card_erase_of_mem (mem_compl.mpr xS), card_compl, Fintype.card_fin, S7]
    · intro m
      obtain ⟨w, hw, e⟩ := mem_image.mp m
      exact fremd (.inr rfl) hw e.symm
    · intro m
      rcases mem_insert.mp m with e | m
      · exact ab e
      · obtain ⟨w, hw, e⟩ := mem_image.mp m
        exact fremd (.inl rfl) hw e.symm
  have := h.st.antikette (insert a (insert b (W.image z))) (fun y hy => by
      rcases info hy with r | ⟨w, hw, rfl⟩
      · exact (rand r).2.2.2
      · exact (hz w (memW hw).2).2) fun y hy y' hy' s => by
    rcases info hy with r | ⟨w, hw, rfl⟩ <;> rcases info hy' with r' | ⟨w', hw', rfl⟩
    · exact eq_of_subset_of_card_le s (by rw [(rand r).2.2.1, (rand r').2.2.1])
    · exact ((memW hw').1 (aussen xS (rand r).1 (hz w' (memW hw').2).1 s).symm).elim
    · exact ((memW hw).1 (aussen (memW hw).2 (zin hw) (rand r').2.1 s)).elim
    · rw [zi w hw w' hw' s]
  rw [F16, h.s3] at this
  omega

end

/-- **Three common colours.** -/
theorem acht22_drei : Aus 8 22 4 4 3 := by
  intro k c P L H st p8 l4 h4 s3
  have e := card_sdiff_add_card_inter L H
  obtain ⟨l, hl⟩ := card_eq_one.mp (show (L \ H).card = 1 by omega)
  have mem : l ∈ L \ H := by simp [hl]
  have h : Lage c P L H l := ⟨st, p8, l4, h4, s3, (mem_sdiff.mp mem).1, (mem_sdiff.mp mem).2,
    fun t tL ne => mem_inter.mpr ⟨tL, by
      by_contra tH
      have : t ∈ L \ H := mem_sdiff.mpr ⟨tL, tH⟩
      rw [hl] at this
      exact ne (mem_singleton.mp this)⟩⟩
  obtain ⟨m, h'⟩ := h.spiegel
  obtain ⟨S, S7, hS⟩ := h.seite
  obtain ⟨D, D7, hD⟩ := h'.seite
  have : ∃ x ∉ S, ¬ insert x S ⊆ Dᶜ := by
    by_cases dis : Disjoint S D
    · obtain ⟨x, xD⟩ := card_pos.mp (show 0 < D.card by omega)
      exact ⟨x, disjoint_right.mp dis xD, fun s => mem_compl.mp (s (mem_insert_self _ _)) xD⟩
    · obtain ⟨a, aS, aD⟩ := not_disjoint_iff.mp dis
      obtain ⟨x, hx⟩ := card_pos.mp (show 0 < Sᶜ.card by
        rw [card_compl, Fintype.card_fin]; omega)
      exact ⟨x, mem_compl.mp hx, fun s => mem_compl.mp (s (mem_insert_of_mem aS)) aD⟩
  obtain ⟨x, xS, quer⟩ := this
  have R8 : (insert x S).card = 8 := by rw [card_insert_of_notMem xS, S7]
  have ob (y) (hy : y ∈ Dᶜ) : (insert y D)ᶜ.card = 14 ∧ (insert y D)ᶜ ⊆ Dᶜ :=
    ⟨by rw [card_compl, Fintype.card_fin, card_insert_of_notMem (mem_compl.mp hy), D7],
      compl_subset_compl.mpr (subset_insert _ _)⟩
  have F16 : (insert (insert x S) (Dᶜ.image fun y => (insert y D)ᶜ)).card = 16 := by
    rw [card_insert_of_notMem, card_image_iff.mpr, card_compl, Fintype.card_fin, D7]
    · intro y hy w hw e
      have e : insert y D = insert w D := compl_injective e
      have : y ∈ insert w D := e ▸ mem_insert_self y D
      exact (mem_insert.mp this).resolve_right (mem_compl.mp (mem_coe.mp hy))
    · intro m
      obtain ⟨y, hy, e⟩ := mem_image.mp m
      exact quer (e ▸ (ob y hy).2)
  have := st.antikette (insert (insert x S) (Dᶜ.image fun y => (insert y D)ᶜ)) (fun y hy => by
      rcases mem_insert.mp hy with rfl | hy
      · exact ⟨offen_iff.mpr (by omega), hS x xS⟩
      · obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
        exact ⟨offen_iff.mpr (by have := (ob w hw).1; omega), by
          rw [inter_comm]; exact hD w (mem_compl.mp hw)⟩) fun y hy z hz s => by
    rcases mem_insert.mp hy with rfl | hy <;> rcases mem_insert.mp hz with rfl | hz
    · rfl
    · obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
      exact (quer (s.trans (ob w hw).2)).elim
    · obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
      have := card_le_card s
      rw [(ob w hw).1, R8] at this
      omega
    · obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
      obtain ⟨w', hw', rfl⟩ := mem_image.mp hz
      exact eq_of_subset_of_card_le s (by rw [(ob w hw).1, (ob w' hw').1])
  rw [F16, s3] at this
  omega

end Kern
