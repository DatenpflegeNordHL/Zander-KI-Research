/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.Zwei8b
import TenColors.Acht3

open Finset
namespace Kern

theorem zwei8_sechser {k : ℕ} (g : Finset (Fin 22) → Fin k) {a b : Fin k}
    {Y : Finset (Fin 22)} (Y9 : Y.card = 9) {x y : Fin 22} (xY : x ∈ Y) (yY : y ∈ Y) (xy : x ≠ y)
    (h2 : ∀ U ⊆ Y, U.card = 2 → ¬ (x ∈ U ∧ y ∈ U) → g U = a ∨ g U = b)
    (ha : ∀ T ⊆ Y, T.card = 4 → ¬ (x ∈ T ∧ y ∈ T) → (∀ U ⊆ T, U.card = 2 → g U = a) → g T = b)
    (hb : ∀ T ⊆ Y, T.card = 4 → ¬ (x ∈ T ∧ y ∈ T) → (∀ U ⊆ T, U.card = 2 → g U = b) → g T = a) :
    ∃ S ⊆ Y, S.card = 6 ∧ Sechs g a (fun T => T ⊂ S ∧ (T.card = 2 ∨ T.card = 4)) ∧
      Sechs g b (fun T => T ⊂ S ∧ (T.card = 2 ∨ T.card = 4)) := by
  obtain ⟨S, SY, S6, h1, h0⟩ := zwei8_marke (fun T => decide (g T = a)) Y9 xY yY xy
  have key (v : Bool) (t : Fin k) (e : t = if v then a else b)
      (big : 6 ≤ (Zwei8m (fun T => decide (g T = a)) x y v S).card) :
      Sechs g t (fun T => T ⊂ S ∧ (T.card = 2 ∨ T.card = 4)) := by
    obtain ⟨F, sub, F6⟩ := exists_subset_card_eq big
    refine ⟨F, F6, fun T hT => ?_, fun T hT U hU ne s => ?_⟩
    · obtain ⟨hT, n⟩ := mem_filter.mp (sub hT)
      obtain ⟨TS, h⟩ := mem_zwei.mp hT
      have pr (n : T.card < 6) : T ⊂ S :=
        Finset.ssubset_iff_subset_ne.mpr ⟨TS, fun e => by rw [e] at n; omega⟩
      rcases h with ⟨T2, h⟩ | ⟨T4, h⟩
      · refine ⟨?_, pr (by omega), .inl T2⟩
        have := h2 T (TS.trans SY) T2 n
        cases v
        · simp only [decide_eq_false_iff_not] at h
          simpa [e] using this.resolve_left h
        · simpa [e] using h
      · refine ⟨?_, pr (by omega), .inr T4⟩
        cases v
        · simpa [e] using ha T (TS.trans SY) T4 n fun U UT U2 => by simpa using h U UT U2
        · simpa [e] using hb T (TS.trans SY) T4 n fun U UT U2 => by
            have := h U UT U2
            simp only [Bool.not_true, decide_eq_false_iff_not] at this
            exact (h2 U (UT.trans (TS.trans SY)) U2 fun m => n ⟨UT m.1, UT m.2⟩).resolve_left this
    · obtain ⟨_, h⟩ := mem_zwei.mp (mem_filter.mp (sub (mem_coe.mp hT))).1
      obtain ⟨_, h'⟩ := mem_zwei.mp (mem_filter.mp (sub (mem_coe.mp hU))).1
      have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨s, ne⟩)
      rcases h with ⟨T2, e⟩ | ⟨T4, _⟩ <;> rcases h' with ⟨U2, _⟩ | ⟨U4, e'⟩
      · omega
      · have := e' T s T2
        rw [e] at this
        cases v <;> simp at this
      · omega
      · omega
  exact ⟨S, SY, S6, key true a rfl h1, key false b rfl h0⟩

section
variable {k : ℕ} {c : Finset (Fin 22) → Fin k} {P L H : Finset (Fin k)} {A B : Fin k}

structure Zwei8 (c : Finset (Fin 22) → Fin k) (P L H : Finset (Fin k)) (A B : Fin k) : Prop where
  st : System c P L H
  p8 : P.card = 8
  l4 : L.card = 4
  h4 : H.card = 4
  s2 : (L ∩ H).card = 2
  AL : A ∈ L
  AH : A ∉ H
  BL : B ∈ L
  BH : B ∉ H
  AB : A ≠ B
  rest : ∀ t ∈ L, t ∈ L ∩ H ∨ t = A ∨ t = B

theorem Zwei8.aus (st : System c P L H) (p8 : P.card = 8) (l4 : L.card = 4) (h4 : H.card = 4)
    (s2 : (L ∩ H).card = 2) : ∃ A B, Zwei8 c P L H A B := by
  have e := card_sdiff_add_card_inter L H
  obtain ⟨A, B, AB, hl⟩ := card_eq_two.mp (show (L \ H).card = 2 by omega)
  have mA : A ∈ L \ H := by simp [hl]
  have mB : B ∈ L \ H := by simp [hl]
  exact ⟨A, B, st, p8, l4, h4, s2, (mem_sdiff.mp mA).1, (mem_sdiff.mp mA).2, (mem_sdiff.mp mB).1,
    (mem_sdiff.mp mB).2, AB, fun t tL => by
      by_cases tH : t ∈ H
      · exact .inl (mem_inter.mpr ⟨tL, tH⟩)
      · have : t ∈ L \ H := mem_sdiff.mpr ⟨tL, tH⟩
        rw [hl] at this
        simpa using Or.inr (a := t ∈ L ∩ H) this⟩

theorem Zwei8.spiegel (h : Zwei8 c P L H A B) : ∃ A' B', Zwei8 (dual c) P H L A' B' :=
  Zwei8.aus h.st.spiegel h.p8 h.h4 h.l4 (by rw [inter_comm]; exact h.s2)

theorem Zwei8.tausch (h : Zwei8 c P L H A B) : Zwei8 c P L H B A :=
  ⟨h.st, h.p8, h.l4, h.h4, h.s2, h.BL, h.BH, h.AL, h.AH, h.AB.symm, fun t tL =>
    (h.rest t tL).imp_right Or.symm⟩

theorem Zwei8.ab (h : Zwei8 c P L H A B) {X : Finset (Fin 22)} {n : ℕ} (size : X.card + n = 22)
    (D N : Finset (Fin k)) (DP : D ⊆ P) (DH : ∀ t ∈ D, t ∉ H)
    (weg : ∀ t ∈ D, ∀ x, Offen x → X ⊆ x → c x ≠ t)
    (neu : ∀ t ∈ N, t ∉ L ∧ t ∉ D ∧ ∃ g, Offen g ∧ c g = t ∧ g ⊆ X) {p l : ℕ} (pD : p + D.card = 8)
    (lD : (L \ D).card + N.card = l) (aus : ∀ s, Aus p n l 4 s) : False := by
  refine h.st.abzug (p := p) (n := n) (B := D) (L' := L \ D ∪ N) (H' := H) (subset_univ X)
    (by rw [card_univ, Fintype.card_fin]; omega) DP (by rw [h.p8, pD]) ?_ ?_ ?_ ?_
    (fun t ht => .inl ht) ?_
  · exact fun x a b m => weg _ m x (offen_zwischen a b) a.subset rfl
  · intro t ht
    rcases mem_union.mp ht with ht | ht
    · exact (mem_sdiff.mp ht).2
    · exact (neu t ht).2.1
  · exact fun t ht m => DH t m ht
  · intro t ht
    rcases mem_union.mp ht with ht | ht
    · exact .inl (mem_sdiff.mp ht).1
    · exact .inr (neu t ht).2.2
  · rw [card_union_of_disjoint (disjoint_left.mpr fun t a b =>
      (neu t b).1 (mem_sdiff.mp a).1), h.h4, lD]
    exact aus

theorem Zwei8.sperrA (h : Zwei8 c P L H A B) {X : Finset (Fin 22)} {n : ℕ} (size : X.card + n = 22)
    (six : Sechs c A fun x => Offen x ∧ x ⊂ X) (N : Finset (Fin k))
    (neu : ∀ t ∈ N, t ∉ L ∧ ∃ g, Offen g ∧ c g = t ∧ g ⊆ X) {l : ℕ} (Nl : 3 + N.card = l)
    (aus : ∀ s, Aus 7 n l 4 s) : False := by
  refine h.ab size {A} N (singleton_subset_iff.mpr (h.st.teilL h.AL))
    (fun t ht => mem_singleton.mp ht ▸ h.AH) (fun t ht x ox Xx => ?_) (fun t ht => ?_)
    (by rw [card_singleton]) (by
      rw [card_sdiff_of_subset (singleton_subset_iff.mpr h.AL), h.l4, card_singleton]; exact Nl) aus
  · rw [mem_singleton.mp ht]; exact h.st.gesperrt h.AL six ox Xx
  · exact ⟨(neu t ht).1, fun m => (neu t ht).1 (mem_singleton.mp m ▸ h.AL), (neu t ht).2⟩

theorem Zwei8.sperrAB (h : Zwei8 c P L H A B) {X : Finset (Fin 22)} {n : ℕ} (size : X.card + n = 22)
    (sA : Sechs c A fun x => Offen x ∧ x ⊂ X) (sB : Sechs c B fun x => Offen x ∧ x ⊂ X)
    (N : Finset (Fin k)) (neu : ∀ t ∈ N, t ∉ L ∧ ∃ g, Offen g ∧ c g = t ∧ g ⊆ X) {l : ℕ}
    (Nl : 2 + N.card = l) (aus : ∀ s, Aus 6 n l 4 s) : False := by
  have sub : ({A, B} : Finset (Fin k)) ⊆ L := insert_subset h.AL (singleton_subset_iff.mpr h.BL)
  have two : ({A, B} : Finset (Fin k)).card = 2 := card_pair h.AB
  refine h.ab size {A, B} N (sub.trans h.st.teilL) (fun t ht => ?_) (fun t ht x ox Xx => ?_)
    (fun t ht => ⟨(neu t ht).1, fun m => (neu t ht).1 (sub m), (neu t ht).2⟩) (by rw [two])
    (by rw [card_sdiff_of_subset sub, h.l4, two]; exact Nl) aus
  · rcases mem_insert.mp ht with rfl | ht
    · exact h.AH
    · rw [mem_singleton.mp ht]; exact h.BH
  · rcases mem_insert.mp ht with rfl | ht
    · exact h.st.gesperrt h.AL sA ox Xx
    · rw [mem_singleton.mp ht]; exact h.st.gesperrt h.BL sB ox Xx

/-- Six hits of equal size below `X`. -/
theorem zwei8_unter {t : Fin k} {F : Finset (Finset (Fin 22))} {X : Finset (Fin 22)} {r : ℕ}
    (r0 : 0 < r) (rX : r < X.card) (six : 6 ≤ F.card)
    (hF : ∀ x ∈ F, c x = t ∧ x ⊆ X ∧ x.card = r) :
    Sechs c t fun x => Offen x ∧ x ⊂ X := by
  refine sechs_ebene six (fun x hx => ?_) fun x hx => (hF x hx).2.2
  obtain ⟨a, b, e⟩ := hF x hx
  have : X.card ≤ 22 := by simpa using card_le_univ X
  exact ⟨a, offen_iff.mpr (by omega),
    Finset.ssubset_iff_subset_ne.mpr ⟨b, fun h => by rw [h] at e; omega⟩⟩

theorem Zwei8.vierer (h : Zwei8 c P L H A B) {T : Finset (Fin 22)} (T4 : T.card = 4)
    (mono : ∀ U ⊆ T, U.card = 2 → c U = A) : c T ∈ L ∧ c T ≠ A := by
  have oT : Offen T := offen_iff.mpr (by omega)
  have six : Sechs c A fun x => Offen x ∧ x ⊂ T :=
    zwei8_unter (F := T.powersetCard 2) (r := 2) (by omega) (by omega)
      (by rw [card_powersetCard, T4]; decide) fun x hx => by
        obtain ⟨a, b⟩ := mem_powersetCard.mp hx
        exact ⟨mono x a b, a, b⟩
  refine ⟨?_, h.st.gesperrt h.AL six oT (Subset.refl _)⟩
  by_contra neu
  exact h.sperrA (n := 18) (by omega) six {c T} (fun t ht => by
    rw [mem_singleton.mp ht]; exact ⟨neu, T, oT, rfl, Subset.refl _⟩) (by simp) sieben18voll

theorem Zwei8.neuner (h : Zwei8 c P L H A B) {Y : Finset (Fin 22)} (Y9 : Y.card = 9)
    (frei : ∀ T ⊆ Y, Offen T → 2 ≤ T.card → c T ∉ L ∩ H) : ∃ U ⊆ Y, U.card = 2 ∧ c U ∉ L := by
  by_contra! alt
  have o (T : Finset (Fin 22)) (TY : T ⊆ Y) (T2 : 2 ≤ T.card) : Offen T :=
    offen_iff.mpr (by have := card_le_card TY; omega)
  have ab (T) (TY : T ⊆ Y) (T2 : 2 ≤ T.card) (TL : c T ∈ L) : c T = A ∨ c T = B :=
    (h.rest _ TL).resolve_left (frei T TY (o T TY T2) T2)
  obtain ⟨x, hx, y, hy, xy⟩ := one_lt_card.mp (show 1 < Y.card by omega)
  obtain ⟨S, SY, S6, sA, sB⟩ := zwei8_sechser c Y9 hx hy xy
    (fun U UY U2 _ => ab U UY U2.ge (alt U UY U2))
    (fun T TY T4 _ m => (ab T TY (by omega) (h.vierer T4 m).1).resolve_left (h.vierer T4 m).2)
    (fun T TY T4 _ m => (ab T TY (by omega) (h.tausch.vierer T4 m).1).resolve_right
      (h.tausch.vierer T4 m).2)
  have mk {t : Fin k} (s : Sechs c t fun T => T ⊂ S ∧ (T.card = 2 ∨ T.card = 4)) :
      Sechs c t fun x => Offen x ∧ x ⊂ S := s.mono fun x hx =>
    ⟨o x (hx.1.subset.trans SY) (by rcases hx.2 with r | r <;> omega), hx.1⟩
  have oS := o S SY (by omega)
  have neu : c S ∉ L := fun m => by
    rcases ab S SY (by omega) m with e | e
    · exact h.st.gesperrt h.AL (mk sA) oS (Subset.refl _) e
    · exact h.st.gesperrt h.BL (mk sB) oS (Subset.refl _) e
  exact h.sperrAB (n := 16) (by omega) (mk sA) (mk sB) {c S} (fun t ht => by
    rw [mem_singleton.mp ht]; exact ⟨neu, S, oS, rfl, Subset.refl _⟩) (by rw [card_singleton])
    fun s => (sechs16 s).dual

theorem Zwei8.paar (h : Zwei8 c P L H A B) (Z : Finset (Fin 22)) (Z3 : Z.card ≤ 3) :
    ∃ U, Disjoint U Z ∧ U.card = 2 ∧ c U ∉ L := by
  obtain ⟨Y, YZ, Y9, frei⟩ := h.st.vorrat Zᶜ (m := 9) (by
    rw [h.s2, card_compl, Fintype.card_fin]; omega)
  obtain ⟨U, UY, U2, n⟩ := h.neuner Y9 fun T TY o _ => frei T TY o
  exact ⟨U, disjoint_left.mpr fun a aU aZ => mem_compl.mp (YZ (UY aU)) aZ, U2, n⟩

theorem Zwei8.gegen (h : Zwei8 c P L H A B) (Z : Finset (Fin 22)) (Z3 : Z.card ≤ 3) :
    ∃ U, Disjoint U Z ∧ U.card = 2 ∧ c Uᶜ ∉ H := by
  obtain ⟨_, _, h'⟩ := h.spiegel
  exact h'.paar Z Z3

/-- **The rule for three-sets.** -/
theorem Zwei8.dreier (h : Zwei8 c P L H A B) {a b : Finset (Fin 22)} (oa : Offen a) (ob : Offen b)
    (three : (a ∪ b).card ≤ 3) (ca : c a ∉ L) (cb : c b ∉ L) : c a = c b := by
  by_contra ne
  obtain ⟨T, abT, _, T3⟩ := exists_subsuperset_card_eq (subset_univ (a ∪ b)) three (by simp)
  refine h.ab (X := T) (n := 19) (by omega) ∅ {c a, c b} (empty_subset _) (by simp) (by simp)
    (fun t ht => ⟨?_, notMem_empty _, ?_⟩) (by simp) (by rw [sdiff_empty, h.l4, card_pair ne])
    acht19
  · rcases mem_insert.mp ht with rfl | ht
    · exact ca
    · rw [mem_singleton.mp ht]; exact cb
  · rcases mem_insert.mp ht with rfl | ht
    · exact ⟨a, oa, rfl, subset_union_left.trans abT⟩
    · exact ⟨b, ob, (mem_singleton.mp ht).symm, subset_union_right.trans abT⟩

theorem Zwei8.stoss (h : Zwei8 c P L H A B) {a b : Finset (Fin 22)} (a2 : a.card = 2)
    (b2 : b.card = 2) {p : Fin 22} (pa : p ∈ a) (pb : p ∈ b) (ca : c a ∉ L) (cb : c b ∉ L) :
    c a = c b := by
  refine h.dreier (offen_iff.mpr (by omega)) (offen_iff.mpr (by omega)) ?_ ca cb
  have := card_union_add_card_inter a b
  have := card_pos.mpr ⟨p, mem_inter.mpr ⟨pa, pb⟩⟩
  omega

/-! ### Two different new colours of pairs -/

/-- Pairs of colour `t` in `S`. -/
def zwei8_von (c : Finset (Fin 22) → Fin k) (t : Fin k) (S : Finset (Fin 22)) :
    Finset (Finset (Fin 22)) := (S.powersetCard 2).filter fun e => c e = t

theorem Zwei8.sechs (h : Zwei8 c P L H A B) {S u v : Finset (Fin 22)} (S6 : S.card = 6) (uS : u ⊆ S)
    (vS : v ⊆ S) (u2 : u.card = 2) (v2 : v.card = 2) (cu : c u ∉ L) (cv : c v ∉ L)
    (ne : c u ≠ c v) : (zwei8_von c A S).card ≤ 5 := by
  by_contra! big
  refine h.sperrA (X := S) (n := 16) (by omega) (zwei8_unter (r := 2) (by omega) (by omega) big
    fun x hx => ?_) {c u, c v} (fun t ht => ?_) (by rw [card_pair ne]) sieben16
  · obtain ⟨a, b⟩ := mem_filter.mp hx
    obtain ⟨a, r⟩ := mem_powersetCard.mp a
    exact ⟨b, a, r⟩
  · rcases mem_insert.mp ht with rfl | ht
    · exact ⟨cu, u, offen_iff.mpr (by omega), rfl, uS⟩
    · rw [mem_singleton.mp ht]; exact ⟨cv, v, offen_iff.mpr (by omega), rfl, vS⟩

theorem Zwei8.acht (h : Zwei8 c P L H A B) {S u v : Finset (Fin 22)} (S8 : S.card = 8) (uS : u ⊆ S)
    (vS : v ⊆ S) (u2 : u.card = 2) (v2 : v.card = 2) (cu : c u ∉ L) (cv : c v ∉ L)
    (ne : c u ≠ c v) : ¬ (6 ≤ (zwei8_von c A S).card ∧ 6 ≤ (zwei8_von c B S).card) := by
  rintro ⟨a, b⟩
  have mk {t : Fin k} (big : 6 ≤ (zwei8_von c t S).card) : Sechs c t fun x => Offen x ∧ x ⊂ S :=
    zwei8_unter (r := 2) (by omega) (by omega) big fun x hx => by
      obtain ⟨a, b⟩ := mem_filter.mp hx
      obtain ⟨a, r⟩ := mem_powersetCard.mp a
      exact ⟨b, a, r⟩
  refine h.sperrAB (X := S) (n := 14) (by omega) (mk a) (mk b) {c u, c v} (fun t ht => ?_)
    (by rw [card_pair ne]) sechs14m
  rcases mem_insert.mp ht with rfl | ht
  · exact ⟨cu, u, offen_iff.mpr (by omega), rfl, uS⟩
  · rw [mem_singleton.mp ht]; exact ⟨cv, v, offen_iff.mpr (by omega), rfl, vS⟩

structure Zwei8Teil (c : Finset (Fin 22) → Fin k) (L : Finset (Fin k)) (A B : Fin k)
    (R S : Finset (Fin 22)) : Prop where
  dis : Disjoint R S
  kreuz : ∀ p ∈ R, ∀ q ∈ S, c {p, q} = A ∨ c {p, q} = B
  altR : ∀ u ⊆ R, u.card = 2 → c u ∈ L → c u = A ∨ c u = B
  altS : ∀ u ⊆ S, u.card = 2 → c u ∈ L → c u = A ∨ c u = B
  neuR : ∃ u ⊆ R, u.card = 2 ∧ c u ∉ L
  neuS : ∃ u ⊆ S, u.card = 2 ∧ c u ∉ L
  versch : ∀ u ⊆ R, ∀ v ⊆ S, u.card = 2 → v.card = 2 → c u ∉ L → c v ∉ L → c u ≠ c v

variable {R S : Finset (Fin 22)}

theorem Zwei8Teil.symm (z : Zwei8Teil c L A B R S) : Zwei8Teil c L A B S R :=
  ⟨z.dis.symm, fun p hp q hq => by rw [pair_comm]; exact z.kreuz q hq p hp, z.altS, z.altR, z.neuS,
    z.neuR, fun u uS v vR u2 v2 cu cv => (z.versch v vR u uS v2 u2 cv cu).symm⟩

/-- The cross pairs, counted by their point in `U`. -/
theorem zwei8_kreuz {X U : Finset (Fin 22)} (dis : Disjoint X U) (t : Fin k) :
    ∑ q ∈ U, (X.filter fun p => c {p, q} = t).card ≤ (zwei8_von c t (X ∪ U)).card := by
  rw [← card_sigma]
  refine card_le_card_of_injOn (fun z => {z.2, z.1}) (fun z hz => ?_) fun z hz w hw e => ?_
  · obtain ⟨a, b⟩ := mem_sigma.mp (mem_coe.mp hz)
    obtain ⟨b, e⟩ := mem_filter.mp b
    exact mem_coe.mpr (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset (mem_union_left _ b)
      (singleton_subset_iff.mpr (mem_union_right _ a)),
      card_pair fun h => disjoint_left.mp dis b (h ▸ a)⟩, e⟩)
  · obtain ⟨z1, z2⟩ := z
    obtain ⟨w1, w2⟩ := w
    obtain ⟨a, b⟩ := mem_sigma.mp (mem_coe.mp hz)
    obtain ⟨a', b'⟩ := mem_sigma.mp (mem_coe.mp hw)
    replace b := (mem_filter.mp b).1
    replace b' := (mem_filter.mp b').1
    dsimp only at a b a' b' e
    have e1 : z2 ∈ ({w2, w1} : Finset (Fin 22)) := by rw [← e]; simp
    have e2 : z1 ∈ ({w2, w1} : Finset (Fin 22)) := by rw [← e]; simp
    simp only [mem_insert, mem_singleton] at e1 e2
    have h1 : z2 = w2 := e1.resolve_right fun h => disjoint_left.mp dis b (h ▸ a')
    have h2 : z1 = w1 := e2.resolve_left fun h => disjoint_left.mp dis (h ▸ b') a
    rw [h1, h2]

theorem Zwei8Teil.summe (z : Zwei8Teil c L A B R S) (AB : A ≠ B) {X : Finset (Fin 22)} (XR : X ⊆ R)
    {q : Fin 22} (qS : q ∈ S) :
    (X.filter fun p => c {p, q} = A).card + (X.filter fun p => c {p, q} = B).card = X.card := by
  rw [← card_filter_add_card_filter_not (s := X) (fun p => c {p, q} = A)]
  congr 2
  exact filter_congr fun p hp => ⟨fun e h => AB (h.symm.trans e), fun h =>
    (z.kreuz p (XR hp) q qS).resolve_left h⟩

theorem Zwei8Teil.vier (z : Zwei8Teil c L A B R S) (h : Zwei8 c P L H A B) {Q u : Finset (Fin 22)}
    (QR : Q ⊆ R) (Q4 : Q.card = 4) (uQ : u ⊆ Q) (u2 : u.card = 2) (cu : c u ∉ L)
    (F : Finset (Finset (Fin 22))) (F3 : F.card = 3)
    (hF : ∀ e ∈ F, e ⊆ Q ∧ e.card = 2 ∧ c e ∈ L) : False := by
  obtain ⟨v, vS, v2, cv⟩ := z.neuS
  have dQv : Disjoint Q v := disjoint_of_subset_left QR (disjoint_of_subset_right vS z.dis)
  have S6 : (Q ∪ v).card = 6 := by rw [card_union_of_disjoint dQv, Q4, v2]
  have ne := z.versch u (uQ.trans QR) v vS u2 v2 cu cv
  have a := h.sechs S6 (uQ.trans subset_union_left) subset_union_right u2 v2 cu cv ne
  have b := h.tausch.sechs S6 (uQ.trans subset_union_left) subset_union_right u2 v2 cu cv ne
  have split (t : Fin k) : (F.filter fun e => c e = t).card +
      ∑ q ∈ v, (Q.filter fun p => c {p, q} = t).card ≤ (zwei8_von c t (Q ∪ v)).card := by
    have inner : (zwei8_von c t Q).card + ∑ q ∈ v, (Q.filter fun p => c {p, q} = t).card ≤
        (zwei8_von c t (Q ∪ v)).card := by

      have sub : zwei8_von c t Q ⊆ zwei8_von c t (Q ∪ v) := fun e he => by
        obtain ⟨p, q⟩ := mem_filter.mp he
        obtain ⟨p, r⟩ := mem_powersetCard.mp p
        exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨p.trans subset_union_left, r⟩, q⟩
      have : ∑ q ∈ v, (Q.filter fun p => c {p, q} = t).card ≤
          (zwei8_von c t (Q ∪ v) \ zwei8_von c t Q).card := by
        rw [← card_sigma]
        refine card_le_card_of_injOn (fun z => {z.2, z.1}) (fun z hz => ?_) fun z hz w hw e => ?_
        · obtain ⟨a, b⟩ := mem_sigma.mp (mem_coe.mp hz)
          obtain ⟨b, e⟩ := mem_filter.mp b
          have no : z.1 ∉ Q := fun h => disjoint_left.mp dQv h a
          refine mem_coe.mpr (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
            ⟨insert_subset (mem_union_left _ b) (singleton_subset_iff.mpr (mem_union_right _ a)),
            card_pair fun h => no (h ▸ b)⟩, e⟩, fun m => no ?_⟩)
          exact (mem_powersetCard.mp (mem_filter.mp m).1).1 (by simp)
        · obtain ⟨z1, z2⟩ := z
          obtain ⟨w1, w2⟩ := w
          obtain ⟨a, b⟩ := mem_sigma.mp (mem_coe.mp hz)
          obtain ⟨a', b'⟩ := mem_sigma.mp (mem_coe.mp hw)
          replace b := (mem_filter.mp b).1
          replace b' := (mem_filter.mp b').1
          dsimp only at a b a' b' e
          have e1 : z2 ∈ ({w2, w1} : Finset (Fin 22)) := by rw [← e]; simp
          have e2 : z1 ∈ ({w2, w1} : Finset (Fin 22)) := by rw [← e]; simp
          simp only [mem_insert, mem_singleton] at e1 e2
          have h1 : z2 = w2 := e1.resolve_right fun h => disjoint_left.mp dQv b (h ▸ a')
          have h2 : z1 = w1 := e2.resolve_left fun h => disjoint_left.mp dQv (h ▸ b') a
          rw [h1, h2]
      rw [card_sdiff_of_subset sub] at this
      have := card_le_card sub
      omega
    refine (Nat.add_le_add_right (card_le_card fun e he => ?_) _).trans inner
    obtain ⟨p, q⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(hF e p).1, (hF e p).2.1⟩, q⟩
  have FAB : (F.filter fun e => c e = A).card + (F.filter fun e => c e = B).card = 3 := by
    rw [← F3, ← card_filter_add_card_filter_not (s := F) (fun e => c e = A)]
    congr 2
    exact filter_congr fun e he => ⟨fun e h' => h.AB (h'.symm.trans e), fun n =>
      (z.altR e ((hF e he).1.trans QR) (hF e he).2.1 (hF e he).2.2).resolve_left n⟩
  have cross : ∑ q ∈ v, (Q.filter fun p => c {p, q} = A).card +
      ∑ q ∈ v, (Q.filter fun p => c {p, q} = B).card = 8 := by
    rw [← sum_add_distrib, sum_congr rfl fun q hq => z.summe h.AB QR (vS hq), sum_const, v2, Q4]
    rfl
  have := split A
  have := split B
  omega

theorem Zwei8Teil.drei (z : Zwei8Teil c L A B R S) (h : Zwei8 c P L H A B) {U : Finset (Fin 22)}
    (UR : U ⊆ R) (U3 : U.card = 3) : ∃ u ⊆ U, u.card = 2 ∧ c u ∉ L := by
  by_contra! alt
  have rand (u q : Fin 22) (uU : u ∈ U) (qR : q ∈ R) (qU : q ∉ U) : c {u, q} ∈ L := by
    by_contra n
    refine z.vier h (Q := insert q U) (insert_subset qR UR) (by rw [card_insert_of_notMem qU, U3])
      (u := {u, q}) (insert_subset (mem_insert_of_mem uU) (by simp))
      (card_pair fun e => qU (e ▸ uU)) n (U.powersetCard 2) (by rw [card_powersetCard, U3]; rfl)
      fun e he => ?_
    obtain ⟨a, b⟩ := mem_powersetCard.mp he
    exact ⟨a.trans (subset_insert _ _), b, alt e a b⟩
  obtain ⟨u, uR, u2, cu⟩ := z.neuR
  obtain ⟨p, q, pq, rfl⟩ := card_eq_two.mp u2
  have pR := uR (mem_insert_self p _)
  have qR := uR (mem_insert_of_mem (mem_singleton_self q))
  have pU : p ∉ U := fun m => by
    by_cases qU : q ∈ U
    · exact cu (alt _ (insert_subset m (singleton_subset_iff.mpr qU)) u2)
    · exact cu (rand p q m qR qU)
  have qU : q ∉ U := fun m => cu (by rw [pair_comm]; exact rand q p m pR pU)
  obtain ⟨a, ha, b, hb, ab⟩ := one_lt_card.mp (show 1 < U.card by omega)
  have ap : a ≠ p := fun e => pU (e ▸ ha)
  have aq : a ≠ q := fun e => qU (e ▸ ha)
  have bp : b ≠ p := fun e => pU (e ▸ hb)
  have bq : b ≠ q := fun e => qU (e ▸ hb)
  have inj {x y z : Fin 22} (xy : x ≠ y) (e : ({x, y} : Finset (Fin 22)) = {x, z}) : y = z := by
    have : y ∈ ({x, z} : Finset (Fin 22)) := by rw [← e]; simp
    simpa [xy.symm] using this
  have Q4 : ({a, b, p, q} : Finset (Fin 22)).card = 4 := by
    rw [card_insert_of_notMem (by simp [ab, ap, aq]), card_insert_of_notMem (by simp [bp, bq]),
      card_pair pq]
  have QR : ({a, b, p, q} : Finset (Fin 22)) ⊆ R :=
    insert_subset (UR ha) (insert_subset (UR hb) (insert_subset pR (singleton_subset_iff.mpr qR)))
  have F3 : ({{a, b}, {a, p}, {a, q}} : Finset (Finset (Fin 22))).card = 3 := by
    rw [card_insert_of_notMem, card_pair fun e => pq (inj ap e)]
    intro m
    rcases mem_insert.mp m with e | e
    · exact bp (inj ab e)
    · exact bq (inj ab (mem_singleton.mp e))
  have sub {y z : Fin 22} (hy : y ∈ ({a, b, p, q} : Finset (Fin 22)))
      (hz : z ∈ ({a, b, p, q} : Finset (Fin 22))) :
      ({y, z} : Finset (Fin 22)) ⊆ {a, b, p, q} := insert_subset hy (singleton_subset_iff.mpr hz)
  refine z.vier h QR Q4 (sub (y := p) (z := q) (by simp) (by simp)) u2 cu
    {{a, b}, {a, p}, {a, q}} F3 fun e he => ?_
  rcases mem_insert.mp he with rfl | he
  · exact ⟨sub (by simp) (by simp), card_pair ab,
      alt _ (insert_subset ha (singleton_subset_iff.mpr hb)) (card_pair ab)⟩
  rcases mem_insert.mp he with rfl | he
  · exact ⟨sub (by simp) (by simp), card_pair ap, rand a p ha pR pU⟩
  · rw [mem_singleton.mp he]
    exact ⟨sub (by simp) (by simp), card_pair aq, rand a q ha qR qU⟩

theorem zwei8_zahl5 : ∀ a b c d e : Fin 4,
    ¬ (([a.1, b.1, c.1, d.1, e.1].sublistsLen 3).all fun l => 4 ≤ l.sum ∧ l.sum ≤ 5) = true := by
  decide +kernel

theorem zwei8_zahl7 : ∀ a b c d e f g : Fin 3,
    (([a.1, b.1, c.1, d.1, e.1, f.1, g.1].sublistsLen 4).all fun l => 3 ≤ l.sum ∧ l.sum ≤ 5) = true →
    (([a.1, b.1, c.1, d.1, e.1, f.1, g.1].sublistsLen 6).any fun l => l.sum = 6) = true := by
  decide +kernel

theorem zwei8_teil {F : Finset (Fin 22)} {l : List (Fin 22)} (nd : l.Nodup) (e : l.toFinset = F)
    (α : Fin 22 → ℕ) {n : ℕ} {M : List ℕ} (hM : M ∈ (l.map α).sublistsLen n) :
    ∃ U ⊆ F, U.card = n ∧ M.sum = ∑ q ∈ U, α q := by
  obtain ⟨sub, len⟩ := List.mem_sublistsLen.mp hM
  obtain ⟨l', sub', rfl⟩ := List.sublist_map_iff.mp sub
  have nd' := nd.sublist sub'
  refine ⟨l'.toFinset, fun x hx => e ▸ List.mem_toFinset.mpr
    (sub'.subset (List.mem_toFinset.mp hx)), ?_, (List.sum_toFinset α nd').symm⟩
  rw [List.toFinset_card_of_nodup nd', ← len, List.length_map]

/-- Three against five. -/
theorem Zwei8Teil.dreiFuenf (z : Zwei8Teil c L A B R S) (h : Zwei8 c P L H A B) (R3 : 3 ≤ R.card)
    (S5 : 5 ≤ S.card) : False := by
  obtain ⟨X, XR, X3⟩ := exists_subset_card_eq R3
  obtain ⟨F, FS, F5⟩ := exists_subset_card_eq S5
  let α (q : Fin 22) := (X.filter fun p => c {p, q} = A).card
  have b3 (q) : α q < 4 := by
    change (X.filter fun p => c {p, q} = A).card < 4
    have := card_filter_le X (fun p => c {p, q} = A); omega
  have key (U) (UF : U ⊆ F) (U3 : U.card = 3) : 4 ≤ ∑ q ∈ U, α q ∧ ∑ q ∈ U, α q ≤ 5 := by
    have US := UF.trans FS
    have dis : Disjoint X U := disjoint_of_subset_left XR (disjoint_of_subset_right US z.dis)
    obtain ⟨u, uX, u2, cu⟩ := z.drei h XR X3
    obtain ⟨v, vU, v2, cv⟩ := z.symm.drei h US U3
    have ne := z.versch u (uX.trans XR) v (vU.trans US) u2 v2 cu cv
    have S6 : (X ∪ U).card = 6 := by rw [card_union_of_disjoint dis, X3, U3]
    have a := h.sechs S6 (uX.trans subset_union_left) (vU.trans subset_union_right) u2 v2 cu cv ne
    have b := h.tausch.sechs S6 (uX.trans subset_union_left) (vU.trans subset_union_right) u2 v2
      cu cv ne
    have a' := (zwei8_kreuz (c := c) dis A).trans a
    have b' := (zwei8_kreuz (c := c) dis B).trans b
    have : ∑ q ∈ U, α q + ∑ q ∈ U, (X.filter fun p => c {p, q} = B).card = 9 := by
      rw [← sum_add_distrib, sum_congr rfl fun q hq => z.summe h.AB XR (US hq), sum_const, U3, X3]
      rfl
    exact ⟨by omega, a'⟩
  obtain ⟨l, ll, nl, el⟩ := als_liste F5
  match l, ll with
  | [a, b, d, e, g], _ =>
    refine zwei8_zahl5 ⟨α a, b3 a⟩ ⟨α b, b3 b⟩ ⟨α d, b3 d⟩ ⟨α e, b3 e⟩ ⟨α g, b3 g⟩
      (List.all_eq_true.mpr fun M hM => ?_)
    obtain ⟨U, UF, U3, s⟩ := zwei8_teil nl el α hM
    rw [s]
    exact decide_eq_true (key U UF U3)

/-- Two against seven. -/
theorem Zwei8Teil.zweiSieben (z : Zwei8Teil c L A B R S) (h : Zwei8 c P L H A B)
    (S7 : 7 ≤ S.card) : False := by
  obtain ⟨X, XR, X2, cX⟩ := z.neuR
  obtain ⟨F, FS, F7⟩ := exists_subset_card_eq S7
  let α (q : Fin 22) := (X.filter fun p => c {p, q} = A).card
  have b3 (q) : α q < 3 := by
    change (X.filter fun p => c {p, q} = A).card < 3
    have := card_filter_le X (fun p => c {p, q} = A); omega
  have neu (U) (US : U ⊆ S) (U3 : 3 ≤ U.card) : ∃ v ⊆ U, v.card = 2 ∧ c v ∉ L ∧ c X ≠ c v := by
    obtain ⟨V, VU, V3⟩ := exists_subset_card_eq U3
    obtain ⟨v, vV, v2, cv⟩ := z.symm.drei h (VU.trans US) V3
    exact ⟨v, vV.trans VU, v2, cv, z.versch X XR v (vV.trans (VU.trans US)) X2 v2 cX cv⟩
  have dis (U) (US : U ⊆ S) : Disjoint X U :=
    disjoint_of_subset_left XR (disjoint_of_subset_right US z.dis)
  have sum (U) (US : U ⊆ S) :
      ∑ q ∈ U, α q + ∑ q ∈ U, (X.filter fun p => c {p, q} = B).card = 2 * U.card := by
    rw [← sum_add_distrib, sum_congr rfl fun q hq => z.summe h.AB XR (US hq), sum_const, X2,
      nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]
  have key (U) (UF : U ⊆ F) (U4 : U.card = 4) : 3 ≤ ∑ q ∈ U, α q ∧ ∑ q ∈ U, α q ≤ 5 := by
    have US := UF.trans FS
    obtain ⟨v, vU, v2, cv, ne⟩ := neu U US (by omega)
    have S6 : (X ∪ U).card = 6 := by rw [card_union_of_disjoint (dis U US), X2, U4]
    have a := h.sechs S6 subset_union_left (vU.trans subset_union_right) X2 v2 cX cv ne
    have b := h.tausch.sechs S6 subset_union_left (vU.trans subset_union_right) X2 v2 cX cv ne
    have a' := (zwei8_kreuz (c := c) (dis U US) A).trans a
    have b' := (zwei8_kreuz (c := c) (dis U US) B).trans b
    have := sum U US
    exact ⟨by omega, a'⟩
  have : ∃ W ⊆ F, W.card = 6 ∧ ∑ q ∈ W, α q = 6 := by
    obtain ⟨l, ll, nl, el⟩ := als_liste F7
    match l, ll with
    | [a, b, d, e, g, i, j], _ =>
      have := zwei8_zahl7 ⟨α a, b3 a⟩ ⟨α b, b3 b⟩ ⟨α d, b3 d⟩ ⟨α e, b3 e⟩ ⟨α g, b3 g⟩ ⟨α i, b3 i⟩
        ⟨α j, b3 j⟩ (List.all_eq_true.mpr fun M hM => by
          obtain ⟨U, UF, U4, s⟩ := zwei8_teil nl el α hM
          rw [s]
          exact decide_eq_true (key U UF U4))
      obtain ⟨M, hM, s⟩ := List.any_eq_true.mp this
      obtain ⟨W, WF, W6, s'⟩ := zwei8_teil nl el α hM
      exact ⟨W, WF, W6, s'.symm.trans (of_decide_eq_true s)⟩
  obtain ⟨W, WF, W6, s⟩ := this
  have WS := WF.trans FS
  obtain ⟨v, vW, v2, cv, ne⟩ := neu W WS (by omega)
  have := sum W WS
  refine h.acht (S := X ∪ W) (by rw [card_union_of_disjoint (dis W WS), X2, W6]) subset_union_left
    (vW.trans subset_union_right) X2 v2 cX cv ne ⟨?_, ?_⟩
  · exact s.symm.le.trans (zwei8_kreuz (c := c) (dis W WS) A)
  · exact (show 6 ≤ _ by omega : 6 ≤ ∑ q ∈ W, (X.filter fun p => c {p, q} = B).card).trans
      (zwei8_kreuz (c := c) (dis W WS) B)

theorem Zwei8.zwoelf (h : Zwei8 c P L H A B) {Y : Finset (Fin 22)} (Y12 : 12 ≤ Y.card)
    (alt : ∀ u ⊆ Y, u.card = 2 → c u ∈ L → c u = A ∨ c u = B) {u v : Finset (Fin 22)} (uY : u ⊆ Y)
    (vY : v ⊆ Y) (u2 : u.card = 2) (v2 : v.card = 2) (cu : c u ∉ L) (cv : c v ∉ L) : c u = c v := by
  by_contra ne
  let R := Y.filter fun p => ∃ q ∈ Y, q ≠ p ∧ c {p, q} = c u
  have inR {w : Finset (Fin 22)} (wY : w ⊆ Y) (w2 : w.card = 2) (cw : c w = c u) : w ⊆ R := by
    obtain ⟨p, q, pq, rfl⟩ := card_eq_two.mp w2
    have pY := wY (mem_insert_self p _)
    have qY := wY (mem_insert_of_mem (mem_singleton_self q))
    refine insert_subset (mem_filter.mpr ⟨pY, q, qY, pq.symm, cw⟩) (singleton_subset_iff.mpr
      (mem_filter.mpr ⟨qY, p, pY, pq, by rwa [pair_comm]⟩))
  have farbe {w : Finset (Fin 22)} (w2 : w.card = 2) (cw : c w ∉ L) {p : Fin 22} (pw : p ∈ w)
      (pR : p ∈ R) : c w = c u := by
    obtain ⟨_, q, _, qp, e⟩ := mem_filter.mp pR
    rw [← e]
    exact h.stoss w2 (card_pair qp.symm) pw (mem_insert_self p _) cw (e ▸ cu)
  have RY : R ⊆ Y := filter_subset _ _
  have ex {w : Finset (Fin 22)} (w2 : w.card = 2) : ∃ p, p ∈ w :=
    (card_pos.mp (show 0 < w.card by omega))
  have z : Zwei8Teil c L A B R (Y \ R) := {
    dis := disjoint_sdiff
    kreuz := fun p hp q hq => by
      obtain ⟨qY, qR⟩ := mem_sdiff.mp hq
      have pq : p ≠ q := fun e => qR (e ▸ hp)
      have sub : ({p, q} : Finset (Fin 22)) ⊆ Y :=
        insert_subset (RY hp) (singleton_subset_iff.mpr qY)
      refine alt _ sub (card_pair pq) ?_
      by_contra n
      exact qR (inR sub (card_pair pq) (farbe (card_pair pq) n (mem_insert_self _ _) hp) (by simp))
    altR := fun w wR => alt w (wR.trans RY)
    altS := fun w wR => alt w (wR.trans sdiff_subset)
    neuR := ⟨u, inR uY u2 rfl, u2, cu⟩
    neuS := ⟨v, fun p pv => mem_sdiff.mpr ⟨vY pv, fun pR => ne (farbe v2 cv pv pR).symm⟩, v2, cv⟩
    versch := fun a aR b bS a2 b2 ca cb e => by
      obtain ⟨p, pa⟩ := ex a2
      obtain ⟨q, qb⟩ := ex b2
      have := inR (bS.trans sdiff_subset) b2 (e.symm.trans (farbe a2 ca pa (aR pa)))
      exact (mem_sdiff.mp (bS qb)).2 (this qb) }
  have : R.card + (Y \ R).card = Y.card := by
    have := card_le_card RY
    rw [card_sdiff_of_subset RY]; omega
  by_cases a : 7 ≤ (Y \ R).card
  · exact z.zweiSieben h a
  by_cases b : 7 ≤ R.card
  · exact z.symm.zweiSieben h b
  exact z.dreiFuenf h (by omega) (by omega)

theorem Zwei8.eine (h : Zwei8 c P L H A B) {u v : Finset (Fin 22)} (u2 : u.card = 2)
    (v2 : v.card = 2) (cu : c u ∉ L) (cv : c v ∉ L) : c u = c v := by
  obtain ⟨K, KD, K10, _, unter⟩ := zwei8_minimal (c := c)
    ((univ : Finset (Finset (Fin 22))).filter fun x => Offen x ∧ 2 ≤ x.card ∧ c x ∈ L ∩ H) (L ∩ H)
    (fun x hx => (mem_filter.mp hx).2.2.2) fun t ht s =>
      h.st.beide t (mem_inter.mp ht).1 (mem_inter.mp ht).2 (s.mono fun x hx =>
        (mem_filter.mp hx).2.1)
  rw [h.s2] at K10
  have kD (x) (hx : x ∈ K) := (mem_filter.mp (KD hx)).2

  let V (g : Finset (Fin 22) → Fin 22) := (univ : Finset (Fin 22)) \ K.image g
  have sauber (g) (hg : ∀ x ∈ K, g x ∈ x) (T) (TV : T ⊆ V g) (oT : Offen T) (T2 : 2 ≤ T.card) :
      c T ∉ L ∩ H := by
    intro m
    obtain ⟨x, xK, xT⟩ := unter T (mem_filter.mpr ⟨mem_univ _, oT, T2, m⟩)
    exact (mem_sdiff.mp (TV (xT (hg x xK)))).2 (mem_image_of_mem g xK)
  have gross (g) : 12 ≤ (V g).card := by
    change 12 ≤ (univ \ K.image g).card
    have := le_card_sdiff (K.image g) univ
    have : (K.image g).card ≤ K.card := card_image_le
    rw [card_univ, Fintype.card_fin] at *
    omega
  have alt (g) (hg : ∀ x ∈ K, g x ∈ x) (w) (wV : w ⊆ V g) (w2 : w.card = 2) (cw : c w ∈ L) :
      c w = A ∨ c w = B :=
    (h.rest _ cw).resolve_left (sauber g hg w wV (offen_iff.mpr (by omega)) w2.ge)
  have wahl : ∀ w : Finset (Fin 22), w.card = 2 → c w ∉ L →
      ∃ g : Finset (Fin 22) → Fin 22, (∀ x ∈ K, g x ∈ x) ∧ w ⊆ V g := by
    intro w w2 cw
    have : ∀ x, ∃ p, x ∈ K → p ∈ x ∧ p ∉ w := by
      intro x
      by_cases xK : x ∈ K
      · by_contra! no
        have sub : x ⊆ w := fun p hp => (no p).2 hp
        have := eq_of_subset_of_card_le sub (by rw [w2]; exact (kD x xK).2.1)
        exact cw (this ▸ (mem_inter.mp (kD x xK).2.2).1)
      · exact ⟨0, fun a => (xK a).elim⟩
    choose g hg using this
    refine ⟨g, fun x hx => (hg x hx).1, fun p pw => mem_sdiff.mpr ⟨mem_univ _, fun m => ?_⟩⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.mp m
    exact (hg x hx).2 pw
  obtain ⟨g, hg, ug⟩ := wahl u u2 cu
  obtain ⟨g', hg', vg⟩ := wahl v v2 cv
  let m (D : Finset (Finset (Fin 22))) (x : Finset (Fin 22)) := if x ∈ D then g' x else g x
  have hm (D) : ∀ x ∈ K, m D x ∈ x := fun x hx => by
    dsimp only [m]; split
    · exact hg' x hx
    · exact hg x hx
  have key : ∀ D : Finset (Finset (Fin 22)), ∀ w ⊆ V (m D), w.card = 2 → c w ∉ L → c u = c w := by
    intro D
    induction D using Finset.induction_on with
    | empty =>
      intro w wV w2 cw
      have e : m ∅ = g := by funext x; simp [m]
      rw [e] at wV
      exact h.zwoelf (gross g) (alt g hg) ug wV u2 w2 cu cw
    | insert y D _ ih =>
      intro w wV w2 cw
      have big : 9 ≤ (univ \ insert (g' y) (K.image (m D))).card := by
        have := le_card_sdiff (insert (g' y) (K.image (m D))) univ
        have := card_insert_le (g' y) (K.image (m D))
        have : (K.image (m D)).card ≤ K.card := card_image_le
        rw [card_univ, Fintype.card_fin] at *
        omega
      obtain ⟨Y, Ysub, Y9⟩ := exists_subset_card_eq big
      have Y1 : Y ⊆ V (m D) := fun p hp => mem_sdiff.mpr ⟨mem_univ _, fun h =>
        (mem_sdiff.mp (Ysub hp)).2 (mem_insert_of_mem h)⟩
      have Y2 : Y ⊆ V (m (insert y D)) := fun p hp => mem_sdiff.mpr ⟨mem_univ _, fun h => by
        refine (mem_sdiff.mp (Ysub hp)).2 ?_
        obtain ⟨x, hx, rfl⟩ := mem_image.mp h
        by_cases xy : x = y
        · subst xy
          simp [m]
        · refine mem_insert_of_mem (mem_image.mpr ⟨x, hx, ?_⟩)
          simp [m, xy]⟩
      obtain ⟨e, eY, e2, ce⟩ := h.neuner Y9 fun T TY => sauber _ (hm D) T (TY.trans Y1)
      exact (ih e (eY.trans Y1) e2 ce).trans (h.zwoelf (gross _) (alt _ (hm _)) (eY.trans Y2) wV
        e2 w2 ce cw)
  refine key K v (fun p hp => mem_sdiff.mpr ⟨mem_univ _, fun h => ?_⟩) v2 cv
  obtain ⟨x, hx, e⟩ := mem_image.mp h
  refine (mem_sdiff.mp (vg hp)).2 (mem_image.mpr ⟨x, hx, ?_⟩)
  simpa [m, hx] using e

end
end Kern
