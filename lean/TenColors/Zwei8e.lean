/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.Zwei8d

open Finset
namespace Kern

/-- Double counting. -/
theorem zwei8_doppelt {α β : Type*} (X : Finset α) (Y : Finset β) (r : α → β → Prop)
    [∀ x y, Decidable (r x y)] :
    ∑ x ∈ X, (Y.filter fun y => r x y).card = ∑ y ∈ Y, (X.filter fun x => r x y).card := by
  simp only [card_filter]; exact sum_comm

section
variable {d : ℕ}

/-- `j`-sets between `p` and `S`. -/
theorem zwei8_dazwischen {p S : Finset (Fin d)} (pS : p ⊆ S) {j : ℕ} (pj : p.card ≤ j) :
    ((S.powersetCard j).filter fun T => p ⊆ T).card = (S.card - p.card).choose (j - p.card) := by
  rw [← card_band pS pj]
  refine congrArg card ?_
  ext T
  simp only [mem_filter, mem_powersetCard, mem_band]
  tauto

end

section
variable {k : ℕ} {c : Finset (Fin 22) → Fin k} {P L H : Finset (Fin k)} {A B : Fin k}

/-- Between `p` and `y`, or above an upper anchor `p`, at most five sets of one rank. -/
theorem zwei8_ueber (st : System c P L H) {W : Fin k} {p S : Finset (Fin 22)} (op : Offen p)
    (cp : c p = W) (da : W ∈ H ∨ ∃ y, S ⊆ y ∧ Offen y ∧ c y = W) {j : ℕ} (pj : p.card < j)
    (jS : j < S.card) (F : Finset (Finset (Fin 22)))
    (hF : ∀ T ∈ F, T ⊆ S ∧ T.card = j ∧ c T = W ∧ p ⊆ T) : F.card ≤ 5 := by
  by_contra! big
  have S22 : S.card ≤ 22 := by simpa using card_le_univ S
  have inf (T) (hT : T ∈ F) : c T = c p ∧ Offen T ∧ p ⊂ T ∧ T ⊂ S := by
    obtain ⟨a, b, e, r⟩ := hF T hT
    exact ⟨e.trans cp.symm, offen_iff.mpr (by omega), Finset.ssubset_iff_subset_ne.mpr
      ⟨r, fun e => by rw [e] at pj; omega⟩, Finset.ssubset_iff_subset_ne.mpr
      ⟨a, fun e => by rw [e] at b; omega⟩⟩
  rcases da with m | ⟨y, Sy, oy, cy⟩
  · exact st.oben p op (by rwa [cp]) (sechs_ebene big (fun T hT =>
      ⟨(inf T hT).1, (inf T hT).2.1, (inf T hT).2.2.1⟩) fun T hT => (hF T hT).2.1)
  · exact st.frei p y op oy (cp.trans cy.symm) (sechs_ebene big (fun T hT =>
      ⟨(inf T hT).1, (inf T hT).2.1, (inf T hT).2.2.1, (inf T hT).2.2.2.trans_subset Sy⟩)
        fun T hT => (hF T hT).2.1)

theorem Zwei8.achter (h : Zwei8 c P L H A B) {W : Fin k} (WL : W ∉ L) {S : Finset (Fin 22)}
    (S8 : S.card = 8)
    (paare : ∀ u ⊆ S, u.card = 2 → c u ∉ L → c u = W)
    (vr : ∀ Q ⊆ S, Q.card = 4 → ∀ u ⊆ Q, u.card = 2 → c u = W → c Q ∉ L → c Q = W)
    (nurB : ∀ T ⊆ S, 2 ≤ T.card → c T ∈ L → c T = B) : False := by
  have o (T : Finset (Fin 22)) (TS : T ⊆ S) (T2 : 2 ≤ T.card) : Offen T :=
    offen_iff.mpr (by have := card_le_card TS; omega)
  have BW : B ≠ W := fun e => WL (e ▸ h.BL)
  have p2 (u) (uS : u ⊆ S) (u2 : u.card = 2) : c u = B ∨ c u = W := by
    by_cases m : c u ∈ L
    · exact .inl (nurB u uS u2.ge m)
    · exact .inr (paare u uS u2 m)

  have hatW (Q) (QS : Q ⊆ S) (Q4 : Q.card = 4) : ∃ u ⊆ Q, u.card = 2 ∧ c u = W := by
    by_contra! no
    obtain ⟨a, b⟩ := h.tausch.vierer Q4 fun U UQ U2 =>
      (p2 U (UQ.trans QS) U2).resolve_right (no U UQ U2)
    exact b (nurB Q QS (by omega) a)
  have p4 (Q) (QS : Q ⊆ S) (Q4 : Q.card = 4) : c Q = B ∨ c Q = W := by
    by_cases m : c Q ∈ L
    · exact .inl (nurB Q QS (by omega) m)
    · obtain ⟨u, uQ, u2, cu⟩ := hatW Q QS Q4
      exact .inr (vr Q QS Q4 u uQ u2 cu m)
  let W2 := (S.powersetCard 2).filter fun u => c u = W
  let W4 := (S.powersetCard 4).filter fun u => c u = W
  let B4 := (S.powersetCard 4).filter fun u => c u = B
  have m2 {u} (hu : u ∈ W2) : u ⊆ S ∧ u.card = 2 ∧ c u = W :=
    ⟨(mem_powersetCard.mp (mem_filter.mp hu).1).1, (mem_powersetCard.mp (mem_filter.mp hu).1).2,
      (mem_filter.mp hu).2⟩
  have m4 {u} (hu : u ∈ W4) : u ⊆ S ∧ u.card = 4 ∧ c u = W :=
    ⟨(mem_powersetCard.mp (mem_filter.mp hu).1).1, (mem_powersetCard.mp (mem_filter.mp hu).1).2,
      (mem_filter.mp hu).2⟩
  have b4 {u} (hu : u ∈ B4) : u ⊆ S ∧ u.card = 4 ∧ c u = B :=
    ⟨(mem_powersetCard.mp (mem_filter.mp hu).1).1, (mem_powersetCard.mp (mem_filter.mp hu).1).2,
      (mem_filter.mp hu).2⟩
  have m0 : 0 < W2.card := by
    obtain ⟨Q, QS, Q4⟩ := exists_subset_card_eq (show 4 ≤ S.card by omega)
    obtain ⟨u, uQ, u2, cu⟩ := hatW Q QS Q4
    exact card_pos.mpr ⟨u, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨uQ.trans QS, u2⟩, cu⟩⟩
  have hat6 (E) (ES : E ⊆ S) (E6 : E.card = 6) : ∃ u ⊆ E, u.card = 2 ∧ c u = W := by
    obtain ⟨Q, QE, Q4⟩ := exists_subset_card_eq (show 4 ≤ E.card by omega)
    obtain ⟨u, uQ, r⟩ := hatW Q (QE.trans ES) Q4
    exact ⟨u, uQ.trans QE, r⟩

  have sechser (T) (TS : T ⊆ S) (T4 : T.card = 4) (N : Finset (Finset (Fin 22)))
      (NS : N ⊆ S.powersetCard 6) : (N.filter fun E => T ⊆ E).card ≤ 6 := by
    refine (card_le_card (filter_subset_filter _ NS)).trans ?_
    rw [zwei8_dazwischen TS (by omega), S8, T4]; decide

  have ohneW : ¬ (W ∈ H ∨ ∃ y, S ⊆ y ∧ Offen y ∧ c y = W) := by
    intro da
    let N := (S.powersetCard 6).filter fun E => c E ≠ W
    let ch (E : Finset (Fin 22)) := ∑ T ∈ W4.filter (fun T => T ⊆ E), (W2.filter fun u => u ⊆ T).card
    let a (E : Finset (Fin 22)) := (W2.filter fun u => u ⊆ E).card
    have unten (E) (hE : E ∈ N) : 10 ≤ a E ∧ 5 * a E ≤ ch E + 15 := by
      obtain ⟨hE, nW⟩ := mem_filter.mp hE
      obtain ⟨ES, E6⟩ := mem_powersetCard.mp hE
      have oE := o E ES (by omega)
      have schmal : ¬ Sechs c B fun x => Offen x ∧ x ⊂ E := by
        intro six
        by_cases m : c E ∈ L
        · have e := nurB E ES (by omega) m
          exact h.st.unten E oE m (e ▸ six)
        · obtain ⟨u, uE, u2, cu⟩ := hat6 E ES E6
          refine h.tausch.sperrA (X := E) (n := 16) (by omega) six {W, c E} (fun t ht => ?_)
            (by rw [card_pair (Ne.symm nW)]) sieben16
          rcases mem_insert.mp ht with rfl | ht
          · exact ⟨WL, u, o u (uE.trans ES) (by omega), cu, uE⟩
          · rw [mem_singleton.mp ht]; exact ⟨m, E, oE, rfl, Subset.refl _⟩

      let h2 := (E.powersetCard 2).filter fun u => c u = B
      let h4 := (E.powersetCard 4).filter fun T => c T = B
      let h0 := h4.filter fun T => ∀ u ⊆ T, u.card = 2 → c u ≠ B
      have k2 {u} (hu : u ∈ h2) : u ⊆ E ∧ u.card = 2 ∧ c u = B :=
        ⟨(mem_powersetCard.mp (mem_filter.mp hu).1).1, (mem_powersetCard.mp (mem_filter.mp hu).1).2,
          (mem_filter.mp hu).2⟩
      have k4 {u} (hu : u ∈ h4) : u ⊆ E ∧ u.card = 4 ∧ c u = B :=
        ⟨(mem_powersetCard.mp (mem_filter.mp hu).1).1, (mem_powersetCard.mp (mem_filter.mp hu).1).2,
          (mem_filter.mp hu).2⟩
      have f4 : h4.card ≤ 5 := by
        by_contra! big
        exact schmal (zwei8_unter (r := 4) (by omega) (by omega) big fun x hx =>
          ⟨(k4 hx).2.2, (k4 hx).1, (k4 hx).2.1⟩)
      have f20 : h2.card + h0.card ≤ 5 := by
        rw [← card_union_of_disjoint (disjoint_left.mpr fun u hu hu' => by
          have := (k2 hu).2.1; have := (k4 (mem_filter.mp hu').1).2.1; omega)]
        by_contra! big
        obtain ⟨F, sub, F6⟩ := exists_subset_card_eq (show 6 ≤ _ from big)
        have inf (x) (hx : x ∈ F) : x ⊆ E ∧ c x = B ∧ (x.card = 2 ∨ x.card = 4) := by
          rcases mem_union.mp (sub hx) with m | m
          · exact ⟨(k2 m).1, (k2 m).2.2, .inl (k2 m).2.1⟩
          · have m := k4 (mem_filter.mp m).1
            exact ⟨m.1, m.2.2, .inr m.2.1⟩
        refine schmal ⟨F, F6, fun x hx => ?_, fun x hx y hy ne s => ?_⟩
        · obtain ⟨xE, cx, r⟩ := inf x hx
          exact ⟨cx, o x (xE.trans ES) (by omega), Finset.ssubset_iff_subset_ne.mpr
            ⟨xE, fun e => by rw [e] at r; omega⟩⟩
        · have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨s, ne⟩)
          have rx := (inf x hx).2.2
          have ry := (inf y hy).2.2
          rcases mem_union.mp (sub hy) with m | m
          · have := (k2 m).2.1; omega
          · exact (mem_filter.mp m).2 x s (by omega) (inf x hx).2.1
      have a15 : a E + h2.card = 15 := by
        have : (E.powersetCard 2).card = 15 := by rw [card_powersetCard, E6]; rfl
        rw [← this, ← card_filter_add_card_filter_not (s := E.powersetCard 2) (fun u => c u = W)]
        refine congrArg₂ (· + ·) (congrArg card ?_) (congrArg card ?_)
        · ext u
          simp only [W2, mem_filter, mem_powersetCard]
          exact ⟨fun h => ⟨⟨h.2, h.1.1.2⟩, h.1.2⟩, fun h => ⟨⟨⟨h.1.1.trans ES, h.1.2⟩, h.2⟩, h.1.1⟩⟩
        · refine filter_congr fun u hu => ?_
          obtain ⟨x, y⟩ := mem_powersetCard.mp hu
          exact ⟨fun e e' => BW (e.symm.trans e'), fun n => (p2 u (x.trans ES) y).resolve_right n⟩
      have total : ∑ T ∈ E.powersetCard 4, (W2.filter fun u => u ⊆ T).card = 6 * a E := by
        have e : ∑ T ∈ E.powersetCard 4, (W2.filter fun u => u ⊆ T).card =
            ∑ T ∈ E.powersetCard 4, ((W2.filter fun u => u ⊆ E).filter fun u => u ⊆ T).card :=
          sum_congr rfl fun T hT => by
            congr 1
            ext u
            have := (mem_powersetCard.mp hT).1
            simp only [mem_filter]
            exact ⟨fun h => ⟨⟨h.1, h.2.trans this⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
        rw [e, zwei8_doppelt (E.powersetCard 4) (W2.filter fun u => u ⊆ E) (fun T u => u ⊆ T),
          sum_congr rfl (fun u hu => by
            obtain ⟨x, y⟩ := mem_filter.mp hu
            rw [zwei8_dazwischen y (by rw [(m2 x).2.1]; omega), E6, (m2 x).2.1]),
          sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]
        rfl
      have split : ∑ T ∈ E.powersetCard 4, (W2.filter fun u => u ⊆ T).card =
          ∑ T ∈ h4, (W2.filter fun u => u ⊆ T).card + ch E := by
        rw [← sum_filter_add_sum_filter_not (E.powersetCard 4) (fun T => c T = B)]
        congr 1
        refine sum_congr ?_ fun _ _ => rfl
        ext T
        simp only [W4, mem_filter, mem_powersetCard]
        exact ⟨fun h => ⟨⟨⟨h.1.1.trans ES, h.1.2⟩, (p4 T (h.1.1.trans ES) h.1.2).resolve_left h.2⟩,
          h.1.1⟩, fun h => ⟨⟨h.2, h.1.1.2⟩, fun e => BW (e.symm.trans h.1.2)⟩⟩
      have teuer : ∑ T ∈ h4, (W2.filter fun u => u ⊆ T).card ≤ 5 * h4.card + h0.card := by
        have e : 5 * h4.card + h0.card =
            ∑ T ∈ h4, (5 + if ∀ u ⊆ T, u.card = 2 → c u ≠ B then 1 else 0) := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm, ← card_filter]
        rw [e]
        refine sum_le_sum fun T hT => ?_
        obtain ⟨TE, T4, _⟩ := k4 hT
        have six : (T.powersetCard 2).card = 6 := by rw [card_powersetCard, T4]; rfl
        have sub : (W2.filter fun u => u ⊆ T) ⊆ T.powersetCard 2 := fun u hu =>
          mem_powersetCard.mpr ⟨(mem_filter.mp hu).2, (m2 (mem_filter.mp hu).1).2.1⟩
        by_cases all : ∀ u ⊆ T, u.card = 2 → c u ≠ B
        · rw [ite_eq_left all]
          have := card_le_card sub
          omega
        · rw [ite_eq_right all]
          push Not at all
          obtain ⟨u, uT, u2, cu⟩ := all
          have : (W2.filter fun u => u ⊆ T) ⊆ (T.powersetCard 2).erase u := fun x hx =>
            mem_erase.mpr ⟨fun e => BW (cu.symm.trans (e ▸ (m2 (mem_filter.mp hx).1).2.2)), sub hx⟩
          have := card_le_card this
          rw [card_erase_of_mem (mem_powersetCard.mpr ⟨uT, u2⟩), six] at this
          omega
      omega

    have oben : ∑ E ∈ N, ch E ≤ 30 * W2.card := by
      have e : ∑ E ∈ N, ch E =
          ∑ T ∈ W4, (N.filter fun E => T ⊆ E).card * (W2.filter fun u => u ⊆ T).card := by
        simp only [ch, sum_filter]
        rw [sum_comm]
        refine sum_congr rfl fun T _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id]
      rw [e]
      refine (sum_le_sum fun T hT => Nat.mul_le_mul_right _
        (sechser T (m4 hT).1 (m4 hT).2.1 N (filter_subset _ _))).trans ?_
      rw [← mul_sum, zwei8_doppelt W4 W2 (fun T u => u ⊆ T)]
      have := sum_le_card_nsmul W2 (fun u => (W4.filter fun T => u ⊆ T).card) 5 fun u hu =>
        zwei8_ueber h.st (o u (m2 hu).1 (m2 hu).2.1.ge) (m2 hu).2.2 da (j := 4)
          (by rw [(m2 hu).2.1]; omega) (by omega) _ fun T hT => by
            obtain ⟨x, y⟩ := mem_filter.mp hT
            exact ⟨(m4 x).1, (m4 x).2.1, (m4 x).2.2, y⟩
      rw [nsmul_eq_mul, Nat.cast_id] at this
      omega
    have viele : 10 * W2.card ≤ ∑ E ∈ N, a E := by
      change _ ≤ ∑ E ∈ N, (W2.filter fun u => u ⊆ E).card
      rw [zwei8_doppelt N W2 (fun E u => u ⊆ E), Nat.mul_comm]
      refine le_trans (le_of_eq (by rw [nsmul_eq_mul, Nat.cast_id])) (card_nsmul_le_sum W2 _ 10 ?_)
      intro u hu
      have all := zwei8_dazwischen (m2 hu).1 (j := 6) (by rw [(m2 hu).2.1]; omega)
      rw [S8, (m2 hu).2.1, show Nat.choose (8-2) (6-2) = 15 from rfl] at all
      have five := zwei8_ueber h.st (o u (m2 hu).1 (m2 hu).2.1.ge) (m2 hu).2.2 da (j := 6)
        (by rw [(m2 hu).2.1]; omega) (by omega)
        (((S.powersetCard 6).filter fun T => u ⊆ T).filter fun T => c T = W) fun T hT => by
          obtain ⟨x, y⟩ := mem_filter.mp hT
          obtain ⟨x, z⟩ := mem_filter.mp x
          obtain ⟨x, r⟩ := mem_powersetCard.mp x
          exact ⟨x, r, y, z⟩
      have split := card_filter_add_card_filter_not
        (s := (S.powersetCard 6).filter fun T => u ⊆ T) (fun T => c T = W)
      have e : ((S.powersetCard 6).filter fun T => u ⊆ T).filter (fun T => ¬ c T = W) =
          N.filter fun E => u ⊆ E := by
        ext T; simp only [N, mem_filter]; tauto
      rw [e] at split
      omega
    have sum1 : ∑ E ∈ N, 7 * a E ≤ ∑ E ∈ N, 2 * ch E := sum_le_sum fun E hE => by
      have := unten E hE; omega
    rw [← mul_sum, ← mul_sum] at sum1
    omega
  push Not at ohneW
  obtain ⟨WH, wegW⟩ := ohneW

  have wegB (y) (Sy : S ⊆ y) (oy : Offen y) : c y ≠ B := by
    intro cy
    have five {j : ℕ} (j0 : 0 < j) (j8 : j < 8) :
        ((S.powersetCard j).filter fun T => c T = B).card ≤ 5 := by
      by_contra! big
      refine h.st.unten y oy (cy ▸ h.BL) (cy.symm ▸ zwei8_unter j0
        (by have := card_le_card Sy; omega) big fun x hx => ?_)
      obtain ⟨a, b⟩ := mem_filter.mp hx
      obtain ⟨a, r⟩ := mem_powersetCard.mp a
      exact ⟨b, a.trans Sy, r⟩
    let N := (S.powersetCard 6).filter fun E => ¬ c E = B
    have N23 : 23 ≤ N.card := by
      have := card_filter_add_card_filter_not (s := S.powersetCard 6) (fun T => c T = B)
      rw [card_powersetCard, S8, show Nat.choose 8 6 = 28 from rfl] at this
      have := five (j := 6) (by omega) (by omega)
      change 23 ≤ ((S.powersetCard 6).filter fun E => ¬ c E = B).card
      omega
    have zwei : ∀ E ∈ N, 2 ≤ (B4.filter fun T => T ⊆ E).card := by
      intro E hE
      obtain ⟨hE, nB⟩ := mem_filter.mp hE
      obtain ⟨ES, E6⟩ := mem_powersetCard.mp hE
      have oE := o E ES (by omega)
      have EL : c E ∉ L := fun m => nB (nurB E ES (by omega) m)
      have deckt : ∀ u ⊆ E, u.card = 2 → c u = W → ∃ T ∈ B4.filter (fun T => T ⊆ E), u ⊆ T := by
        intro u uE u2 cu
        by_contra! no
        have ou := o u (uE.trans ES) u2.ge
        have F6 : ((E.powersetCard 4).filter fun T => u ⊆ T).card = 6 := by
          rw [zwei8_dazwischen uE (by omega), E6, u2]; rfl
        have six (Q : Finset (Fin 22) → Prop) (q : ∀ T, Offen T → u ⊂ T → T ⊂ E → Q T) :
            Sechs c W Q := sechs_ebene (r := 4) F6.ge (fun T hT => by
          obtain ⟨a, b⟩ := mem_filter.mp hT
          obtain ⟨a, r⟩ := mem_powersetCard.mp a
          refine ⟨(p4 T (a.trans ES) r).resolve_left fun e => no T (mem_filter.mpr ⟨mem_filter.mpr
              ⟨mem_powersetCard.mpr ⟨a.trans ES, r⟩, e⟩, a⟩) b,
            q T (o T (a.trans ES) (by omega)) (Finset.ssubset_iff_subset_ne.mpr
              ⟨b, fun e => by rw [e] at u2; omega⟩) (Finset.ssubset_iff_subset_ne.mpr
              ⟨a, fun e => by rw [e] at r; omega⟩)⟩)
            fun T hT => (mem_powersetCard.mp (mem_filter.mp hT).1).2
        have weg (x) (ox : Offen x) (Ex : E ⊆ x) : c x ≠ W := fun cx =>
          h.st.frei u x ou ox (cu.trans cx.symm) (cu.symm ▸ six _ fun T a b r =>
            ⟨a, b, r.trans_subset Ex⟩)
        have nW := weg E oE (Subset.refl _)
        refine h.ab (X := E) (n := 16) (by omega) {W} {c E} (singleton_subset_iff.mpr
          (cu ▸ h.st.farben u ou)) (fun t ht => mem_singleton.mp ht ▸ WH)
          (fun t ht x ox Ex => mem_singleton.mp ht ▸ weg x ox Ex) (fun t ht => ?_)
          (by rw [card_singleton]) (by rw [sdiff_singleton_eq_erase, erase_eq_of_notMem WL, h.l4,
            card_singleton]) sieben16
        rw [mem_singleton.mp ht]
        exact ⟨EL, fun m => nW (mem_singleton.mp m), E, oE, rfl, Subset.refl _⟩
      have ten : 10 ≤ ((E.powersetCard 2).filter fun u => ¬ c u = B).card := by
        have := card_filter_add_card_filter_not (s := E.powersetCard 2) (fun T => c T = B)
        rw [card_powersetCard, E6, show Nat.choose 6 2 = 15 from rfl] at this
        have := five (j := 2) (by omega) (by omega)
        have := card_le_card (filter_subset_filter (fun T => c T = B)
          (powersetCard_mono (n := 2) ES))
        omega
      have sub : ((E.powersetCard 2).filter fun u => ¬ c u = B) ⊆
          (B4.filter fun T => T ⊆ E).biUnion fun T => T.powersetCard 2 := by
        intro u hu
        obtain ⟨a, b⟩ := mem_filter.mp hu
        obtain ⟨a, r⟩ := mem_powersetCard.mp a
        obtain ⟨T, hT, uT⟩ := deckt u a r ((p2 u (a.trans ES) r).resolve_left b)
        exact mem_biUnion.mpr ⟨T, hT, mem_powersetCard.mpr ⟨uT, r⟩⟩
      have := (card_le_card sub).trans (card_biUnion_le_card_mul _ _ 6 fun T hT => by
        rw [card_powersetCard, (b4 (mem_filter.mp hT).1).2.1]; decide)
      omega
    have a := card_nsmul_le_sum N _ 2 zwei
    rw [zwei8_doppelt N B4 (fun E T => T ⊆ E)] at a
    have b := sum_le_card_nsmul B4 (fun T => (N.filter fun E => T ⊆ E).card) 6 fun T hT =>
      sechser T (b4 hT).1 (b4 hT).2.1 N (filter_subset _ _)
    have e : B4.card ≤ 5 := five (j := 4) (by omega) (by omega)
    rw [nsmul_eq_mul, Nat.cast_id] at a b
    omega
  -- conclusion
  have oS := o S (Subset.refl _) (by omega)
  have SL : c S ∉ L := fun m => wegB S (Subset.refl _) oS (nurB S (Subset.refl _) (by omega) m)
  have WP : W ∈ P := by
    obtain ⟨u, hu⟩ := card_pos.mp m0
    exact (m2 hu).2.2 ▸ h.st.farben u (o u (m2 hu).1 (m2 hu).2.1.ge)
  have LD : L \ {B, W} = L.erase B := by
    ext t
    simp only [mem_sdiff, mem_insert, mem_singleton, mem_erase, not_or]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, fun e => WL (e ▸ h.2)⟩⟩
  refine h.ab (X := S) (n := 14) (by omega) {B, W} {c S} (insert_subset (h.st.teilL h.BL)
    (singleton_subset_iff.mpr WP)) (fun t ht => ?_) (fun t ht x ox Sx => ?_) (fun t ht => ?_)
    (by rw [card_pair BW]) (by rw [LD, card_erase_of_mem h.BL, h.l4, card_singleton]) sechs14m
  · rcases mem_insert.mp ht with rfl | ht
    · exact h.BH
    · rw [mem_singleton.mp ht]; exact WH
  · rcases mem_insert.mp ht with rfl | ht
    · exact wegB x Sx ox
    · rw [mem_singleton.mp ht]; exact wegW x Sx ox
  · rw [mem_singleton.mp ht]
    refine ⟨SL, fun m => ?_, S, oS, rfl, Subset.refl _⟩
    rcases mem_insert.mp m with m | m
    · exact SL (m ▸ h.BL)
    · exact wegW S (Subset.refl _) oS (mem_singleton.mp m)

theorem Zwei8.keinGegen (h : Zwei8 c P L H A B) {w z : Finset (Fin 22)} (w2 : w.card = 2)
    (z2 : z.card = 2) (cw : c w ∉ L) (cz : c zᶜ ∉ H) : c zᶜ ∉ L := by
  intro VL
  have key {A B : Fin k} (h : Zwei8 c P L H A B) (cA : c zᶜ = A) : False := by
    have zc : zᶜ.card = 20 := by rw [card_compl, Fintype.card_fin, z2]
    obtain ⟨K, KD, K5, _, unter⟩ := zwei8_minimal (c := c)
      ((univ : Finset (Finset (Fin 22))).filter fun x =>
        (2 ≤ x.card ∧ x.card ≤ 8 ∧ x ⊆ zᶜ) ∧ c x ∈ insert A (L ∩ H)) (insert A (L ∩ H))
      (fun x hx => (mem_filter.mp hx).2.2) fun t ht s => by
        rcases mem_insert.mp ht with rfl | ht
        · refine h.st.unten zᶜ (offen_iff.mpr (by omega)) VL (cA.symm ▸ s.mono fun x hx => ?_)
          obtain ⟨⟨a, b, r⟩, _⟩ := (mem_filter.mp hx).2
          exact ⟨offen_iff.mpr (by omega), Finset.ssubset_iff_subset_ne.mpr
            ⟨r, fun e => by rw [e] at b; omega⟩⟩
        · exact h.st.beide t (mem_inter.mp ht).1 (mem_inter.mp ht).2 (s.mono fun x hx =>
            offen_iff.mpr (by have := (mem_filter.mp hx).2.1; omega))
    rw [card_insert_of_notMem fun m => h.AH (mem_inter.mp m).2, h.s2] at K5
    obtain ⟨S, Sz, S8, frei⟩ := zwei8_frei K (fun x hx => (mem_filter.mp (KD hx)).2.1.1) 7 zᶜ (by
      rw [zc]; exact lt_of_le_of_lt K5 (by decide))
    refine h.achter cw S8 (fun u _ u2 cu => h.eine u2 w2 cu cw) (fun Q QS Q4 u uQ u2 cu cQ => ?_)
      fun T TS T2 TL => ?_
    · rw [← cu]
      exact h.viererregel u2 z2 (cu ▸ cw) cz (.inl VL) Q4 uQ (Subset.refl _)
        (offen_iff.mpr (by omega)) cQ
    · have no : c T ∉ insert A (L ∩ H) := fun m => by
        obtain ⟨x, hx, xT⟩ := unter T (mem_filter.mpr ⟨mem_univ _,
          ⟨T2, by have := card_le_card TS; omega, TS.trans Sz⟩, m⟩)
        exact frei x hx (xT.trans TS)
      rcases h.rest _ TL with m | m | m
      · exact (no (mem_insert_of_mem m)).elim
      · exact (no (m ▸ mem_insert_self _ _)).elim
      · exact m
  rcases h.rest _ VL with m | m | m
  · exact cz (mem_inter.mp m).2
  · exact key h m
  · exact key h.tausch m

/-- **The same new colour of pairs at both ends.** -/
theorem Zwei8.gleich (h : Zwei8 c P L H A B) {w z : Finset (Fin 22)} (w2 : w.card = 2)
    (z2 : z.card = 2) (cw : c w ∉ L) (cz : c zᶜ ∉ H) : c zᶜ = c w ∧ c w ∉ H := by
  obtain ⟨A', B', h'⟩ := h.spiegel
  have VL := h.keinGegen w2 z2 cw cz
  have dd : dual c wᶜ = c w := by simp [dual]
  have WH : c w ∉ H := by
    have := h'.keinGegen z2 w2 cz (by rw [dd]; exact cw)
    rwa [dd] at this
  refine ⟨?_, WH⟩
  by_contra ne
  obtain ⟨u, uw, u2, cu⟩ := h.gegen w (by omega)
  have cuz : c uᶜ = c zᶜ := h'.eine u2 z2 cu cz
  have uc : uᶜ.card = 20 := by rw [card_compl, Fintype.card_fin, u2]
  obtain ⟨e, _, _, st⟩ := h.st.ausschnitt (n := 18) (X := w) (Y := uᶜ) (L' := insert (c w) L)
    (H' := insert (c uᶜ) H) (fun p hp => mem_compl.mpr fun pu => disjoint_left.mp uw pu hp)
    (by rw [uc, w2]) (fun t ht => by
      rcases mem_insert.mp ht with rfl | ht
      · exact .inr ⟨w, offen_iff.mpr (by omega), rfl, Subset.refl _⟩
      · exact .inl ht) (fun t ht => by
      rcases mem_insert.mp ht with rfl | ht
      · exact .inr ⟨uᶜ, offen_iff.mpr (by omega), rfl, Subset.refl _⟩
      · exact .inl ht)
  have i : insert (c w) L ∩ insert (c uᶜ) H = L ∩ H := by
    rw [cuz]
    ext t
    simp only [mem_inter, mem_insert]
    constructor
    · rintro ⟨rfl | a, b | b⟩
      · exact (ne b.symm).elim
      · exact (WH b).elim
      · exact (VL (b ▸ a)).elim
      · exact ⟨a, b⟩
    · exact fun h => ⟨.inr h.1, .inr h.2⟩
  exact zwei8_z1 _ _ _ _ _ st h.p8 (by rw [card_insert_of_notMem cw, h.l4])
    (by rw [card_insert_of_notMem cu, h.h4]) (by rw [i, h.s2])

end
end Kern
