/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.Eins8k

open Finset
namespace Kern

theorem eins8_stern_dreieck {G : Finset (Finset (Fin 22))} (g2 : ∀ e ∈ G, e.card = 2)
    (treff : ∀ e ∈ G, ∀ f ∈ G, ¬ Disjoint e f) :
    (∃ z, ∀ e ∈ G, z ∈ e) ∨ ∃ x y z : Fin 22, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ {x, y} ∈ G ∧ {x, z} ∈ G ∧
      {y, z} ∈ G ∧ G.card ≤ 3 := by
  by_contra! no
  obtain ⟨stern, dreieck⟩ := no
  obtain ⟨e, eG, _⟩ := stern 0
  obtain ⟨x, y, xy, rfl⟩ := card_eq_two.mp (g2 e eG)

  have form {a b : Fin 22} (ab : {a, b} ∈ G) {f} (fG : f ∈ G) (af : a ∉ f) :
      ∃ w, w ≠ b ∧ w ≠ a ∧ f = {b, w} := by
    obtain ⟨q, hq, qf⟩ := not_disjoint_iff.mp (treff _ ab f fG)
    have bf : b ∈ f := by
      rcases mem_insert.mp hq with rfl | hq
      · exact (af qf).elim
      · exact mem_singleton.mp hq ▸ qf
    obtain ⟨p, r, pr, rfl⟩ := card_eq_two.mp (g2 f fG)
    simp only [mem_insert, mem_singleton, not_or] at bf af
    rcases bf with rfl | rfl
    · exact ⟨r, pr.symm, fun e => af.2 e.symm, rfl⟩
    · exact ⟨p, pr, fun e => af.1 e.symm, pair_comm _ _⟩
  obtain ⟨f, fG, xf⟩ := stern x
  obtain ⟨z, zy, zx, rfl⟩ := form eG fG xf
  obtain ⟨k, kG, yk⟩ := stern y
  obtain ⟨w, wx, wy, rfl⟩ := form (by rwa [pair_comm]) kG yk
  have wz : w = z := by
    obtain ⟨q, hq, hq'⟩ := not_disjoint_iff.mp (treff _ fG _ kG)
    simp only [mem_insert, mem_singleton] at hq hq'
    rcases hq with rfl | rfl <;> rcases hq' with r | r
    · exact (xy r.symm).elim
    · exact (wy r.symm).elim
    · exact (zx r).elim
    · exact r.symm
  subst wz
  have := dreieck x y w xy wx.symm wy.symm eG kG fG
  have sub : G ⊆ {{x, y}, {x, w}, {y, w}} := by
    intro m mG
    simp only [mem_insert, mem_singleton]
    by_cases xm : x ∈ m
    · by_cases ym : y ∈ m
      · left
        exact (eq_of_subset_of_card_le (insert_subset xm (singleton_subset_iff.mpr ym))
          (by rw [g2 m mG, card_pair xy])).symm
      · right; left
        obtain ⟨v, vx, vy, rfl⟩ := form (a := y) (b := x) (by rwa [pair_comm]) mG ym
        obtain ⟨q, hq, hq'⟩ := not_disjoint_iff.mp (treff _ fG _ mG)
        simp only [mem_insert, mem_singleton] at hq hq'
        rcases hq with rfl | rfl <;> rcases hq' with r | r
        · exact (xy r.symm).elim
        · exact (vy r.symm).elim
        · exact (zx r).elim
        · rw [r]
    · right; right
      obtain ⟨v, vy, vx, rfl⟩ := form eG mG xm
      obtain ⟨q, hq, hq'⟩ := not_disjoint_iff.mp (treff _ kG _ mG)
      simp only [mem_insert, mem_singleton] at hq hq'
      rcases hq with rfl | rfl <;> rcases hq' with r | r
      · exact (xy r).elim
      · exact (vx r.symm).elim
      · exact (zy r).elim
      · rw [r]
  have := (card_le_card sub).trans card_le_three
  omega

section
variable {k : ℕ} {c : Finset (Fin 22) → Fin k} {P L H : Finset (Fin k)} {t : Fin k}

theorem Eins8Hat.mono {s : Fin k} {p q : ℕ} (a : Eins8Hat c s p) (qp : q ≤ p) :
    Eins8Hat c s q := by
  obtain ⟨M, MG, rfl, d⟩ := a
  obtain ⟨N, NM, Nq⟩ := exists_subset_card_eq qp
  exact ⟨N, NM.trans MG, Nq, fun x hx y hy => d x (NM hx) y (NM hy)⟩

theorem eins8_hat_eins {e : Finset (Fin 22)} (e2 : e.card = 2) : Eins8Hat c (c e) 1 :=
  ⟨{e}, singleton_subset_iff.mpr (eins8_mem_kl.mpr ⟨e2, rfl⟩), card_singleton _,
    fun _ ha _ hb ne => (ne ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)).elim⟩

theorem Eins8.farbe_neu (h : Eins8 c P L H) {e : Finset (Fin 22)} (he : e ∈ eins8Neu c L) :
    c e ∈ H \ L := by
  obtain ⟨e2, eL⟩ := eins8_mem_neu.mp he
  exact mem_sdiff.mpr ⟨h.paar e2 eL, eL⟩

theorem Eins8.drei_farben (h : Eins8 c P L H) :
    ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ H \ L = {x, y, z} := by
  refine card_eq_three.mp ?_
  have := card_sdiff_add_card_inter H L
  rw [inter_comm, h.s1, h.h4] at this
  omega

theorem Eins8.hatH (h : Eins8 c P L H) {s : Fin k} (sH : s ∈ H \ L) {p : ℕ}
    (a : Eins8Hat c s p) : Eins8Grenze (dual c) s (eins8Match 22 p) :=
  h.spiegel.hat (mem_sdiff.mp sH).1 (by rwa [dual_dual])

theorem Eins8.hatL (h : Eins8 c P L H) {s : Fin k} (sL : s ∈ L \ H) {p : ℕ}
    (a : Eins8Hat (dual c) s p) : Eins8Grenze c s (eins8Match 22 p) :=
  h.hat (mem_sdiff.mp sL).1 a

/-- Two different new colours at the bottom. -/
def Eins8Zwei (c : Finset (Fin 22) → Fin k) (L : Finset (Fin k)) : Prop :=
  ∃ e ∈ eins8Neu c L, ∃ f ∈ eins8Neu c L, c e ≠ c f

theorem Eins8Zwei.andere (z : Eins8Zwei c L) (r : Fin k) : ∃ f ∈ eins8Neu c L, c f ≠ r := by
  obtain ⟨e, he, f, hf, ne⟩ := z
  by_cases er : c e = r
  · exact ⟨f, hf, fun fr => ne (er.trans fr.symm)⟩
  · exact ⟨e, he, er⟩

theorem Eins8.muster (h : Eins8 c P L H) (z : Eins8Zwei c L)
    (M5 : ∃ M ⊆ eins8Neu c L, M.card = 5 ∧ Eins8Disj M) :
    ∃ r q, r ≠ q ∧ r ∈ H \ L ∧ q ∈ H \ L ∧
      (Eins8Hat c r 3 ∧ Eins8Hat c q 1 ∨ Eins8Hat c r 2 ∧ Eins8Hat c q 2) := by
  obtain ⟨M, MN, M5, d⟩ := M5
  obtain ⟨x, y, w, xy, xw, yw, E⟩ := h.drei_farben
  have hat (r) (p) (le : p ≤ (M.filter fun e => c e = r).card) : Eins8Hat c r p :=
    Eins8Hat.mono ⟨_, fun e he => by
      obtain ⟨a, b⟩ := mem_filter.mp he
      exact eins8_mem_kl.mpr ⟨(eins8_mem_neu.mp (MN a)).1, b⟩, rfl, fun a ha b hb =>
      d a (mem_filter.mp ha).1 b (mem_filter.mp hb).1⟩ le
  have sum := card_eq_sum_card_fiberwise (f := c) (s := M) (t := H \ L) fun e he =>
    h.farbe_neu (MN he)
  rw [E, sum_insert (by simp [xy, xw]), sum_pair yw, M5] at sum
  have gross (r) (hr : r ∈ H \ L) (le : 3 ≤ (M.filter fun e => c e = r).card) :
      ∃ r q, r ≠ q ∧ r ∈ H \ L ∧ q ∈ H \ L ∧
        (Eins8Hat c r 3 ∧ Eins8Hat c q 1 ∨ Eins8Hat c r 2 ∧ Eins8Hat c q 2) := by
    obtain ⟨f, hf, ne⟩ := z.andere r
    exact ⟨r, c f, ne.symm, hr, h.farbe_neu hf, .inl ⟨hat r 3 le,
      eins8_hat_eins (eins8_mem_neu.mp hf).1⟩⟩
  have xE : x ∈ H \ L := by simp [E]
  have yE : y ∈ H \ L := by simp [E]
  have wE : w ∈ H \ L := by simp [E]
  by_cases gx : 3 ≤ (M.filter fun e => c e = x).card
  · exact gross x xE gx
  by_cases gy : 3 ≤ (M.filter fun e => c e = y).card
  · exact gross y yE gy
  by_cases gw : 3 ≤ (M.filter fun e => c e = w).card
  · exact gross w wE gw
  by_cases kx : 2 ≤ (M.filter fun e => c e = x).card
  · by_cases ky : 2 ≤ (M.filter fun e => c e = y).card
    · exact ⟨x, y, xy, xE, yE, .inr ⟨hat x 2 kx, hat y 2 ky⟩⟩
    · exact ⟨x, w, xw, xE, wE, .inr ⟨hat x 2 kx, hat w 2 (by omega)⟩⟩
  · exact ⟨y, w, yw, yE, wE, .inr ⟨hat y 2 (by omega), hat w 2 (by omega)⟩⟩

theorem Eins8.zwei_eins (h : Eins8 c P L H) (hT : L ∩ H = {t}) (z : Eins8Zwei c L)
    (eine : ¬ Eins8Zwei (dual c) H) : False := by
  have hT' : H ∩ L = {t} := by rw [inter_comm]; exact hT

  obtain ⟨M, MN, M5, d⟩ : ∃ M ⊆ eins8Neu (dual c) H, M.card = 5 ∧ Eins8Disj M := by
    obtain ⟨e, he, f, hf, ne⟩ := z
    obtain ⟨e2, eL⟩ := eins8_mem_neu.mp he
    obtain ⟨f2, fL⟩ := eins8_mem_neu.mp hf
    exact h.spiegel.fuenf hT' e2 f2 (by simpa [dual] using eL) (by simpa [dual] using fL)
      (by simpa [dual] using ne)
  obtain ⟨o, oM⟩ := card_pos.mp (show 0 < M.card by omega)
  have oN := MN oM
  have o2 := (eins8_mem_neu.mp oN).1
  set a := dual c o with ha
  have aL : a ∈ L \ H := h.spiegel.farbe_neu oN
  have ga := h.hatL aL (p := 5) ⟨M, fun e he => eins8_mem_kl.mpr
    ⟨(eins8_mem_neu.mp (MN he)).1, by
      by_contra ne; exact eine ⟨e, MN he, o, oN, ne⟩⟩, M5, d⟩
  by_cases zwei : ∃ r ∈ H \ L, Eins8Hat c r 2
  · obtain ⟨r, hr, hat⟩ := zwei
    obtain ⟨f, hf, ne⟩ := z.andere r
    have fE := h.farbe_neu hf
    exact h.zeile5_21 hT ne.symm aL hr fE ga (h.hatH hr hat)
      (h.hatH fE (eins8_hat_eins (eins8_mem_neu.mp hf).1))
  push Not at zwei
  obtain ⟨e, he, f, hf, ne⟩ := z
  have eE := h.farbe_neu he
  have fE := h.farbe_neu hf
  have e1 := h.hatH eE (eins8_hat_eins (eins8_mem_neu.mp he).1)
  have f1 := h.hatH fE (eins8_hat_eins (eins8_mem_neu.mp hf).1)
  by_cases dritte : ∃ g ∈ eins8Neu c L, c g ≠ c e ∧ c g ≠ c f
  · obtain ⟨g, hg, ge, gf⟩ := dritte
    have gE := h.farbe_neu hg
    exact h.zeile5_111 hT ne ge.symm gf.symm aL eE fE gE ga e1 f1
      (h.hatH gE (eins8_hat_eins (eins8_mem_neu.mp hg).1))
  push Not at dritte

  have klasse (r) (hr : r ∈ H \ L) := eins8_stern_dreieck (G := eins8Kl c r)
    (fun e he => (eins8_mem_kl.mp he).1) fun x hx y hy dis => zwei r hr (by
      have x2 := (eins8_mem_kl.mp hx).1
      have ne : x ≠ y := fun r => by
        subst r
        rw [disjoint_self.mp dis] at x2; simp at x2
      refine ⟨{x, y}, insert_subset hx (singleton_subset_iff.mpr hy), card_pair ne, ?_⟩
      intro a ha b hb nab
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (nab rfl).elim
      · exact dis
      · exact dis.symm
      · exact (nab rfl).elim)
  have viele := h.viele hT (e := o) o2 (eins8_mem_neu.mp oN).2
  have teil (B) : ((eins8Neu c L).filter fun x => Disjoint x B) ⊆
      ((eins8Kl c (c e)).filter fun x => Disjoint x B) ∪
        (eins8Kl c (c f)).filter fun x => Disjoint x B := by
    intro x hx
    obtain ⟨xN, dx⟩ := mem_filter.mp hx
    have x2 := (eins8_mem_neu.mp xN).1
    by_cases xe : c x = c e
    · exact mem_union_left _ (mem_filter.mpr ⟨eins8_mem_kl.mpr ⟨x2, xe⟩, dx⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨eins8_mem_kl.mpr ⟨x2, dritte x xN xe⟩, dx⟩)
  have leer {r : Fin k} {z : Fin 22} (s : ∀ e ∈ eins8Kl c r, z ∈ e) {B : Finset (Fin 22)}
      (zB : z ∈ B) : ((eins8Kl c r).filter fun x => Disjoint x B).card = 0 :=
    card_eq_zero.mpr (filter_eq_empty_iff.mpr fun x hx dx => disjoint_left.mp dx (s x hx) zB)
  have grenze (B) := (card_le_card (teil B)).trans (card_union_le _ _)
  rcases klasse _ eE with ⟨u, su⟩ | ⟨x, y, w, xy, xw, yw, p, q, r, e3⟩ <;>
    rcases klasse _ fE with ⟨v, sv⟩ | ⟨x', y', w', xy', xw', yw', p', q', r', f3⟩
  · have := viele {u, v}
    have := grenze {u, v}
    rw [leer su (by simp), leer sv (by simp)] at this
    have := card_le_two (a := u) (b := v)
    omega
  · have := viele {u}
    have := grenze {u}
    rw [leer su (by simp)] at this
    have := card_filter_le (eins8Kl c (c f)) fun x => Disjoint x {u}
    have := card_singleton u
    omega
  · have := viele {v}
    have := grenze {v}
    rw [leer sv (by simp)] at this
    have := card_filter_le (eins8Kl c (c e)) fun x => Disjoint x {v}
    have := card_singleton v
    omega
  · exact h.zeile5_drei hT ne aL eE fE ga
      (h.spiegel.dreieck (mem_sdiff.mp eE).1 (by
        rw [dual_dual]; exact ⟨x, y, w, xy, xw, yw, p, q, r⟩))
      (h.spiegel.dreieck (mem_sdiff.mp fE).1 (by
        rw [dual_dual]; exact ⟨x', y', w', xy', xw', yw', p', q', r'⟩))

theorem Eins8.eine_zaeh (h : Eins8 c P L H) (hT : L ∩ H = {t}) (eine : ¬ Eins8Zwei c L)
    {e o : Finset (Fin 22)} (he : e ∈ eins8Neu c L) (ho : o ∈ eins8Neu (dual c) H) :
    Eins8Zaeh c (c e) := fun B => by
  obtain ⟨o2, oH⟩ := eins8_mem_neu.mp ho
  refine (h.viele hT o2 oH B).trans (Nat.add_le_add_right (card_le_card fun x hx => ?_) _)
  obtain ⟨xN, d⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨eins8_mem_kl.mpr ⟨(eins8_mem_neu.mp xN).1, ?_⟩, d⟩
  by_contra ne
  exact eine ⟨x, xN, e, he, ne⟩

theorem Eins8.kein_neues (h : Eins8 c P L H) (hT : L ∩ H = {t}) {X : Finset (Fin 22)}
    (X2 : X.card = 2) : c X ∈ L := by
  by_contra neu
  have hT' : H ∩ L = {t} := by rw [inter_comm]; exact hT
  have he : X ∈ eins8Neu c L := eins8_mem_neu.mpr ⟨X2, neu⟩

  obtain ⟨o, ho⟩ : ∃ o, o ∈ eins8Neu (dual c) H := by
    have := h.spiegel.viele hT' X2 (by simpa [dual] using neu) ∅
    rw [card_empty] at this
    obtain ⟨o, ho⟩ := card_pos.mp
      (show 0 < ((eins8Neu (dual c) H).filter fun x => Disjoint x ∅).card by omega)
    exact ⟨o, (mem_filter.mp ho).1⟩
  by_cases zu : Eins8Zwei c L <;> by_cases zo : Eins8Zwei (dual c) H
  · obtain ⟨r, q, rq, rE, qE, m⟩ := h.muster zu (by
      obtain ⟨e, he, f, hf, ne⟩ := zo
      obtain ⟨e2, eH⟩ := eins8_mem_neu.mp he
      obtain ⟨f2, fH⟩ := eins8_mem_neu.mp hf
      exact h.fuenf hT e2 f2 eH fH ne)
    obtain ⟨a, b, ab, aE, bE, m'⟩ := h.spiegel.muster zo (by
      obtain ⟨e, he, f, hf, ne⟩ := zu
      obtain ⟨e2, eL⟩ := eins8_mem_neu.mp he
      obtain ⟨f2, fL⟩ := eins8_mem_neu.mp hf
      exact h.spiegel.fuenf hT' e2 f2 (by simpa [dual] using eL) (by simpa [dual] using fL)
        (by simpa [dual] using ne))
    rcases m' with ⟨a3, b1⟩ | ⟨a2, b2⟩ <;> rcases m with ⟨r3, q1⟩ | ⟨r2, q2⟩
    · exact h.zeile31_31 hT ab rq aE bE rE qE (h.hatL aE a3) (h.hatL bE b1) (h.hatH rE r3)
        (h.hatH qE q1)
    · exact h.zeile31_22 hT ab rq aE bE rE qE (h.hatL aE a3) (h.hatL bE b1) (h.hatH rE r2)
        (h.hatH qE q2)
    · refine h.spiegel.zeile31_22 hT' rq ab rE qE aE bE (h.hatH rE r3) (h.hatH qE q1) ?_ ?_
      · rw [dual_dual]; exact h.hatL aE a2
      · rw [dual_dual]; exact h.hatL bE b2
    · exact h.zeile22_22 hT ab rq aE bE rE qE (h.hatL aE a2) (h.hatL bE b2) (h.hatH rE r2)
        (h.hatH qE q2)
  · exact h.zwei_eins hT zu zo
  · exact h.spiegel.zwei_eins hT' zo (by rwa [dual_dual])
  · have aE := h.spiegel.farbe_neu ho
    have bE := h.farbe_neu he
    have zb := h.eine_zaeh hT zu he ho
    have za := h.spiegel.eine_zaeh hT' zo ho (by rwa [dual_dual])
    exact h.zeile_rest hT aE bE (h.zaeh (mem_sdiff.mp aE).1 za)
      (h.spiegel.zaeh (mem_sdiff.mp bE).1 (by rwa [dual_dual]))

end

theorem acht22_eins (lokal : Lokal17) : Aus 8 22 4 4 1 :=
  acht22_eins_bedingt lokal fun _ _ _ _ _ h _ X2 => by
    obtain ⟨_, hT⟩ := card_eq_one.mp h.s1
    exact h.kein_neues hT X2

end Kern
