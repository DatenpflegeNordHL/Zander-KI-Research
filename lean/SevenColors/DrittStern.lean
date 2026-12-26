/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.DrittGraph

/-! # The point bound `3s` for `s ≤ 8`

Around a point of degree at least four the edges at distance two form a matching of the
neighbours (`stern`).  Hence such a point needs `s ≥ 7`, and three of its neighbours are cubic;
deleting them leaves a graph without triangles and four-cycles that has too many points. -/

open Finset
namespace Kern.Dritt
open Neuner (anz)

variable {n : ℕ} {f : Finset (Fin n) → Option (Fin 3)} {t : Fin 3}
variable {W : Finset (Fin n)} {s : ℕ}

/-- A five-cycle `a b c d e` with neighbours `x` of `a` and `y` of `c`: these are not joined. -/
theorem Drei.fuenfkreis (d : Drei f t W) (L : Lok f t) {a b c g e x y : Fin n}
    (aW : a ∈ W) (bW : b ∈ W) (cW : c ∈ W) (gW : g ∈ W) (eW : e ∈ W) (xW : x ∈ W) (yW : y ∈ W)
    (ab : Adj f t a b) (bc : Adj f t b c) (cg : Adj f t c g) (ge : Adj f t g e)
    (ae : Adj f t a e) (ax : Adj f t a x) (cy : Adj f t c y) (xb : x ≠ b) (xe : x ≠ e)
    (yb : y ≠ b) (yg : y ≠ g) : ¬ Adj f t x y := by
  intro xy
  have dr := d.ohneDrei L
  have vr := d.ohneVier L
  obtain ⟨p, pW, bp, pa, pc⟩ := d.dritter bW a c
  obtain ⟨q, qW, gq, qc, qe⟩ := d.dritter gW c e
  have ac : a ≠ c := fun h => by subst h; exact dr a aW g gW e eW cg ge ae
  have ag : a ≠ g := fun h => by subst h; exact dr a aW b bW c cW ab bc cg.symm
  have be : b ≠ e := fun h => by subst h; exact dr b bW c cW g gW bc cg ge.symm
  have bg : b ≠ g := fun h => by subst h; exact dr a aW b bW e eW ab ge ae
  have ce : c ≠ e := fun h => by subst h; exact dr a aW b bW c cW ab bc ae
  have h1 : x ≠ c := fun h => by subst h; exact dr a aW b bW x xW ab bc ax
  have h2 : x ≠ g := fun h => by subst h; exact dr a aW x xW e eW ax ge ae
  have h3 : y ≠ a := fun h => by subst h; exact dr y yW b bW c cW ab bc cy.symm
  have h4 : y ≠ e := fun h => by subst h; exact dr c cW g gW y yW cg ge cy
  have h5 : p ≠ x := fun h => by subst h; exact dr a aW b bW p pW ab bp ax
  have h6 : p ≠ y := fun h => by subst h; exact dr b bW c cW p pW bc cy bp
  have h7 : p ≠ g := fun h => by subst h; exact dr b bW c cW p pW bc cg bp
  have h8 : p ≠ e := fun h => by subst h; exact dr a aW b bW p pW ab bp ae
  have h9 : q ≠ x := fun h => by
    subst h; exact vr a aW g gW q qW e eW ag qe ax gq ae ge
  have i1 : q ≠ y := fun h => by subst h; exact dr c cW g gW q qW cg gq cy
  have i2 : q ≠ a := fun h => by subst h; exact dr g gW e eW q qW ge ae.symm gq
  have i3 : q ≠ b := fun h => by subst h; exact dr q qW c cW g gW bc cg gq.symm
  have i4 : p ≠ q := fun h => by
    subst h; exact vr b bW g gW p pW c cW bg pc bp gq bc cg.symm
  exact lokal' L (l := [a, b, c, g, e, x, p, y, q]) (by
    simp [ab.ne, bc.ne, cg.ne, ge.ne, ae.ne, ax.ne, cy.ne, xy.ne, bp.ne, gq.ne, xb.symm, xe.symm,
      yb.symm, yg.symm, pa.symm, pc.symm, qc.symm, qe.symm, ac, ag, be, bg, ce, h1.symm, h2.symm,
      h3.symm, h4.symm, h5.symm, h6, h7.symm, h8.symm, h9.symm, i1.symm, i2.symm, i3.symm, i4])
    (by simp)
    (r := [(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(1,6),(2,7),(3,8),(5,7)])
    (by simp [ab, bc, cg, ge, ae, ax, bp, cy, gq, xy]) zertK3 wahrK3

/-- Two five-cycles through the edge `v u` need `v` of degree three. -/
theorem Drei.zweikreise (d : Drei f t W) (L : Lok f t) {v u a b c p q r o : Fin n}
    (vW : v ∈ W) (uW : u ∈ W) (aW : a ∈ W) (bW : b ∈ W) (cW : c ∈ W) (pW : p ∈ W) (qW : q ∈ W)
    (rW : r ∈ W) (oW : o ∈ W)
    (vu : Adj f t v u) (va : Adj f t v a) (vb : Adj f t v b) (vc : Adj f t v c)
    (up : Adj f t u p) (uq : Adj f t u q) (ar : Adj f t a r) (bo : Adj f t b o)
    (pr : Adj f t p r) (ua : u ≠ a) (ub : u ≠ b) (uc : u ≠ c) (ab : a ≠ b) (ac : a ≠ c)
    (bc : b ≠ c) (pq : p ≠ q) (pv : p ≠ v) (qv : q ≠ v) (rv : r ≠ v) (ov : o ≠ v) :
    ¬ Adj f t q o := by
  intro qo
  have dr := d.ohneDrei L
  have vr := d.ohneVier L
  -- points at distance one and two
  have eins {x y z : Fin n} (xW : x ∈ W) (yW : y ∈ W) (zW : z ∈ W) (vx : Adj f t v x)
      (vy : Adj f t v y) (yz : Adj f t y z) : x ≠ z := fun h => by
    subst h; exact dr v vW y yW x xW vy yz vx
  have zwei {x y z w : Fin n} (xW : x ∈ W) (yW : y ∈ W) (zW : z ∈ W) (vx : Adj f t v x)
      (vy : Adj f t v y) (xy : x ≠ y) (xz : Adj f t x z) (yw : Adj f t y w) (zv : z ≠ v) :
      z ≠ w := fun h => by
    subst h; exact vr x xW y yW z zW v vW xy zv xz yw vx.symm vy.symm
  exact lokal' L (l := [v, u, a, b, c, p, q, r, o]) (by
    simp [vu.ne, va.ne, vb.ne, vc.ne, ua, ub, uc, ab, ac, bc, pq, pv.symm, qv.symm, rv.symm,
      ov.symm, up.ne, uq.ne, ar.ne, bo.ne, pr.ne, qo.ne,
      eins uW aW rW vu va ar, eins uW bW oW vu vb bo, eins aW uW pW va vu up,
      eins aW uW qW va vu uq, eins aW bW oW va vb bo, eins bW uW pW vb vu up,
      eins bW uW qW vb vu uq, eins bW aW rW vb va ar, eins cW uW pW vc vu up,
      eins cW uW qW vc vu uq, eins cW aW rW vc va ar, eins cW bW oW vc vb bo,
      zwei uW bW pW vu vb ub up bo pv, zwei uW aW qW vu va ua uq ar qv,
      zwei aW bW rW va vb ab ar bo rv]) (by simp)
    (r := [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(2,7),(3,8),(5,7),(6,8)])
    (by simp [vu, va, vb, vc, up, uq, ar, bo, pr, qo]) zertK4 wahrK4

/-- The points other than `v` behind the points of `U`. -/
def ring (f : Finset (Fin n) → Option (Fin 3)) (t : Fin 3) (W : Finset (Fin n)) (v : Fin n)
    (U : Finset (Fin n)) : Finset (Fin n) := U.biUnion fun u => (nb f t W u).erase v

theorem mem_ring {v x : Fin n} {U : Finset (Fin n)} :
    x ∈ ring f t W v U ↔ ∃ u ∈ U, x ≠ v ∧ x ∈ W ∧ Adj f t u x := by
  simp only [ring, mem_biUnion, mem_erase, mem_nb]

theorem card_ring (vr : OhneVier f t W) {v : Fin n} (vW : v ∈ W) {U : Finset (Fin n)}
    (hU : U ⊆ nb f t W v) :
    (ring f t W v U).card = ∑ u ∈ U, ((nb f t W u).card - 1) := by
  rw [ring, card_biUnion]
  · refine sum_congr rfl fun u hu => card_erase_of_mem ?_
    exact mem_nb.mpr ⟨vW, (mem_nb.mp (hU hu)).2.symm⟩
  · intro a ha b hb ab
    refine disjoint_left.mpr fun x xa xb => ?_
    obtain ⟨xv, xa⟩ := mem_erase.mp xa
    obtain ⟨xW, xa⟩ := mem_nb.mp xa
    have xb := (mem_nb.mp (mem_erase.mp xb).2).2
    obtain ⟨aW, va⟩ := mem_nb.mp (hU ha)
    obtain ⟨bW, vb⟩ := mem_nb.mp (hU hb)
    exact vr a aW b bW x xW v vW ab xv xa xb va.symm vb.symm

theorem nicht_ring (dr : OhneDrei f t W) {v x : Fin n} (vW : v ∈ W) {U : Finset (Fin n)}
    (hU : U ⊆ nb f t W v) (hx : x ∈ ring f t W v U) : ¬ Adj f t v x := by
  obtain ⟨u, hu, -, xW, ux⟩ := mem_ring.mp hx
  obtain ⟨uW, vu⟩ := mem_nb.mp (hU hu)
  exact dr v vW u uW x xW vu ux

/-- `u` sees an end of the edge `Q`. -/
def Sieht (f : Finset (Fin n) → Option (Fin 3)) (t : Fin 3) (v u : Fin n) (Q : Finset (Fin n)) :
    Prop := ∃ x ∈ Q, x ≠ v ∧ Adj f t u x

open Classical in
/-- Every neighbour in `U` sees at most one edge behind `U`, and every edge is seen twice. -/
theorem Drei.stern_kanten (d : Drei f t W) (L : Lok f t) {v : Fin n} (vW : v ∈ W)
    (vier : 4 ≤ (nb f t W v).card) {U : Finset (Fin n)} (hU : U ⊆ nb f t W v) :
    2 * anz f (insert v (ring f t W v U)) t ≤ U.card := by
  have dr := d.ohneDrei L
  have vr := d.ohneVier L
  let X := ring f t W v U
  have vX : v ∉ X := fun hv => (mem_ring.mp hv).choose_spec.2.1 rfl
  have XW : X ⊆ W := fun x hx => (mem_ring.mp hx).choose_spec.2.2.1
  let E := ((insert v X).powersetCard 2).filter fun Q => f Q = some t
  -- the ends of an edge
  have enden (Q) (hQ : Q ∈ E) : ∃ x y, Q = {x, y} ∧ x ∈ X ∧ y ∈ X ∧ Adj f t x y := by
    obtain ⟨hQ, col⟩ := mem_filter.mp hQ
    obtain ⟨sub, two⟩ := mem_powersetCard.mp hQ
    obtain ⟨x, y, xy, rfl⟩ := card_eq_two.mp two
    have hx := sub (mem_insert_self _ _)
    have hy := sub (mem_insert_of_mem (mem_singleton_self _))
    have a : Adj f t x y := ⟨xy, col⟩
    refine ⟨x, y, rfl, ?_, ?_, a⟩
    · rcases mem_insert.mp hx with rfl | hx
      · rcases mem_insert.mp hy with hy | hy
        · exact absurd hy.symm xy
        · exact absurd a (nicht_ring dr vW hU hy)
      · exact hx
    · rcases mem_insert.mp hy with rfl | hy
      · rcases mem_insert.mp hx with hx | hx
        · exact absurd hx xy
        · exact absurd a.symm (nicht_ring dr vW hU hx)
      · exact hy
  have dop := card_mul_le_card_mul (s := E) (t := U) (m := 2) (n := 1)
    (fun Q u => Sieht f t v u Q) (fun Q hQ => ?_) (fun u hu => ?_)
  · have : E.card = anz f (insert v (ring f t W v U)) t := rfl
    omega
  · obtain ⟨x, y, rfl, hx, hy, a⟩ := enden Q hQ
    obtain ⟨u, hu, xv, xW, ux⟩ := mem_ring.mp hx
    obtain ⟨w, hw, yv, yW, wy⟩ := mem_ring.mp hy
    have uw : u ≠ w := fun e => by
      subst e; exact dr u (mem_nb.mp (hU hu)).1 x xW y yW ux a wy
    rw [← card_pair uw]
    refine card_le_card fun z hz => ?_
    rcases mem_insert.mp hz with rfl | hz
    · exact mem_filter.mpr ⟨hu, x, by simp, xv, ux⟩
    · rw [mem_singleton.mp hz]
      exact mem_filter.mpr ⟨hw, y, by simp, yv, wy⟩
  · obtain ⟨uW, vu⟩ := mem_nb.mp (hU hu)
    -- an edge seen by `u` leads to another neighbour of `v`
    have bild (Q) (hQ : Q ∈ E) (se : Sieht f t v u Q) : ∃ p r a, Q = {p, r} ∧ p ≠ v ∧ r ≠ v ∧
        p ∈ W ∧ r ∈ W ∧ a ∈ W ∧ Adj f t v a ∧ u ≠ a ∧ Adj f t u p ∧ Adj f t a r ∧ Adj f t p r := by
      obtain ⟨x, y, rfl, hx, hy, a⟩ := enden Q hQ
      have haupt (x y) (hx : x ∈ X) (hy : y ∈ X) (a : Adj f t x y) (ux : Adj f t u x) :
          ∃ p r a, ({x, y} : Finset (Fin n)) = {p, r} ∧ p ≠ v ∧ r ≠ v ∧ p ∈ W ∧ r ∈ W ∧ a ∈ W ∧
            Adj f t v a ∧ u ≠ a ∧ Adj f t u p ∧ Adj f t a r ∧ Adj f t p r := by
        obtain ⟨w, hw, yv, yW, wy⟩ := mem_ring.mp hy
        obtain ⟨wW, vw⟩ := mem_nb.mp (hU hw)
        refine ⟨x, y, w, rfl, fun e => vX (e ▸ hx), yv, XW hx, yW, wW, vw, fun e => ?_, ux, wy, a⟩
        subst e; exact dr u uW x (XW hx) y yW ux a wy
      obtain ⟨z, hz, zv, uz⟩ := se
      rcases mem_insert.mp hz with rfl | hz
      · exact haupt _ _ hx hy a uz
      · rw [mem_singleton.mp hz] at uz
        rw [pair_comm]
        exact haupt _ _ hy hx a.symm uz
    refine card_le_one.mpr fun Q hQ Q' hQ' => ?_
    obtain ⟨hQ, se⟩ := mem_filter.mp hQ
    obtain ⟨hQ', se'⟩ := mem_filter.mp hQ'
    obtain ⟨p, r, a, rfl, pv, rv, pW, rW, aW, va, ua, up, ar, pr⟩ := bild Q hQ se
    obtain ⟨q, o, b, rfl, qv, ov, qW, oW, bW, vb, ub, uq, bo, qo⟩ := bild Q' hQ' se'
    by_contra ne
    by_cases pq : p = q
    · subst pq
      have ro : r ≠ o := fun e => ne (by rw [e])
      by_cases ab : a = b
      · subst ab
        exact vr p pW a aW r rW o oW (fun e => dr v vW u uW p pW vu up (e ▸ va)) ro pr ar qo bo
      · -- cycle v u p r a, further neighbours b of v and o of p
        exact d.fuenfkreis L vW uW pW rW aW bW oW vu up pr ar.symm va vb qo (Ne.symm ub)
          (Ne.symm ab) (fun e => dr v vW b bW u uW vb (e ▸ bo) vu) (Ne.symm ro) bo
    · by_cases ab : a = b
      · subst ab
        by_cases ro : r = o
        · subst ro
          exact vr u uW r rW p pW q qW (fun e => dr v vW a aW u uW va (e ▸ ar) vu) pq up pr.symm uq
            qo.symm
        · -- cycle u v a r p
          exact d.fuenfkreis L uW vW aW rW pW qW oW vu.symm va ar pr.symm up uq bo qv (Ne.symm pq)
            ov (Ne.symm ro) qo
      · obtain ⟨c, hc, hc'⟩ := exists_mem_notMem_of_card_lt_card (s := {u, a, b}) (t := nb f t W v)
          (lt_of_le_of_lt card_le_three vier)
        simp only [mem_insert, mem_singleton, not_or] at hc'
        obtain ⟨cW, vc⟩ := mem_nb.mp hc
        exact d.zweikreise L vW uW aW bW cW pW qW rW oW vu va vb vc up uq ar bo pr ua ub
          (Ne.symm hc'.1) ab (Ne.symm hc'.2.1) (Ne.symm hc'.2.2) pq pv qv rv ov qo

/-- **The star bound.** -/
theorem Drei.stern (d : Drei f t W) (L : Lok f t) (h : Hoch f t W s) {v : Fin n} (vW : v ∈ W)
    (vier : 4 ≤ (nb f t W v).card) {U : Finset (Fin n)} (hU : U ⊆ nb f t W v) :
    2 * (1 + ∑ u ∈ U, ((nb f t W u).card - 1)) ≤ 2*s + U.card := by
  have k := d.stern_kanten L vW vier hU
  have vX : v ∉ ring f t W v U := fun hv => (mem_ring.mp hv).choose_spec.2.1 rfl
  obtain ⟨I, hI, ind, le⟩ := ausduennen (f := f) (t := t) (insert v (ring f t W v U))
  rw [card_insert_of_notMem vX, card_ring (d.ohneVier L) vW hU] at le
  have Is := h I (hI.trans (insert_subset vW
    fun x hx => (mem_ring.mp hx).choose_spec.2.2.1)) ind
  omega

/-- The points around `v`: itself, `U` and what lies behind. -/
theorem card_umfeld (d : Drei f t W) (L : Lok f t) {v : Fin n} (vW : v ∈ W) {U : Finset (Fin n)}
    (hU : U ⊆ nb f t W v) : (insert v (U ∪ ring f t W v U)).card =
      1 + U.card + ∑ u ∈ U, ((nb f t W u).card - 1) := by
  have dr := d.ohneDrei L
  rw [card_insert_of_notMem, card_union_of_disjoint, card_ring (d.ohneVier L) vW hU]
  · omega
  · exact disjoint_left.mpr fun x hx hr => nicht_ring dr vW hU hr (mem_nb.mp (hU hx)).2
  · intro h
    rcases mem_union.mp h with h | h
    · exact (mem_nb.mp (hU h)).2.ne rfl
    · exact (mem_ring.mp h).choose_spec.2.1 rfl

/-- What is left after deleting an independent set `A` and its surroundings. -/
theorem Hoch.rest (h : Hoch f t W s) {A B : Finset (Fin n)} (AW : A ⊆ W) (BW : B ⊆ W)
    (uA : Unab f t A) (dis : Disjoint A B) (no : ∀ a ∈ A, ∀ b ∈ B, ¬ Adj f t a b) :
    Hoch f t B (s - A.card) := by
  intro I hI ind
  have := h (A ∪ I) (union_subset AW (hI.trans BW)) (fun x hx y hy a => by
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact uA x hx y hy a
    · exact no x hx y (hI hy) a
    · exact no y hy x (hI hx) a.symm
    · exact ind x hx y hy a)
  rw [card_union_of_disjoint (disjoint_of_subset_right hI dis)] at this
  omega

theorem rest_kanten {v : Fin n} {U : Finset (Fin n)} (a) (ha : a ∈ U) (b)
    (hb : b ∈ W \ insert v (U ∪ ring f t W v U)) : ¬ Adj f t a b := by
  intro ab
  obtain ⟨bW, no⟩ := mem_sdiff.mp hb
  refine no ?_
  by_cases bv : b = v
  · exact bv ▸ mem_insert_self _ _
  · exact mem_insert_of_mem (mem_union_right _ (mem_ring.mpr ⟨a, ha, bv, bW, ab⟩))

end Kern.Dritt
