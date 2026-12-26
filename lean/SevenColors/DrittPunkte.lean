/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.DrittStern
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! # `Hoch W s` and `s ≤ 8` give at most `3s` points -/

open Finset
namespace Kern.Dritt
open Neuner (anz)

variable {n : ℕ} {f : Finset (Fin n) → Option (Fin 3)} {t : Fin 3}
variable {W : Finset (Fin n)} {s : ℕ}

/-- There is no cubic graph of this kind with twelve points and independence number four. -/
theorem Drei.zwoelf (d : Drei f t W) (L : Lok f t) (h : Hoch f t W 4)
    (deg : ∀ v ∈ W, (nb f t W v).card = 3) (zw : W.card = 12) : False := by
  classical
  have dr := d.ohneDrei L
  have vr := d.ohneVier L
  obtain ⟨v, vW⟩ : W.Nonempty := card_pos.mp (by omega)
  let U := nb f t W v
  let X := ring f t W v U
  let Z := W \ insert v (U ∪ X)
  have UU : U ⊆ nb f t W v := Subset.rfl
  have cU : U.card = 3 := deg v vW
  have UW : U ⊆ W := filter_subset _ _
  have XW : X ⊆ W := fun x hx => (mem_ring.mp hx).choose_spec.2.2.1
  have cX : X.card = 6 := by
    rw [show X.card = _ from card_ring vr vW UU,
      sum_congr rfl fun u hu => by rw [deg u (UW hu)], sum_const, cU]; rfl
  have um : insert v (U ∪ X) ⊆ W := insert_subset vW (union_subset UW XW)
  have cZ : Z.card = 2 := by
    have a : (insert v (U ∪ X)).card = 1 + 3 + 6 := by
      rw [show (insert v (U ∪ X)).card = _ from card_umfeld d L vW UU, cU, ← cX,
        show X.card = _ from card_ring vr vW UU]
    have b := card_sdiff_add_card_eq_card um
    have c : Z.card = (W \ insert v (U ∪ X)).card := rfl
    omega
  obtain ⟨z, z', zz, hZ⟩ := card_eq_two.mp cZ
  have hz : z ∈ Z := hZ ▸ mem_insert_self _ _
  have hz' : z' ∈ Z := hZ ▸ mem_insert_of_mem (mem_singleton_self _)
  have zW := (mem_sdiff.mp hz).1
  have zW' := (mem_sdiff.mp hz').1
  have UZ : Disjoint U Z := disjoint_left.mpr fun x hx hx' =>
    (mem_sdiff.mp hx').2 (mem_insert_of_mem (mem_union_left _ hx))
  have uU : Unab f t U := dr.nachbarn vW
  by_cases a : Adj f t z z'
  · -- few edges behind the neighbours
    let D := (X ×ˢ X).filter fun p => Adj f t p.1 p.2
    have cD : D.card = ∑ x ∈ X, (nb f t X x).card := by
      rw [card_filter, sum_product]
      exact sum_congr rfl fun x _ => (card_filter _ _).symm
    have oben : D.card ≤ 6 := by
      have vor (x) (hx : x ∈ X) := mem_ring.mp hx
      choose! g hg xv xW gx using vor
      have : (U.offDiag).card = 6 := by rw [offDiag_card, cU]
      rw [← this]
      refine card_le_card_of_injOn (fun p => (g p.1, g p.2)) (fun p hp => ?_)
        fun p hp q hq e => ?_
      · obtain ⟨hp, a⟩ := mem_filter.mp hp
        obtain ⟨h1, h2⟩ := mem_product.mp hp
        exact mem_offDiag.mpr ⟨hg _ h1, hg _ h2, fun e => dr _ (UW (hg _ h1)) _ (xW _ h1) _
          (xW _ h2) (gx _ h1) a
          ((show g p.1 = g p.2 from e) ▸ gx _ h2)⟩
      · obtain ⟨hp, a⟩ := mem_filter.mp hp
        obtain ⟨hq, b⟩ := mem_filter.mp hq
        obtain ⟨p, r⟩ := p
        obtain ⟨q, o⟩ := q
        obtain ⟨h1, h2⟩ := mem_product.mp hp
        obtain ⟨h3, h4⟩ := mem_product.mp hq
        obtain ⟨e1, e2⟩ := Prod.mk.inj e
        dsimp only at a b h1 h2 h3 h4 e1 e2
        have uW := UW (hg _ h1)
        have wW := UW (hg _ h2)
        have up := gx _ h1
        have uq := e1 ▸ gx _ h3
        have wr := gx _ h2
        have wo := e2 ▸ gx _ h4
        have vu := (mem_nb.mp (hg _ h1)).2
        have vw := (mem_nb.mp (hg _ h2)).2
        have uw : g p ≠ g r := fun e =>
          dr _ uW _ (xW _ h1) _ (xW _ h2) up a (e ▸ wr)
        by_cases pq : p = q
        · subst pq
          by_cases ro : r = o
          · rw [ro]
          · exact absurd wo (vr p (xW _ h1) _ wW r (xW _ h2) o (xW _ h4)
              (fun e => dr v vW _ uW _ (xW _ h1) vu up (e ▸ vw)) ro a wr b)
        · by_cases ro : r = o
          · subst ro
            exact absurd b.symm (vr _ uW r (xW _ h2) p (xW _ h1) q (xW _ h3)
              (fun e => dr v vW _ wW _ (xW _ h2) vw wr (e ▸ vu)) pq up a.symm uq)
          · exact absurd b (d.fuenfkreis L uW vW wW (xW _ h2) (xW _ h1) (xW _ h3) (xW _ h4)
              vu.symm vw wr a.symm up uq wo (xv _ h3) (Ne.symm pq) (xv _ h4) (Ne.symm ro))
    -- but the degrees ask for eight
    have dop := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := X) (t := Z) (Adj f t)
    have zu : ∑ b ∈ Z, (bipartiteBelow (Adj f t) X b).card ≤ 4 := by
      rw [hZ, sum_pair zz]
      have k {y y' : Fin n} (yW : y ∈ W) (hy' : y' ∈ Z) (a : Adj f t y y') :
          (bipartiteBelow (Adj f t) X y).card ≤ 2 := by
        have : bipartiteBelow (Adj f t) X y ⊆ (nb f t W y).erase y' := fun x hx => by
          obtain ⟨xX, xy⟩ := mem_filter.mp hx
          refine mem_erase.mpr ⟨fun e => ?_, mem_nb.mpr ⟨XW xX, xy.symm⟩⟩
          subst e
          exact (mem_sdiff.mp hy').2 (mem_insert_of_mem (mem_union_right _ xX))
        have := card_le_card this
        rw [card_erase_of_mem (mem_nb.mpr ⟨(mem_sdiff.mp hy').1, a⟩), deg y yW] at this
        exact this
      have := k zW hz' a
      have := k zW' hz a.symm
      omega
    have unten : ∀ x ∈ X, 2 ≤ (nb f t X x).card + (bipartiteAbove (Adj f t) Z x).card := by
      intro x hx
      obtain ⟨u, hu, xv, xW, ux⟩ := mem_ring.mp hx
      have sub : nb f t W x ⊆ insert u (nb f t X x ∪ bipartiteAbove (Adj f t) Z x) := by
        intro y hy
        obtain ⟨yW, xy⟩ := mem_nb.mp hy
        by_cases yu : y = u
        · exact yu ▸ mem_insert_self _ _
        refine mem_insert_of_mem ?_
        by_cases yX : y ∈ X
        · exact mem_union_left _ (mem_nb.mpr ⟨yX, xy⟩)
        · refine mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨yW, fun hh => ?_⟩, xy⟩)
          rcases mem_insert.mp hh with rfl | hh
          · exact nicht_ring dr vW UU hx xy.symm
          rcases mem_union.mp hh with hh | hh
          · obtain ⟨-, vy⟩ := mem_nb.mp hh
            obtain ⟨uW, vu⟩ := mem_nb.mp hu
            exact vr y yW u uW x xW v vW yu xv xy.symm ux vy.symm vu.symm
          · exact yX hh
      have a := card_le_card sub
      have b := card_insert_le u (nb f t X x ∪ bipartiteAbove (Adj f t) Z x)
      have c := card_union_le (nb f t X x) (bipartiteAbove (Adj f t) Z x)
      rw [deg x xW] at a
      omega
    have su := card_nsmul_le_sum X _ 2 unten
    rw [sum_add_distrib, cX, smul_eq_mul] at su
    omega
  · have ind : Unab f t (U ∪ Z) := by
      have uZ : Unab f t Z := by
        intro x hx y hy b
        rw [hZ] at hx hy
        rcases mem_insert.mp hx with hx | hx <;> rcases mem_insert.mp hy with hy | hy
        · exact b.ne (hx.trans hy.symm)
        · rw [hx, mem_singleton.mp hy] at b; exact a b
        · rw [hy, mem_singleton.mp hx] at b; exact a b.symm
        · exact b.ne ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)
      intro x hx y hy b
      rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
      · exact uU x hx y hy b
      · exact rest_kanten x hx y hy b
      · exact rest_kanten y hy x hx b.symm
      · exact uZ x hx y hy b
    have := h _ (union_subset UW sdiff_subset) ind
    rw [card_union_of_disjoint UZ, cU, cZ] at this
    omega

/-- Fifteen cubic points: the sum of the degrees is odd. -/
theorem gerade : Even (∑ v ∈ W, (nb f t W v).card) := by
  classical
  let G : SimpleGraph W := ⟨fun x y => Adj f t x y, ⟨fun _ _ h => h.symm⟩, ⟨fun x h => h.ne rfl⟩⟩
  have : ∑ v ∈ W, (nb f t W v).card = ∑ v : W, G.degree v := by
    rw [← sum_attach]
    refine sum_congr rfl fun v _ => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    symm
    refine card_bij (fun x _ => x.1) (fun x hx => ?_) (fun _ _ _ _ => Subtype.ext) fun x hx => ?_
    · exact mem_nb.mpr ⟨x.2, (SimpleGraph.mem_neighborFinset _ _ _).mp hx⟩
    · obtain ⟨xW, a⟩ := mem_nb.mp hx
      exact ⟨⟨x, xW⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr a, rfl⟩
  rw [this, G.sum_degrees_eq_twice_card_edges]
  exact even_two_mul _

/-- Without triangles and four-cycles one point less, up to independence number five. -/
theorem ohne_beides (L : Lok f t) : ∀ (s : ℕ) (W : Finset (Fin n)), OhneDrei f t W →
    OhneVier f t W → Hoch f t W s → 1 ≤ s → s ≤ 5 → W.card + 1 ≤ 3*s := by
  classical
  intro s
  induction s with
  | zero => intro _ _ _ _ h; omega
  | succ s ih =>
    intro W dr vr h _ le
    by_cases d : Drei f t W
    · have deg (v) (hv : v ∈ W) : (nb f t W v).card = 3 := by
        refine le_antisymm ?_ (d v hv)
        by_contra g
        have st := d.stern L h hv (by omega) Subset.rfl
        have := card_nsmul_le_sum (nb f t W v) (fun u => (nb f t W u).card - 1) 2
          fun u hu => by have := d u (mem_nb.mp hu).1; omega
        rw [smul_eq_mul] at this
        omega
      have k := kubisch dr (fun v hv => (deg v hv).le) h
      by_contra g
      have voll : W.card = 3*(s+1) := by omega
      obtain ⟨v, vW⟩ : W.Nonempty := card_pos.mp (by omega)
      have um := card_umfeld d L vW (Subset.rfl (s := nb f t W v))
      rw [sum_congr rfl fun u hu => by rw [deg u (mem_nb.mp hu).1], sum_const, deg v vW] at um
      have := card_le_card (insert_subset vW (union_subset (filter_subset (Adj f t v) W)
        fun x hx => (mem_ring.mp hx).choose_spec.2.2.1) :
          insert v (nb f t W v ∪ ring f t W v (nb f t W v)) ⊆ W)
      rw [um] at this
      simp only [smul_eq_mul] at this
      have : s = 3 ∨ s = 4 := by omega
      rcases this with rfl | rfl
      · exact d.zwoelf L h deg voll
      · have := gerade (f := f) (t := t) (W := W)
        rw [sum_congr rfl deg, sum_const, voll] at this
        exact absurd this (by decide)
    · simp only [Drei, not_forall] at d
      obtain ⟨v, vW, hv⟩ := d
      have c := card_weg (f := f) (t := t) (W := W) (v := v)
      have kl := h _ (filter_subset _ _) (dr.nachbarn vW)
      have kl : (nb f t W v).card ≤ s + 1 := kl
      have hw := h.weg vW
      have sub : W \ insert v (nb f t W v) ⊆ W := sdiff_subset
      rcases Nat.eq_zero_or_pos s with rfl | pos
      · have : (W \ insert v (nb f t W v)).card = 0 := by
          by_contra q
          obtain ⟨x, hx⟩ := card_pos.mp (Nat.pos_of_ne_zero q)
          have := hw {x} (singleton_subset_iff.mpr hx) fun a ha b hb e =>
            e.ne ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)
          simp at this
        omega
      · have := ih _ (fun x hx y hy z hz => dr x (sub hx) y (sub hy) z (sub hz))
          (fun x hx y hy u hu v hv => vr x (sub hx) y (sub hy) u (sub hu) v (sub hv)) hw pos
          (by omega)
        omega

/-- With minimum degree three there is a point less than `3s+1`. -/
theorem Drei.punkte (d : Drei f t W) (L : Lok f t) (h : Hoch f t W s) (le : s ≤ 8) :
    W.card ≤ 3*s := by
  classical
  have dr := d.ohneDrei L
  have vr := d.ohneVier L
  by_cases deg : ∀ v ∈ W, (nb f t W v).card ≤ 3
  · exact kubisch dr deg h
  simp only [not_forall] at deg
  obtain ⟨v, vW, hv⟩ := deg
  obtain ⟨V, hV, cV⟩ := exists_subset_card_eq (show 4 ≤ (nb f t W v).card by omega)
  have st := d.stern L h vW (by omega) hV
  let K := V.filter fun u => (nb f t W u).card ≤ 3
  have zwei (u) (hu : u ∈ V) : 2 + (if (nb f t W u).card ≤ 3 then 0 else 1) ≤
      (nb f t W u).card - 1 := by
    have := d u (mem_nb.mp (hV hu)).1
    split_ifs <;> omega
  have su := sum_le_sum zwei
  rw [sum_add_distrib, sum_const, cV, smul_eq_mul] at su
  have cK : K.card + ∑ u ∈ V, (if (nb f t W u).card ≤ 3 then 0 else 1) = 4 := by
    rw [show K.card = _ from card_filter _ _, ← sum_add_distrib, ← cV, card_eq_sum_ones]
    exact sum_congr rfl fun u _ => by split_ifs <;> rfl
  obtain ⟨U, hU, cU⟩ := exists_subset_card_eq (show 3 ≤ K.card by omega)
  have UV : U ⊆ nb f t W v := (hU.trans (filter_subset _ _)).trans hV
  have um := card_umfeld d L vW UV
  rw [sum_congr rfl fun u hu => by rw [show (nb f t W u).card = 3 from le_antisymm
    (mem_filter.mp (hU hu)).2 (d u (mem_nb.mp (UV hu)).1)], sum_const, cU] at um
  simp only [smul_eq_mul] at um
  let B := W \ insert v (U ∪ ring f t W v U)
  have BW : B ⊆ W := sdiff_subset
  have cB := card_le_card_sdiff_add_card (t := insert v (U ∪ ring f t W v U)) (s := W)
  have hB : Hoch f t B (s - U.card) := h.rest (UV.trans (filter_subset _ _)) BW
    (fun x hx y hy => dr.nachbarn vW x (UV hx) y (UV hy))
    (disjoint_left.mpr fun x hx hx' => (mem_sdiff.mp hx').2 (mem_insert_of_mem
      (mem_union_left _ hx))) rest_kanten
  have := ohne_beides L (s - U.card) B
    (fun x hx y hy z hz => dr x (BW hx) y (BW hy) z (BW hz))
    (fun x hx y hy u hu v hv => vr x (BW hx) y (BW hy) u (BW hu) v (BW hv)) hB
    (by omega) (by omega)
  have eB : B.card = (W \ insert v (U ∪ ring f t W v U)).card := rfl
  omega

/-- **At most `3s` points.** -/
theorem punkte (L : Lok f t) : ∀ (s : ℕ) (W : Finset (Fin n)), Hoch f t W s → s ≤ 8 →
    W.card ≤ 3*s := by
  intro s
  induction s with
  | zero =>
    intro W h _
    by_contra q
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < W.card by omega)
    have := h {x} (singleton_subset_iff.mpr hx) fun a ha b hb e =>
      e.ne ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)
    simp at this
  | succ s ih =>
    intro W h le
    by_cases d : Drei f t W
    · exact d.punkte L h le
    · simp only [Drei, not_forall] at d
      obtain ⟨v, vW, hv⟩ := d
      have := ih _ (h.weg vW) (by omega)
      have := card_weg (f := f) (t := t) (W := W) (v := v)
      omega

end Kern.Dritt
