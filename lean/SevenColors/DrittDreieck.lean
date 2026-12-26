/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.DrittGleich

/-! # Exactly `3s` points split into triangles -/

open Finset
namespace Kern.Dritt
open Neuner (anz)

variable {n : ℕ} {f : Finset (Fin n) → Option (Fin 3)} {t : Fin 3}
variable {W : Finset (Fin n)} {s : ℕ}

theorem summe_nb (X : Finset (Fin n)) : ∑ x ∈ X, (nb f t X x).card = 2 * anz f X t := by
  classical
  induction X using Finset.induction_on with
  | empty => simp [Neuner.anz]
  | insert v X hv ih =>
    have a : nb f t (insert v X) v = nb f t X v := by
      ext y; simp only [mem_nb, mem_insert]
      exact ⟨fun ⟨h, a⟩ => ⟨h.resolve_left a.ne.symm, a⟩, fun ⟨h, a⟩ => ⟨.inr h, a⟩⟩
    have b (x) (hx : x ∈ X) : (nb f t (insert v X) x).card = (nb f t X x).card +
        if Adj f t v x then 1 else 0 := by
      by_cases c : Adj f t v x
      · have : nb f t (insert v X) x = insert v (nb f t X x) := by
          ext y; simp only [mem_nb, mem_insert]
          refine ⟨fun ⟨h, a⟩ => h.imp id fun h => ⟨h, a⟩, ?_⟩
          rintro (rfl | ⟨h, a⟩)
          · exact ⟨.inl rfl, c.symm⟩
          · exact ⟨.inr h, a⟩
        rw [this, card_insert_of_notMem fun h => hv (mem_nb.mp h).1, ite_eq_left c]
      · have : nb f t (insert v X) x = nb f t X x := by
          ext y; simp only [mem_nb, mem_insert]
          refine ⟨fun ⟨h, a⟩ => ⟨h.resolve_left fun e => c (e ▸ a.symm), a⟩, fun ⟨h, a⟩ => ⟨.inr h, a⟩⟩
        rw [this, ite_eq_right c]; rfl
    rw [sum_insert hv, a, sum_congr rfl b, sum_add_distrib, ih, anz_dazu hv,
      show (nb f t X v).card = _ from card_filter _ _]
    omega

/-! ### Small remainders -/

/-- Five points with independence number two: two points are joined or have a common neighbour. -/
theorem fuenf_nah (dr : OhneDrei f t W) (h : Hoch f t W 2) (five : W.card = 5) {x y : Fin n}
    (hx : x ∈ W) (hy : y ∈ W) (xy : x ≠ y) (no : ¬ Adj f t x y) :
    ∃ z ∈ W, Adj f t x z ∧ Adj f t y z := by
  classical
  by_contra q
  push Not at q
  let Z := W \ {x, y}
  have cZ : Z.card = 3 := by
    rw [card_sdiff_of_subset (insert_subset hx (singleton_subset_iff.mpr hy)), five, card_pair xy]
  have hZ {z} (hz : z ∈ Z) : z ∈ W ∧ z ≠ x ∧ z ≠ y := by
    have := mem_sdiff.mp hz
    simpa only [mem_insert, mem_singleton, not_or] using this
  -- every further point meets one of them
  have eins (z) (hz : z ∈ Z) : Adj f t x z ∨ Adj f t y z := by
    by_contra c
    push Not at c
    obtain ⟨zW, zx, zy⟩ := hZ hz
    have := h {x, y, z} (by
      intro a ha; simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> assumption) (by
      intro a ha b hb e
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        first | exact e.ne rfl | exact no e | exact no e.symm | exact c.1 e | exact c.2 e |
          exact c.1 e.symm | exact c.2 e.symm)
    rw [card_eq_three.mpr ⟨x, y, z, xy, zx.symm, zy.symm, rfl⟩] at this
    omega
  -- two of them meet the same one
  have zwei {x y : Fin n} (hx : x ∈ W) (hy : y ∈ W) (no : ¬ Adj f t x y) (xy : x ≠ y)
      (hZ : ∀ z ∈ Z, z ∈ W ∧ z ≠ y) (q : ∀ z ∈ W, Adj f t x z → ¬ Adj f t y z) :
      ((Z.filter fun z => Adj f t x z)).card ≤ 1 := by
    by_contra c
    obtain ⟨a, ha, b, hb, ab⟩ := one_lt_card.mp (not_le.mp c)
    obtain ⟨ha, xa⟩ := mem_filter.mp ha
    obtain ⟨hb, xb⟩ := mem_filter.mp hb
    have k1 := dr x hx a (hZ a ha).1 b (hZ b hb).1 xa
    have k1 : ¬ Adj f t a b := fun e => k1 e xb
    have k2 := q a (hZ a ha).1 xa
    have k3 := q b (hZ b hb).1 xb
    have := h {y, a, b} (by
      intro c hc; simp only [mem_insert, mem_singleton] at hc
      rcases hc with rfl | rfl | rfl
      · exact hy
      · exact (hZ _ ha).1
      · exact (hZ _ hb).1) (by
      intro c hc d hd e
      simp only [mem_insert, mem_singleton] at hc hd
      rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;>
        first | exact e.ne rfl | exact k1 e | exact k1 e.symm | exact k2 e | exact k3 e |
          exact k2 e.symm | exact k3 e.symm)
    rw [card_eq_three.mpr ⟨y, a, b, (hZ a ha).2.symm, (hZ b hb).2.symm, ab, rfl⟩] at this
    omega
  have a := zwei hx hy no xy (fun z hz => ⟨(hZ hz).1, (hZ hz).2.2⟩) q
  have b := zwei hy hx (fun e => no e.symm) xy.symm (fun z hz => ⟨(hZ hz).1, (hZ hz).2.1⟩)
    fun z hz e1 e2 => q z hz e2 e1
  have : Z ⊆ (Z.filter fun z => Adj f t x z) ∪ Z.filter fun z => Adj f t y z := fun z hz =>
    (eins z hz).elim (fun e => mem_union_left _ (mem_filter.mpr ⟨hz, e⟩))
      fun e => mem_union_right _ (mem_filter.mpr ⟨hz, e⟩)
  have := (card_le_card this).trans (card_union_le _ _)
  omega

theorem teilgraph {V : Finset (Fin n)} (VW : V ⊆ W) (dr : OhneDrei f t W) (vr : OhneVier f t W) :
    OhneDrei f t V ∧ OhneVier f t V :=
  ⟨fun x hx y hy z hz => dr x (VW hx) y (VW hy) z (VW hz),
    fun x hx y hy u hu v hv => vr x (VW hx) y (VW hy) u (VW hu) v (VW hv)⟩

/-- Eight points and independence number three. -/
theorem rest_drei (L : Lok f t) (dr : OhneDrei f t W) (vr : OhneVier f t W) (h : Hoch f t W 3) :
    W.card ≤ 7 := by
  classical
  by_contra gross
  have acht := ohne_beides L 3 W dr vr h (by omega) (by omega)
  obtain ⟨v, vW, hv⟩ : ∃ v ∈ W, (nb f t W v).card ≤ 2 := by
    by_contra c
    push Not at c
    have d : Drei f t W := fun v hv => c v hv
    obtain ⟨v, vW⟩ : W.Nonempty := card_pos.mp (by omega)
    have := h _ (filter_subset _ _) (dr.nachbarn vW)
    have um := card_umfeld d L vW (Subset.rfl (s := nb f t W v))
    have k := card_nsmul_le_sum (nb f t W v) (fun u => (nb f t W u).card - 1) 2
      fun u hu => by have := d u (mem_nb.mp hu).1; omega
    have := d v vW
    have := card_le_card (insert_subset vW (union_subset (filter_subset (Adj f t v) W)
      fun x hx => (mem_ring.mp hx).choose_spec.2.2.1) :
        insert v (nb f t W v ∪ ring f t W v (nb f t W v)) ⊆ W)
    rw [smul_eq_mul] at k
    omega
  let V := W \ insert v (nb f t W v)
  have VW : V ⊆ W := sdiff_subset
  have cV : W.card ≤ V.card + (nb f t W v).card + 1 := card_weg
  have hV : Hoch f t V 2 := h.weg vW
  obtain ⟨drV, vrV⟩ := teilgraph VW dr vr
  have five := ohne_beides L 2 V drV vrV hV (by omega) (by omega)
  obtain ⟨a, b, ab, e⟩ := card_eq_two.mp (show (nb f t W v).card = 2 by omega)
  obtain ⟨aW, va⟩ := mem_nb.mp (show a ∈ nb f t W v by rw [e]; simp)
  obtain ⟨bW, vb⟩ := mem_nb.mp (show b ∈ nb f t W v by rw [e]; simp)
  have nab : ¬ Adj f t a b := fun c => dr v vW a aW b bW va c vb
  have nV {a} (ha : a ∈ nb f t W v) : a ∉ V := fun h => (mem_sdiff.mp h).2 (mem_insert_of_mem ha)
  have aV := nV (mem_nb.mpr ⟨aW, va⟩)
  have bV := nV (mem_nb.mpr ⟨bW, vb⟩)
  -- each of `a`, `b` meets at most one point of `V`
  have eins {a} (aW : a ∈ W) (aV : a ∉ V) : (nb f t V a).card ≤ 1 := by
    refine card_le_one.mpr fun x hx y hy => ?_
    obtain ⟨xV, ax⟩ := mem_nb.mp hx
    obtain ⟨yV, ay⟩ := mem_nb.mp hy
    by_contra xy
    by_cases c : Adj f t x y
    · exact dr a aW x (VW xV) y (VW yV) ax c ay
    · obtain ⟨z, zV, xz, yz⟩ := fuenf_nah drV hV (by omega) xV yV xy c
      exact vr x (VW xV) y (VW yV) a aW z (VW zV) xy (fun e => aV (e ▸ zV)) ax.symm ay.symm xz yz
  have ea := eins aW aV
  have eb := eins bW bV
  let F := V \ (nb f t V a ∪ nb f t V b)
  have cF : 1 < (F.erase v).card ∨ 3 ≤ F.card := by
    have := card_le_card_sdiff_add_card (t := nb f t V a ∪ nb f t V b) (s := V)
    have := card_union_le (nb f t V a) (nb f t V b)
    have : F.card = (V \ (nb f t V a ∪ nb f t V b)).card := rfl
    omega
  have cF : 3 ≤ F.card := by
    rcases cF with c | c
    · have := card_le_card_sdiff_add_card (t := nb f t V a ∪ nb f t V b) (s := V)
      have := card_union_le (nb f t V a) (nb f t V b)
      have : F.card = (V \ (nb f t V a ∪ nb f t V b)).card := rfl
      omega
    · exact c
  have FV : F ⊆ V := sdiff_subset
  -- two of the free points are not joined
  obtain ⟨x, hx, y, hy, xy, no⟩ : ∃ x ∈ F, ∃ y ∈ F, x ≠ y ∧ ¬ Adj f t x y := by
    obtain ⟨x, hx, y, hy, z, hz, xy, xz, yz⟩ := two_lt_card.mp cF
    by_contra c
    push Not at c
    exact dr x (VW (FV hx)) y (VW (FV hy)) z (VW (FV hz)) (c x hx y hy xy) (c y hy z hz yz)
      (c x hx z hz xz)
  have fr {x} (hx : x ∈ F) : ¬ Adj f t a x ∧ ¬ Adj f t b x := by
    obtain ⟨xV, no⟩ := mem_sdiff.mp hx
    rw [mem_union, not_or, mem_nb, mem_nb] at no
    exact ⟨fun e => no.1 ⟨xV, e⟩, fun e => no.2 ⟨xV, e⟩⟩
  have := h {a, b, x, y} (by
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact aW
    · exact bW
    · exact VW (FV hx)
    · exact VW (FV hy)) (by
    intro c hc d hd kk
    simp only [mem_insert, mem_singleton] at hc hd
    rcases hc with rfl | rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl | rfl <;>
      first | exact kk.ne rfl | exact nab kk | exact nab kk.symm | exact no kk | exact no kk.symm |
        exact (fr hx).1 kk | exact (fr hx).2 kk | exact (fr hy).1 kk | exact (fr hy).2 kk |
        exact (fr hx).1 kk.symm | exact (fr hx).2 kk.symm | exact (fr hy).1 kk.symm |
        exact (fr hy).2 kk.symm)
  rw [card_insert_of_notMem, card_insert_of_notMem, card_pair xy] at this
  · omega
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun e => bV (e ▸ FV hx), fun e => bV (e ▸ FV hy)⟩
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨ab, fun e => aV (e ▸ FV hx), fun e => aV (e ▸ FV hy)⟩

/-- Up to independence number five, minimum degree three means cubic. -/
theorem Drei.drei_genau (d : Drei f t W) (L : Lok f t) (h : Hoch f t W s) (le : s ≤ 6) {v : Fin n}
    (vW : v ∈ W) : (nb f t W v).card = 3 := by
  refine le_antisymm ?_ (d v vW)
  by_contra g
  have st := d.stern L h vW (by omega) Subset.rfl
  have := card_nsmul_le_sum (nb f t W v) (fun u => (nb f t W u).card - 1) 2
    fun u hu => by have := d u (mem_nb.mp hu).1; omega
  rw [smul_eq_mul] at this
  omega

/-- Eleven points and independence number four. -/
theorem rest_vier (L : Lok f t) (dr : OhneDrei f t W) (vr : OhneVier f t W) (h : Hoch f t W 4) :
    W.card ≤ 10 := by
  have elf := ohne_beides L 4 W dr vr h (by omega) (by omega)
  by_contra gross
  by_cases d : Drei f t W
  · have := gerade (f := f) (t := t) (W := W)
    rw [sum_congr rfl fun v hv => d.drei_genau L h (by omega) hv, sum_const,
      show W.card = 11 by omega] at this
    exact absurd this (by decide)
  · simp only [Drei, not_forall] at d
    obtain ⟨v, vW, hv⟩ := d
    obtain ⟨a, b⟩ := teilgraph (sdiff_subset (s := W) (t := insert v (nb f t W v))) dr vr
    have := rest_drei L a b (h.weg vW)
    have := card_weg (f := f) (t := t) (W := W) (v := v)
    omega

/-- Fourteen points and independence number five form a cubic graph. -/
theorem rest_fuenf (L : Lok f t) (dr : OhneDrei f t W) (vr : OhneVier f t W) (h : Hoch f t W 5)
    (gross : 14 ≤ W.card) : W.card = 14 ∧ ∀ v ∈ W, (nb f t W v).card = 3 := by
  have := ohne_beides L 5 W dr vr h (by omega) (by omega)
  refine ⟨by omega, fun v vW => ?_⟩
  by_cases d : Drei f t W
  · exact d.drei_genau L h (by omega) vW
  · simp only [Drei, not_forall] at d
    obtain ⟨v, vW, hv⟩ := d
    obtain ⟨a, b⟩ := teilgraph (sdiff_subset (s := W) (t := insert v (nb f t W v))) dr vr
    have := rest_vier L a b (h.weg vW)
    have := card_weg (f := f) (t := t) (W := W) (v := v)
    omega

/-! ### Degree four -/

/-- Deleting cubic neighbours of `v` with their surroundings. -/
theorem Drei.loesche (d : Drei f t W) (L : Lok f t) (h : Hoch f t W s) {v : Fin n} (vW : v ∈ W)
    {U : Finset (Fin n)} (hU : U ⊆ nb f t W v) (k : ∀ u ∈ U, (nb f t W u).card = 3) :
    Hoch f t (W \ insert v (U ∪ ring f t W v U)) (s - U.card) ∧
      W.card = (W \ insert v (U ∪ ring f t W v U)).card + 1 + 3 * U.card := by
  have dr := d.ohneDrei L
  refine ⟨h.rest (hU.trans (filter_subset _ _)) sdiff_subset
    (fun x hx y hy => dr.nachbarn vW x (hU hx) y (hU hy))
    (disjoint_left.mpr fun x hx hx' => (mem_sdiff.mp hx').2 (mem_insert_of_mem
      (mem_union_left _ hx))) rest_kanten, ?_⟩
  have sub : insert v (U ∪ ring f t W v U) ⊆ W := insert_subset vW (union_subset
    (hU.trans (filter_subset _ _)) fun x hx => (mem_ring.mp hx).choose_spec.2.2.1)
  have a := card_sdiff_add_card_eq_card sub
  rw [card_umfeld d L vW hU, sum_congr rfl fun u hu => by rw [k u hu], sum_const, smul_eq_mul] at a
  omega

/-- **Strict bound at minimum degree three.** -/
theorem Drei.strikt (d : Drei f t W) (L : Lok f t) (h : Hoch f t W s) (le : s ≤ 8)
    (ne : W.Nonempty) : W.card < 3*s := by
  classical
  have dr := d.ohneDrei L
  have vr := d.ohneVier L
  by_contra gross
  by_cases deg : ∀ v ∈ W, (nb f t W v).card ≤ 3
  · exact gross (kubisch_strikt dr vr (fun v hv => le_antisymm (deg v hv) (d v hv)) h ne)
  -- sums over four neighbours
  have zwei (u) (hu : u ∈ W) : 2 + (if (nb f t W u).card ≤ 3 then 0 else 1) ≤
      (nb f t W u).card - 1 := by
    have := d u hu
    split_ifs <;> omega
  -- a point of degree at least four has exactly one such neighbour, and `s = 8`
  have schwer (v) (vW : v ∈ W) (hv : 4 ≤ (nb f t W v).card) : s = 8 ∧ (nb f t W v).card = 4 ∧
      ((nb f t W v).filter fun u => ¬ (nb f t W u).card ≤ 3).card = 1 := by
    have st := d.stern L h vW hv Subset.rfl
    have su := sum_le_sum fun u (hu : u ∈ nb f t W v) => zwei u (mem_nb.mp hu).1
    rw [sum_add_distrib, sum_const, smul_eq_mul] at su
    have e : ((nb f t W v).filter fun u => ¬ (nb f t W u).card ≤ 3).card =
        ∑ u ∈ nb f t W v, if (nb f t W u).card ≤ 3 then 0 else 1 := by
      rw [card_filter]
      exact sum_congr rfl fun u _ => by split_ifs <;> rfl
    rw [← e] at su
    by_cases z : ((nb f t W v).filter fun u => ¬ (nb f t W u).card ≤ 3).card = 0
    · exfalso
      have k (u) (hu : u ∈ nb f t W v) : (nb f t W u).card = 3 := by
        refine le_antisymm ?_ (d u (mem_nb.mp hu).1)
        by_contra c
        exact notMem_empty u (card_eq_zero.mp z ▸ mem_filter.mpr ⟨hu, c⟩)
      obtain ⟨a, b⟩ := d.loesche L h vW Subset.rfl k
      obtain ⟨p, q⟩ := teilgraph (sdiff_subset (s := W)
        (t := insert v (nb f t W v ∪ ring f t W v (nb f t W v)))) dr vr
      have : (nb f t W v).card = 4 := by omega
      rw [this] at a b
      have : s = 7 ∨ s = 8 := by omega
      rcases this with rfl | rfl
      · have := rest_drei L p q a; omega
      · have := rest_vier L p q a; omega
    · omega
  simp only [not_forall] at deg
  obtain ⟨v, vW, hv⟩ := deg
  obtain ⟨rfl, v4, v1⟩ := schwer v vW (by omega)
  -- delete the three cubic neighbours
  let U := (nb f t W v).filter fun u => (nb f t W u).card ≤ 3
  have UN : U ⊆ nb f t W v := filter_subset _ _
  have cU : U.card = 3 := by
    have := card_filter_add_card_filter_not (s := nb f t W v) fun u => (nb f t W u).card ≤ 3
    have : U.card = ((nb f t W v).filter fun u => (nb f t W u).card ≤ 3).card := rfl
    omega
  have kU (u) (hu : u ∈ U) : (nb f t W u).card = 3 :=
    le_antisymm (mem_filter.mp hu).2 (d u (mem_nb.mp (UN hu)).1)
  obtain ⟨hB, cB⟩ := d.loesche L h vW UN kU
  let X := ring f t W v U
  let R := W \ insert v (U ∪ X)
  have RW : R ⊆ W := sdiff_subset
  rw [cU] at hB cB
  obtain ⟨p, q⟩ := teilgraph RW dr vr
  obtain ⟨c14, kub⟩ := rest_fuenf L p q hB (by
    show 14 ≤ (W \ insert v (U ∪ ring f t W v U)).card; omega)
  have cX : X.card = 6 := by
    rw [show X.card = _ from card_ring vr vW UN, sum_congr rfl fun u hu => by rw [kU u hu],
      sum_const, cU]; rfl
  -- at most one edge inside `X`
  have eX : anz f X t ≤ 1 := by
    have a := d.stern_kanten L vW (by omega) UN
    have b := Neuner.anz_mono (f := f) (subset_insert v X) t
    have : anz f (insert v X) t = anz f (insert v (ring f t W v U)) t := rfl
    omega
  -- so at least ten edges lead from `X` to the rest
  have jedes (x) (hx : x ∈ X) : 2 ≤ (nb f t X x).card + (nb f t R x).card := by
    obtain ⟨u, hu, xv, xW, ux⟩ := mem_ring.mp hx
    have sub : nb f t W x ⊆ insert u (nb f t X x ∪ nb f t R x) := by
      intro y hy
      obtain ⟨yW, xy⟩ := mem_nb.mp hy
      by_cases yu : y = u
      · exact yu ▸ mem_insert_self _ _
      refine mem_insert_of_mem ?_
      by_cases yX : y ∈ X
      · exact mem_union_left _ (mem_nb.mpr ⟨yX, xy⟩)
      · refine mem_union_right _ (mem_nb.mpr ⟨mem_sdiff.mpr ⟨yW, fun hh => ?_⟩, xy⟩)
        rcases mem_insert.mp hh with rfl | hh
        · exact nicht_ring dr vW UN hx xy.symm
        rcases mem_union.mp hh with hh | hh
        · obtain ⟨-, vy⟩ := mem_nb.mp (UN hh)
          obtain ⟨uW, vu⟩ := mem_nb.mp (UN hu)
          exact vr y yW u uW x xW v vW yu xv xy.symm ux vy.symm vu.symm
        · exact yX hh
    have a := card_le_card sub
    have b := card_insert_le u (nb f t X x ∪ nb f t R x)
    have c := card_union_le (nb f t X x) (nb f t R x)
    have := d x xW
    omega
  have su := card_nsmul_le_sum X _ 2 jedes
  rw [sum_add_distrib, summe_nb, cX, smul_eq_mul] at su
  -- they end in different points of degree four
  let Q := R.filter fun x => ¬ (nb f t W x).card ≤ 3
  have dop := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := X) (t := R) (Adj f t)
  have XR : Disjoint X R := disjoint_left.mpr fun x hx hr =>
    (mem_sdiff.mp hr).2 (mem_insert_of_mem (mem_union_right _ hx))
  have ziel : ∑ x ∈ R, (bipartiteBelow (Adj f t) X x).card ≤ Q.card := by
    rw [show Q.card = _ from card_filter _ _]
    refine sum_le_sum fun x hx => ?_
    have xW := RW hx
    have e : bipartiteBelow (Adj f t) X x = nb f t X x := by
      ext y; simp only [mem_filter, bipartiteBelow, mem_nb, adj_comm (x := y)]
    have sub : nb f t X x ∪ nb f t R x ⊆ nb f t W x := union_subset
      (nb_mono (fun y hy => (mem_ring.mp hy).choose_spec.2.2.1) x) (nb_mono RW x)
    have a := card_le_card sub
    rw [card_union_of_disjoint (show Disjoint (nb f t X x) (nb f t R x) from
      disjoint_filter_filter XR), kub x hx] at a
    rw [e]
    split_ifs with c
    · by_contra; omega
    · have := (schwer x xW (by omega)).2.1; omega
  have gleich : ∑ x ∈ X, (nb f t R x).card = ∑ x ∈ X, (bipartiteAbove (Adj f t) R x).card := rfl
  have zehn : 10 ≤ Q.card := by omega
  -- each of them has two cubic neighbours in the rest
  have dop2 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := Q) (t := R \ Q) (Adj f t)
  have QR : Q ⊆ R := filter_subset _ _
  have a1 := card_nsmul_le_sum Q (fun x => (bipartiteAbove (Adj f t) (R \ Q) x).card) 2
    fun x hx => by
      obtain ⟨xR, c⟩ := mem_filter.mp hx
      have one := (schwer x (RW xR) (by omega)).2.2
      have sub : nb f t R x ⊆ (bipartiteAbove (Adj f t) (R \ Q) x) ∪
          (nb f t W x).filter fun u => ¬ (nb f t W u).card ≤ 3 := fun y hy => by
        obtain ⟨yR, xy⟩ := mem_nb.mp hy
        by_cases yQ : y ∈ Q
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_nb.mpr ⟨RW yR, xy⟩, (mem_filter.mp yQ).2⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨yR, yQ⟩, xy⟩)
      have := (card_le_card sub).trans (card_union_le _ _)
      rw [kub x xR] at this
      omega
  have a2 := sum_le_card_nsmul (R \ Q) (fun y => (bipartiteBelow (Adj f t) Q y).card) 3
    fun y hy => by
      rw [← kub y (mem_sdiff.mp hy).1]
      exact card_le_card fun x hx => by
        obtain ⟨a, b⟩ := mem_filter.mp hx
        exact mem_nb.mpr ⟨QR a, b.symm⟩
  rw [smul_eq_mul, card_sdiff_of_subset QR, show R.card = 14 from c14] at a2
  rw [smul_eq_mul] at a1
  omega

/-! ### Triangles -/

def zertK5 : Bw :=
  .z 3 6 (.z 0 6 (.z 1 3 (.z 2 3 (.z 2 6 (.z 0 4 (.z 0 5 (.z 1 7 (.z 1 8 (.z 0 7 (.z 0 8 (.z 1 4
    (.z 1 5 (.z 2 4 (.z 2 5 (.z 2 7 (.z 2 8 (.z 3 7 (.z 3 8 (.z 4 6 (.z 5 6 (.s [95, 111, 207, 335,
    123, 459]) (.s [95, 207, 335, 119, 459, 125])) (.z 5 6 (.s [111, 207, 335, 119, 459, 125]) (.f
    121))) (.z 4 8 (.z 5 8 (.s [287, 303, 207, 399, 315, 317]) (.f 313)) (.f 313))) (.z 3 8 (.z 4 7
    (.z 5 7 (.s [159, 175, 335, 399, 187, 189]) (.f 185)) (.f 185)) (.f 457))) (.f 327)) (.f 199)) (.f
    47)) (.f 31)) (.f 47)) (.f 31)) (.f 327)) (.f 199)) (.f 327)) (.f 199)) (.f 47)) (.f 31)) (.f 79))
    (.f 31)) (.f 31)) (.f 79)) (.f 79)

def zertK6 : Bw :=
  .z 1 8 (.z 2 7 (.z 4 8 (.z 5 7 (.z 1 4 (.z 2 5 (.z 1 5 (.z 2 4 (.z 7 8 (.z 0 7 (.z 0 8 (.z 3 7
    (.z 3 8 (.z 0 4 (.z 0 5 (.s [183, 311, 407, 423, 441, 438]) (.f 47)) (.f 31)) (.f 271)) (.f 143))
    (.f 271)) (.f 143)) (.f 391)) (.f 31)) (.f 47)) (.f 47)) (.f 31)) (.f 185)) (.f 313)) (.f 143))
    (.f 271)

/-- Three triangles, one of them joined to both others at different points. -/
theorem wahrK5 : pruefe 9 zertK5 (maske
    [(0,1),(1,2),(0,2),(3,4),(4,5),(3,5),(6,7),(7,8),(6,8),(0,3),(1,6)]) 0 = true := by
  decide +kernel

/-- Two joined triangles whose other points are met by two neighbours of a ninth point. -/
theorem wahrK6 : pruefe 9 zertK6 (maske
    [(0,1),(1,2),(0,2),(3,4),(4,5),(3,5),(6,7),(6,8),(0,3),(1,7),(4,7),(2,8),(5,8)]) 0 = true := by
  decide +kernel

/-- A split of `W` into triangles: `T x` is the triangle of `x`. -/
def Zerlegt (f : Finset (Fin n) → Option (Fin 3)) (t : Fin 3) (W : Finset (Fin n)) : Prop :=
  ∃ T : Fin n → Finset (Fin n), ∀ x ∈ W, x ∈ T x ∧ T x ⊆ W ∧ (T x).card = 3 ∧
    (∀ a ∈ T x, ∀ b ∈ T x, a ≠ b → Adj f t a b) ∧ ∀ y ∈ T x, T y = T x

/-- Adding a triangle. -/
theorem Zerlegt.dazu {D : Finset (Fin n)} (DW : D ⊆ W) (three : D.card = 3)
    (hD : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → Adj f t a b) (h : Zerlegt f t (W \ D)) : Zerlegt f t W := by
  classical
  obtain ⟨T, hT⟩ := h
  refine ⟨fun x => if x ∈ D then D else T x, fun x hx => ?_⟩
  by_cases xD : x ∈ D
  · simp only [xD, ite_true]
    exact ⟨trivial, DW, three, hD, fun y hy => by simp [hy]⟩
  · obtain ⟨a, b, c, d, e⟩ := hT x (mem_sdiff.mpr ⟨hx, xD⟩)
    simp only [xD, ite_false]
    refine ⟨a, b.trans sdiff_subset, c, d, fun y hy => ?_⟩
    simp only [(mem_sdiff.mp (b hy)).2, ite_false]
    exact e y hy

/-- One further point cannot see two points of a triangle that has a second one outside. -/
theorem einmal (L : Lok f t) {D : Finset (Fin n)} (three : D.card = 3)
    (hD : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → Adj f t a b) {a v p q : Fin n} (aD : a ∉ D) (vD : v ∉ D)
    (va : Adj f t v a) (hp : p ∈ D) (hq : q ∈ D) (ap : Adj f t a p) (aq : Adj f t a q) : p = q := by
  classical
  by_contra pq
  obtain ⟨r, hr, no⟩ := exists_mem_notMem_of_card_lt_card (s := {p, q}) (t := D)
    (lt_of_le_of_lt card_le_two (by omega))
  simp only [mem_insert, mem_singleton, not_or] at no
  have h1 := hD p hp q hq pq
  have h2 := hD p hp r hr (Ne.symm no.1)
  have h3 := hD q hq r hr (Ne.symm no.2)
  have n1 : r ≠ a := fun e => aD (e ▸ hr)
  have n2 : p ≠ v := fun e => vD (e ▸ hp)
  have n3 : q ≠ v := fun e => vD (e ▸ hq)
  have n4 : r ≠ v := fun e => vD (e ▸ hr)
  exact zuviel L (l := [p, q, r, a, v]) (by
    simp [h1.ne, h2.ne, h3.ne, ap.ne.symm, aq.ne.symm, n1, n2, n3, n4, va.ne.symm])
    [(0,1),(0,2),(1,2),(0,3),(1,3),(3,4)] (by simp [h1, h2, h3, ap.symm, aq.symm, va.symm])
    5 rfl (by decide +kernel) (by omega)

/-- The two other points of a triangle. -/
theorem andere {D : Finset (Fin n)} (three : D.card = 3) {x : Fin n} (hx : x ∈ D) :
    ∃ y ∈ D, ∃ z ∈ D, x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  classical
  obtain ⟨y, z, yz, e⟩ := card_eq_two.mp
    (show (D.erase x).card = 2 by rw [card_erase_of_mem hx, three])
  obtain ⟨a, b⟩ := mem_erase.mp (show y ∈ D.erase x by rw [e]; simp)
  obtain ⟨c, d⟩ := mem_erase.mp (show z ∈ D.erase x by rw [e]; simp)
  exact ⟨y, b, z, d, a.symm, c.symm, yz⟩

/-- In a split at most one point of a triangle has an outer neighbour in `W`. -/
theorem kreuz (L : Lok f t) {T : Fin n → Finset (Fin n)} (hT : ∀ x ∈ W, x ∈ T x ∧ T x ⊆ W ∧
    (T x).card = 3 ∧ (∀ a ∈ T x, ∀ b ∈ T x, a ≠ b → Adj f t a b) ∧ ∀ y ∈ T x, T y = T x)
    {o p q x y : Fin n} (oW : o ∈ W) (hp : p ∈ T o) (hq : q ∈ T o) (xW : x ∈ W) (yW : y ∈ W)
    (xo : x ∉ T o) (yo : y ∉ T o) (px : Adj f t p x) (qy : Adj f t q y) : p = q := by
  classical
  by_contra pq
  obtain ⟨-, -, c3, D, -⟩ := hT o oW
  obtain ⟨r, hr, no⟩ := exists_mem_notMem_of_card_lt_card (s := {p, q}) (t := T o)
    (lt_of_le_of_lt card_le_two (by omega))
  simp only [mem_insert, mem_singleton, not_or] at no
  have h1 := D p hp q hq pq
  have h2 := D p hp r hr (Ne.symm no.1)
  have h3 := D q hq r hr (Ne.symm no.2)
  obtain ⟨xx, -, x3, Dx, ex⟩ := hT x xW
  obtain ⟨yy, -, y3, Dy, ey⟩ := hT y yW
  have fern {x : Fin n} (ex : ∀ z ∈ T x, T z = T x) (xo : x ∉ T o) (xx : x ∈ T x)
      (ho : ∀ z ∈ T o, T z = T o) {z w : Fin n} (hz : z ∈ T x) (hw : w ∈ T o) : w ≠ z := by
    rintro rfl
    exact xo (ho w hw ▸ ex w hz ▸ xx)
  have eo := (hT o oW).2.2.2.2
  by_cases xy : T x = T y
  · -- six edges on five points
    by_cases e : x = y
    · subst e
      exact pq (einmal L c3 D (v := (andere x3 xx).choose) xo
        (fun h => fern ex xo xx eo (andere x3 xx).choose_spec.1 h rfl)
        (Dx _ (andere x3 xx).choose_spec.1 x xx (andere x3 xx).choose_spec.2.choose_spec.2.1.symm)
        hp hq px.symm qy.symm)
    · have k := Dx x xx y (xy ▸ yy) e
      have yx : y ∈ T x := xy ▸ yy
      exact zuviel L (l := [p, q, r, x, y]) (by
        simp [pq, h2.ne, h3.ne, fern ex xo xx eo xx hp, fern ex xo xx eo yx hp,
          fern ex xo xx eo xx hq, fern ex xo xx eo yx hq, fern ex xo xx eo xx hr,
          fern ex xo xx eo yx hr, e]) [(0,1),(0,2),(1,2),(0,3),(1,4),(3,4)]
        (by simp [h1, h2, h3, px, qy, k]) 5 rfl (by decide +kernel) (by omega)
  · obtain ⟨x1, hx1, x2, hx2, n1, n2, n3⟩ := andere x3 xx
    obtain ⟨y1, hy1, y2, hy2, m1, m2, m3⟩ := andere y3 yy
    have gx {a b : Fin n} (ha : a ∈ T x) (hb : b ∈ T y) : a ≠ b := by
      rintro rfl
      exact xy ((ex a ha).symm.trans (ey a hb))
    have fx {z w : Fin n} (hz : z ∈ T x) (hw : w ∈ T o) := fern ex xo xx eo hz hw
    have fy {z w : Fin n} (hz : z ∈ T y) (hw : w ∈ T o) := fern ey yo yy eo hz hw
    exact lokal' L (l := [p, q, r, x, x1, x2, y, y1, y2]) (by
      simp [pq, h2.ne, h3.ne, fx xx hp, fx xx hq, fx xx hr, fx hx1 hp, fx hx1 hq, fx hx1 hr,
        fx hx2 hp, fx hx2 hq, fx hx2 hr, fy yy hp, fy yy hq, fy yy hr, fy hy1 hp, fy hy1 hq,
        fy hy1 hr, fy hy2 hp, fy hy2 hq, fy hy2 hr, n1, n2, n3, m1, m2, m3, gx xx yy, gx xx hy1,
        gx xx hy2, gx hx1 yy, gx hx1 hy1, gx hx1 hy2, gx hx2 yy, gx hx2 hy1, gx hx2 hy2])
      (by simp)
      (r := [(0,1),(1,2),(0,2),(3,4),(4,5),(3,5),(6,7),(7,8),(6,8),(0,3),(1,6)])
      (by simp [h1, h2, h3, px, qy, Dx _ xx _ hx1 n1, Dx _ xx _ hx2 n2, Dx _ hx1 _ hx2 n3,
        Dy _ yy _ hy1 m1, Dy _ yy _ hy2 m2, Dy _ hy1 _ hy2 m3]) zertK5 wahrK5

/-- Three classes with at most one point each cover three points: every class has a point. -/
theorem verteilt {D : Finset (Fin n)} (three : D.card = 3) {P Q R : Fin n → Prop}
    (h : ∀ x ∈ D, P x ∨ Q x ∨ R x) (hP : ∀ x ∈ D, ∀ y ∈ D, P x → P y → x = y)
    (hQ : ∀ x ∈ D, ∀ y ∈ D, Q x → Q y → x = y) (hR : ∀ x ∈ D, ∀ y ∈ D, R x → R y → x = y) :
    ∃ p ∈ D, ∃ q ∈ D, ∃ r ∈ D, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ P p ∧ Q q ∧ R r := by
  obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := card_eq_three.mp three
  have ha : a ∈ ({a, b, c} : Finset (Fin n)) := by simp
  have hb : b ∈ ({a, b, c} : Finset (Fin n)) := by simp
  have hc : c ∈ ({a, b, c} : Finset (Fin n)) := by simp
  rcases h a ha with x | x | x <;> rcases h b hb with y | y | y <;> rcases h c hc with z | z | z <;>
    first
    | exact absurd (hP _ ha _ hb x y) ab
    | exact absurd (hP _ ha _ hc x z) ac
    | exact absurd (hP _ hb _ hc y z) bc
    | exact absurd (hQ _ ha _ hb x y) ab
    | exact absurd (hQ _ ha _ hc x z) ac
    | exact absurd (hQ _ hb _ hc y z) bc
    | exact absurd (hR _ ha _ hb x y) ab
    | exact absurd (hR _ ha _ hc x z) ac
    | exact absurd (hR _ hb _ hc y z) bc
    | exact ⟨a, ha, b, hb, c, hc, ab, ac, bc, x, y, z⟩
    | exact ⟨a, ha, c, hc, b, hb, ac, ab, bc.symm, x, z, y⟩
    | exact ⟨b, hb, a, ha, c, hc, ab.symm, bc, ac, y, x, z⟩
    | exact ⟨b, hb, c, hc, a, ha, bc, ab.symm, ac.symm, y, z, x⟩
    | exact ⟨c, hc, a, ha, b, hb, ac.symm, bc.symm, ab, z, x, y⟩
    | exact ⟨c, hc, b, hb, a, ha, bc.symm, ac.symm, ab.symm, z, y, x⟩

/-- **Equality.**  Exactly `3s` points with independence number `s ≤ 8` split into triangles. -/
theorem zerlegt (L : Lok f t) : ∀ (s : ℕ) (W : Finset (Fin n)), Hoch f t W s → s ≤ 8 →
    W.card = 3*s → Zerlegt f t W := by
  classical
  intro s
  induction s with
  | zero =>
    intro W _ _ c
    exact ⟨fun _ => ∅, fun x hx => absurd (card_pos.mpr ⟨x, hx⟩) (by omega)⟩
  | succ s ih =>
    intro W h le c
    -- it is enough to find a point with exactly two neighbours, which are joined
    have fertig {p q r : Fin n} (pW : p ∈ W) (e : nb f t W p = {q, r}) (qr : Adj f t q r) :
        Zerlegt f t W := by
      obtain ⟨qW, pq⟩ := mem_nb.mp (show q ∈ nb f t W p by rw [e]; simp)
      obtain ⟨rW, pr⟩ := mem_nb.mp (show r ∈ nb f t W p by rw [e]; simp)
      have hw := h.weg pW
      rw [e] at hw
      have c3 : ({p, q, r} : Finset (Fin n)).card = 3 :=
        card_eq_three.mpr ⟨p, q, r, pq.ne, pr.ne, qr.ne, rfl⟩
      have sub : ({p, q, r} : Finset (Fin n)) ⊆ W :=
        insert_subset pW (insert_subset qW (singleton_subset_iff.mpr rW))
      refine Zerlegt.dazu sub c3 (fun a ha b hb ab => ?_)
        (ih _ hw (by omega) (by rw [card_sdiff_of_subset sub, c3, c]; omega))
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        first | exact absurd rfl ab | assumption | (apply Adj.symm; assumption)
    obtain ⟨v, vW, hv⟩ : ∃ v ∈ W, (nb f t W v).card ≤ 2 := by
      by_contra q
      push Not at q
      have := Drei.strikt (fun v hv => q v hv) L h le (card_pos.mp (by omega))
      omega
    let V := W \ insert v (nb f t W v)
    have cW : W.card ≤ V.card + (nb f t W v).card + 1 := card_weg
    have hV : Hoch f t V s := h.weg vW
    have cV := punkte L s V hV (by omega)
    obtain ⟨a, b, ab, e⟩ := card_eq_two.mp (show (nb f t W v).card = 2 by omega)
    by_cases adj : Adj f t a b
    · exact fertig vW e adj
    obtain ⟨aW, va⟩ := mem_nb.mp (show a ∈ nb f t W v by rw [e]; simp)
    obtain ⟨bW, vb⟩ := mem_nb.mp (show b ∈ nb f t W v by rw [e]; simp)
    have hV' {x} : x ∈ V ↔ x ∈ W ∧ x ≠ v ∧ x ≠ a ∧ x ≠ b := by
      simp only [V, e, mem_sdiff, mem_insert, mem_singleton, not_or]
    rcases Nat.eq_zero_or_pos s with rfl | pos
    · have := h {a, b} (insert_subset aW (singleton_subset_iff.mpr bW)) fun x hx y hy k => by
        rcases mem_insert.mp hx with hx | hx <;> rcases mem_insert.mp hy with hy | hy
        · exact k.ne (hx.trans hy.symm)
        · rw [hx, mem_singleton.mp hy] at k; exact adj k
        · rw [hy, mem_singleton.mp hx] at k; exact adj k.symm
        · exact k.ne ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)
      rw [card_pair ab] at this
      omega
    obtain ⟨T, hT⟩ := ih V hV (by omega) (by omega)
    by_contra kein
    -- every point of every triangle is met by `a`, by `b` or by another triangle
    have getroffen (o) (oV : o ∈ V) (p) (hp : p ∈ T o) :
        Adj f t a p ∨ Adj f t b p ∨ ∃ x ∈ V, x ∉ T o ∧ Adj f t p x := by
      by_contra no
      push Not at no
      obtain ⟨-, oW, c3, D, -⟩ := hT o oV
      obtain ⟨q, hq, r, hr, pq, pr, qr⟩ := andere c3 hp
      have pV := hV'.mp (oW hp)
      refine kein (fertig pV.1 (q := q) (r := r) ?_ (D q hq r hr qr))
      ext x
      simp only [mem_nb, mem_insert, mem_singleton]
      constructor
      · rintro ⟨xW, px⟩
        have xv : x ≠ v := fun e' => by
          have : p ∈ nb f t W v := mem_nb.mpr ⟨pV.1, e' ▸ px.symm⟩
          rw [e] at this
          simp only [mem_insert, mem_singleton] at this
          exact this.elim pV.2.2.1 pV.2.2.2
        have xV : x ∈ V := hV'.mpr ⟨xW, xv, fun e' => no.1 (e' ▸ px.symm),
          fun e' => no.2.1 (e' ▸ px.symm)⟩
        have xo : x ∈ T o := by
          by_contra xo
          exact no.2.2 x xV xo px
        by_contra q'
        push Not at q'
        have := card_le_card (show {x, p, q, r} ⊆ T o from by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl <;> assumption)
        rw [card_insert_of_notMem (by simp [px.ne.symm, q'.1, q'.2]),
          card_eq_three.mpr ⟨p, q, r, pq, pr, qr, rfl⟩, c3] at this
        omega
      · rintro (rfl | rfl)
        · exact ⟨(hV'.mp (oW hq)).1, D p hp _ hq pq⟩
        · exact ⟨(hV'.mp (oW hr)).1, D p hp _ hr pr⟩
    have drei (o) (oV : o ∈ V) : ∃ p ∈ T o, ∃ q ∈ T o, ∃ r ∈ T o, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
        Adj f t a p ∧ Adj f t b q ∧ ∃ x ∈ V, x ∉ T o ∧ Adj f t r x := by
      obtain ⟨-, oW, c3, D, -⟩ := hT o oV
      have vo : v ∉ T o := fun h => (hV'.mp (oW h)).2.1 rfl
      have ao : a ∉ T o := fun h => (hV'.mp (oW h)).2.2.1 rfl
      have bo : b ∉ T o := fun h => (hV'.mp (oW h)).2.2.2 rfl
      exact verteilt c3 (getroffen o oV) (fun p hp q hq x y => einmal L c3 D ao vo va hp hq x y)
        (fun p hp q hq x y => einmal L c3 D bo vo vb hp hq x y)
        fun p hp q hq ⟨x, xV, xo, px⟩ ⟨y, yV, yo, qy⟩ => kreuz L hT oV hp hq xV yV xo yo px qy
    obtain ⟨o, oV⟩ : V.Nonempty := card_pos.mp (by omega)
    obtain ⟨p, hp, q, hq, r, hr, pq, pr, qr, ap, bq, x, xV, xo, rx⟩ := drei o oV
    obtain ⟨-, oW, -, D, eo⟩ := hT o oV
    obtain ⟨xx, xW, -, Dx, ex⟩ := hT x xV
    obtain ⟨p', hp', q', hq', r', hr', pq', pr', qr', ap', bq', y, yV, yx, ry⟩ := drei x xV
    have rV := oW hr
    have rnx : r ∉ T x := fun h => xo (eo r hr ▸ ex r h ▸ xx)
    have rx' : r' = x := kreuz L hT xV hr' xx yV rV yx rnx ry rx.symm
    subst rx'
    have fern {z w : Fin n} (hz : z ∈ T r') (hw : w ∈ T o) : w ≠ z := by
      rintro rfl
      exact xo (eo w hw ▸ ex w hz ▸ xx)
    have g {z : Fin n} (hz : z ∈ T o) := (hV'.mp (oW hz)).2
    have g' {z : Fin n} (hz : z ∈ T r') := (hV'.mp (xW hz)).2
    exact lokal' L (l := [r, p, q, r', p', q', v, a, b]) (by
      simp [pr.symm, qr.symm, pq, pr'.symm, qr'.symm, pq', va.ne, vb.ne, ab, fern xx hr,
        fern xx hp, fern xx hq, fern hp' hr, fern hp' hp, fern hp' hq, fern hq' hr, fern hq' hp,
        fern hq' hq, g hr, g hp, g hq, g' xx, g' hp', g' hq']) (by simp)
      (r := [(0,1),(1,2),(0,2),(3,4),(4,5),(3,5),(6,7),(6,8),(0,3),(1,7),(4,7),(2,8),(5,8)])
      (by simp [D _ hr _ hp pr.symm, D _ hp _ hq pq, D _ hr _ hq qr.symm, Dx _ xx _ hp' pr'.symm,
        Dx _ hp' _ hq' pq', Dx _ xx _ hq' qr'.symm, va, vb, rx, ap.symm, ap'.symm, bq.symm,
        bq'.symm]) zertK6 wahrK6

end Kern.Dritt
