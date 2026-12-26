/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.DrittLokal
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! # At most `3s` points with independence number `s ≤ 8`

Only the two local facts of `Lok` are used.  In an induced subgraph of minimum degree three there
are no triangles and no four-cycles, and around a point of degree at least four there are few edges
at distance two. -/

open Finset
namespace Kern.Dritt
open Neuner (anz)

variable {n : ℕ} {f : Finset (Fin n) → Option (Fin 3)} {t : Fin 3}

/-- Neighbours in `W`. -/
def nb (f : Finset (Fin n) → Option (Fin 3)) (t : Fin 3) (W : Finset (Fin n)) (v : Fin n) :
    Finset (Fin n) := W.filter (Adj f t v)

/-- No edge inside `I`. -/
def Unab (f : Finset (Fin n) → Option (Fin 3)) (t : Fin 3) (I : Finset (Fin n)) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, ¬ Adj f t x y

/-- Independent sets in `W` have at most `s` points. -/
def Hoch (f : Finset (Fin n) → Option (Fin 3)) (t : Fin 3) (W : Finset (Fin n)) (s : ℕ) : Prop :=
  ∀ I ⊆ W, Unab f t I → I.card ≤ s

variable {W : Finset (Fin n)} {s : ℕ}

theorem mem_nb {v x : Fin n} : x ∈ nb f t W v ↔ x ∈ W ∧ Adj f t v x := mem_filter

theorem Unab.dazu {I : Finset (Fin n)} (h : Unab f t I) {v : Fin n}
    (hv : ∀ x ∈ I, ¬ Adj f t v x) : Unab f t (insert v I) := by
  intro x hx y hy a
  rcases mem_insert.mp hx with hx' | hx' <;> rcases mem_insert.mp hy with hy' | hy'
  · exact a.ne (hx'.trans hy'.symm)
  · exact hv y hy' (hx' ▸ a)
  · exact hv x hx' (hy' ▸ a.symm)
  · exact h x hx' y hy' a

theorem Hoch.teil {V : Finset (Fin n)} (h : Hoch f t W s) (VW : V ⊆ W) : Hoch f t V s :=
  fun I hI => h I (hI.trans VW)

/-- Deleting a point and its neighbours. -/
theorem Hoch.weg (h : Hoch f t W (s+1)) {v : Fin n} (hv : v ∈ W) :
    Hoch f t (W \ insert v (nb f t W v)) s := by
  intro I hI ind
  have nv : v ∉ I := fun hh => (mem_sdiff.mp (hI hh)).2 (mem_insert_self _ _)
  have := h (insert v I) (insert_subset hv (hI.trans sdiff_subset)) (ind.dazu fun x hx a =>
    (mem_sdiff.mp (hI hx)).2 (mem_insert_of_mem (mem_nb.mpr ⟨(mem_sdiff.mp (hI hx)).1, a⟩)))
  rw [card_insert_of_notMem nv] at this
  omega

theorem card_weg {v : Fin n} :
    W.card ≤ (W \ insert v (nb f t W v)).card + (nb f t W v).card + 1 := by
  have a := card_le_card_sdiff_add_card (t := insert v (nb f t W v)) (s := W)
  have b := card_insert_le v (nb f t W v)
  omega

/-- One point of every edge can be left out. -/
theorem ausduennen (X : Finset (Fin n)) : ∃ I ⊆ X, Unab f t I ∧ X.card ≤ I.card + anz f X t := by
  classical
  let g : Finset (Fin n) → Finset (Fin n) := fun Q => if h : Q.Nonempty then {h.choose} else ∅
  let E := (X.powersetCard 2).filter fun Q => f Q = some t
  refine ⟨X \ E.biUnion g, sdiff_subset, fun x hx y hy a => ?_, ?_⟩
  · have hx := mem_sdiff.mp hx
    have hy := mem_sdiff.mp hy
    have ne : ({x, y} : Finset (Fin n)).Nonempty := ⟨x, by simp⟩
    have hE : {x, y} ∈ E := mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨by intro z hz; rcases mem_insert.mp hz with rfl | hz
          · exact hx.1
          · rw [mem_singleton.mp hz]; exact hy.1, card_pair a.1⟩, a.2⟩
    have hg : ne.choose ∈ E.biUnion g := mem_biUnion.mpr ⟨_, hE, by simp [g, ne]⟩
    rcases mem_insert.mp ne.choose_spec with e | e
    · exact hx.2 (e ▸ hg)
    · exact hy.2 (mem_singleton.mp e ▸ hg)
  · have a := card_le_card_sdiff_add_card (t := E.biUnion g) (s := X)
    have b : (E.biUnion g).card ≤ E.card * 1 := card_biUnion_le_card_mul _ _ _ fun Q _ => by
      by_cases h : Q.Nonempty <;> simp [g, h]
    have c : E.card = anz f X t := rfl
    omega

/-- No triangle in `W`. -/
def OhneDrei (f : Finset (Fin n) → Option (Fin 3)) (t : Fin 3) (W : Finset (Fin n)) : Prop :=
  ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W, Adj f t x y → Adj f t y z → ¬ Adj f t x z

/-- No two points of `W` have two common neighbours in `W`. -/
def OhneVier (f : Finset (Fin n) → Option (Fin 3)) (t : Fin 3) (W : Finset (Fin n)) : Prop :=
  ∀ x ∈ W, ∀ y ∈ W, ∀ u ∈ W, ∀ v ∈ W, x ≠ y → u ≠ v → Adj f t x u → Adj f t y u → Adj f t x v →
    ¬ Adj f t y v

theorem OhneDrei.nachbarn (h : OhneDrei f t W) {v : Fin n} (hv : v ∈ W) : Unab f t (nb f t W v) :=
  fun x hx y hy a => h v hv x (mem_nb.mp hx).1 y (mem_nb.mp hy).1 (mem_nb.mp hx).2 a (mem_nb.mp hy).2

/-- Without triangles and with degrees at most three there are at most `3s` points. -/
theorem kubisch (dr : OhneDrei f t W) (deg : ∀ v ∈ W, (nb f t W v).card ≤ 3) (h : Hoch f t W s) :
    W.card ≤ 3*s := by
  classical
  obtain ⟨S, hS, max⟩ := exists_max_image (W.powerset.filter (Unab f t)) card
    ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, fun x hx => absurd hx (notMem_empty _)⟩⟩
  obtain ⟨SW, ind⟩ := mem_filter.mp hS
  have SW := mem_powerset.mp SW
  have max (I) (hI : I ⊆ W) (u : Unab f t I) : I.card ≤ S.card :=
    max I (mem_filter.mpr ⟨mem_powerset.mpr hI, u⟩)
  have Ss := h S SW ind
  have cA := card_sdiff_add_card_eq_card SW
  let P := (W \ S).filter fun x => (nb f t S x).card ≤ 1
  -- every outer point has a neighbour in `S`
  have eins (x) (hx : x ∈ W \ S) : (nb f t S x).Nonempty := by
    by_contra em
    rw [not_nonempty_iff_eq_empty] at em
    obtain ⟨xW, xS⟩ := mem_sdiff.mp hx
    have := max (insert x S) (insert_subset xW SW) (ind.dazu fun y hy a =>
      notMem_empty y (em ▸ mem_nb.mpr ⟨hy, a⟩))
    rw [card_insert_of_notMem xS] at this
    omega
  have PS : P.card ≤ S.card := by
    choose! g hg using eins
    refine card_le_card_of_injOn g (fun x hx => (mem_nb.mp (hg x (mem_filter.mp hx).1)).1)
      fun x hx y hy e => ?_
    obtain ⟨hx, x1⟩ := mem_filter.mp hx
    obtain ⟨hy, y1⟩ := mem_filter.mp hy
    by_contra ne
    have gx := mem_nb.mp (hg x hx)
    have gy := mem_nb.mp (hg y hy)
    obtain ⟨xW, xS⟩ := mem_sdiff.mp hx
    obtain ⟨yW, yS⟩ := mem_sdiff.mp hy
    have nur (z) (hz : z ∈ W \ S) (z1 : (nb f t S z).card ≤ 1) (w) (hw : w ∈ S.erase (g z)) :
        ¬ Adj f t z w := fun a => (mem_erase.mp hw).1
      (card_le_one.mp z1 w (mem_nb.mpr ⟨(mem_erase.mp hw).2, a⟩) _ (hg z hz))
    have xy : ¬ Adj f t x y := fun a =>
      dr y yW x xW (g x) (SW gx.1) a.symm gx.2 (e ▸ gy.2)
    have u1 : Unab f t (insert y (S.erase (g x))) :=
      (show Unab f t (S.erase (g x)) from fun a ha b hb => ind a (mem_of_mem_erase ha) b
        (mem_of_mem_erase hb)).dazu fun w hw => nur y hy y1 w (e ▸ hw)
    have u2 := u1.dazu (v := x) fun w hw => by
      rcases mem_insert.mp hw with rfl | hw
      · exact xy
      · exact nur x hx x1 w hw
    have := max _ (insert_subset xW (insert_subset yW ((erase_subset _ _).trans SW))) u2
    rw [card_insert_of_notMem, card_insert_of_notMem, card_erase_of_mem gx.1] at this
    · have := card_pos.mpr ⟨_, gx.1⟩; omega
    · exact fun h => yS (mem_of_mem_erase h)
    · intro h
      rcases mem_insert.mp h with h | h
      · exact ne h
      · exact xS (mem_of_mem_erase h)
  have dop := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := W \ S) (t := S) (Adj f t)
  have ob : ∑ b ∈ S, (bipartiteBelow (Adj f t) (W \ S) b).card ≤ S.card * 3 := by
    refine sum_le_card_nsmul _ _ _ fun b hb => (card_le_card fun x hx => ?_).trans (deg b (SW hb))
    obtain ⟨a, c⟩ := mem_filter.mp hx
    exact mem_nb.mpr ⟨(mem_sdiff.mp a).1, c.symm⟩
  have un : 2 * (W \ S).card ≤ ∑ a ∈ W \ S, (bipartiteAbove (Adj f t) S a).card + P.card := by
    rw [show P.card = ∑ a ∈ W \ S, if (nb f t S a).card ≤ 1 then 1 else 0 from
      card_filter _ _, ← sum_add_distrib, mul_comm, ← smul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun a ha => ?_
    have p := card_pos.mpr (eins a ha)
    have e : (bipartiteAbove (Adj f t) S a).card = (nb f t S a).card := rfl
    rw [e]
    split_ifs <;> omega
  omega

/-! ### Minimum degree three -/

/-- Everybody has three neighbours. -/
def Drei (f : Finset (Fin n) → Option (Fin 3)) (t : Fin 3) (W : Finset (Fin n)) : Prop :=
  ∀ v ∈ W, 3 ≤ (nb f t W v).card

/-- A neighbour different from two given points. -/
theorem Drei.dritter (d : Drei f t W) {v : Fin n} (hv : v ∈ W) (a b : Fin n) :
    ∃ x ∈ W, Adj f t v x ∧ x ≠ a ∧ x ≠ b := by
  obtain ⟨x, hx, h⟩ := exists_mem_notMem_of_card_lt_card (s := {a, b}) (t := nb f t W v)
    (lt_of_le_of_lt (card_le_two) (d v hv))
  obtain ⟨xW, vx⟩ := mem_nb.mp hx
  simp only [mem_insert, mem_singleton, not_or] at h
  exact ⟨x, xW, vx, h.1, h.2⟩

/-- Six edges on at most five points. -/
theorem zuviel (L : Lok f t) {l : List (Fin n)} (nd : l.Nodup) (r : List (ℕ × ℕ))
    (hr : ∀ p ∈ r, p.2 < 10 ∧ ∀ x y, l[p.1]? = some x → l[p.2]? = some y → Adj f t x y) (k : ℕ)
    (hk : l.length = k) (h : pruefe k (.f (2^k - 1)) (maske r) 0 = true) (le : k ≤ 5) : False :=
  lokal' L nd (by omega) hr (.f (2^k - 1)) (by rw [hk]; exact h)

theorem Drei.ohneDrei (d : Drei f t W) (L : Lok f t) : OhneDrei f t W := by
  intro x xW y yW z zW xy yz xz
  -- a point outside the triangle meets it at most once
  have haupt {x y z : Fin n} (xW : x ∈ W) (yW : y ∈ W) (zW : z ∈ W) (xy : Adj f t x y)
      (yz : Adj f t y z) (xz : Adj f t x z) {p : Fin n} (pW : p ∈ W) (pz : p ≠ z)
      (px : Adj f t p x) : ¬ Adj f t p y := by
    intro py
    obtain ⟨q, qW, pq, qx, qy⟩ := d.dritter pW x y
    by_cases qz : q = z
    · subst qz
      exact zuviel L (l := [x, y, q, p]) (by
        simp [xy.ne, yz.ne, xz.ne, px.ne.symm, py.ne.symm, pz.symm])
        [(0,1),(1,2),(0,2),(0,3),(1,3),(2,3)] (by simp [xy, yz, xz, px.symm, py.symm, pq.symm])
        4 rfl (by decide +kernel) (by omega)
    · exact zuviel L (l := [x, y, z, p, q]) (by
        simp [xy.ne, yz.ne, xz.ne, px.ne.symm, py.ne.symm, pz.symm, qx.symm, qy.symm,
          Ne.symm qz, pq.ne])
        [(0,1),(1,2),(0,2),(0,3),(1,3),(3,4)] (by simp [xy, yz, xz, px.symm, py.symm, pq])
        5 rfl (by decide +kernel) (by omega)
  obtain ⟨p, pW, xp, py, pz⟩ := d.dritter xW y z
  obtain ⟨q, qW, yq, qx, qz⟩ := d.dritter yW x z
  obtain ⟨r, rW, zr, rx, ry⟩ := d.dritter zW x y
  have py' := haupt xW yW zW xy yz xz pW pz xp.symm
  have pz' := haupt xW zW yW xz yz.symm xy pW py xp.symm
  have qx' := haupt yW xW zW xy.symm xz yz qW qz yq.symm
  have qz' := haupt yW zW xW yz xz.symm xy.symm qW qx yq.symm
  have rx' := haupt zW xW yW xz.symm xy yz.symm rW ry zr.symm
  have ry' := haupt zW yW xW yz.symm xy.symm xz.symm rW rx zr.symm
  have pq : p ≠ q := fun e => py' (e ▸ yq.symm)
  have pr : p ≠ r := fun e => pz' (e ▸ zr.symm)
  have qr : q ≠ r := fun e => qz' (e ▸ zr.symm)
  -- the outer points are not joined
  have aussen {x y z p q : Fin n} (xy : Adj f t x y) (yz : Adj f t y z) (xz : Adj f t x z)
      (xp : Adj f t x p) (yq : Adj f t y q) (py : p ≠ y) (pz : p ≠ z) (qx : q ≠ x) (qz : q ≠ z)
      (pq : p ≠ q) : ¬ Adj f t p q := fun a =>
    zuviel L (l := [x, y, z, p, q]) (by
      simp [xy.ne, yz.ne, xz.ne, xp.ne, yq.ne, py.symm, pz.symm, qx.symm, qz.symm, pq])
      [(0,1),(1,2),(0,2),(0,3),(1,4),(3,4)] (by simp [xy, yz, xz, xp, yq, a])
      5 rfl (by decide +kernel) (by omega)
  have pq' := aussen xy yz xz xp yq py pz qx qz pq
  have pr' := aussen xz yz.symm xy xp zr pz py rx ry pr
  obtain ⟨a, aW, pa, ax, -⟩ := d.dritter pW x x
  obtain ⟨b, bW, pb, bx, ba⟩ := d.dritter pW x a
  have ne {c : Fin n} (pc : Adj f t p c) (v : Fin n) (h : ¬ Adj f t p v) : c ≠ v :=
    fun e => h (e ▸ pc)
  exact lokal' L (l := [x, y, z, p, a, b, q, r]) (by
    simp [xy.ne, yz.ne, xz.ne, xp.ne, yq.ne, zr.ne, pa.ne, pb.ne, py.symm, pz.symm, qx.symm,
      qz.symm, rx.symm, ry.symm, ax.symm, bx.symm, ba.symm, pq, pr, qr, (ne pa y py').symm,
      (ne pa z pz').symm, (ne pb y py').symm, (ne pb z pz').symm, ne pa q pq', ne pa r pr',
      ne pb q pq', ne pb r pr']) (by simp)
    (r := [(0,1),(1,2),(0,2),(0,3),(3,4),(3,5),(1,6),(2,7)])
    (by simp [xy, yz, xz, xp, yq, zr, pa, pb]) zertK1 wahrK1

theorem Drei.ohneVier (d : Drei f t W) (L : Lok f t) : OhneVier f t W := by
  have dr := d.ohneDrei L
  intro x xW y yW u uW v vW xy uv xu yu xv yv
  -- cycle x u y v
  have nxy : ¬ Adj f t x y := fun a => dr x xW y yW u uW a yu xu
  have nuv : ¬ Adj f t u v := fun a => dr x xW u uW v vW xu a xv
  -- no third common neighbour
  have k {x y u v p : Fin n} (xy : x ≠ y) (uv : u ≠ v) (xu : Adj f t x u) (yu : Adj f t y u)
      (xv : Adj f t x v) (yv : Adj f t y v) (pu : p ≠ u) (pv : p ≠ v) (xp : Adj f t x p) :
      ¬ Adj f t y p := fun a =>
    zuviel L (l := [x, y, u, v, p]) (by
      simp [xy, uv, xu.ne, yu.ne, xv.ne, yv.ne, xp.ne, a.ne, pu.symm, pv.symm])
      [(0,2),(1,2),(0,3),(1,3),(0,4),(1,4)] (by simp [xu, yu, xv, yv, xp, a])
      5 rfl (by decide +kernel) (by omega)
  obtain ⟨p, pW, xp, pu, pv⟩ := d.dritter xW u v
  obtain ⟨q, qW, yq, qu, qv⟩ := d.dritter yW u v
  obtain ⟨r, rW, ur, rx, ry⟩ := d.dritter uW x y
  obtain ⟨o, oW, vo, ox, oy⟩ := d.dritter vW x y
  have npy : ¬ Adj f t y p := k xy uv xu yu xv yv pu pv xp
  have npr : ¬ Adj f t v r := k uv xy xu.symm xv.symm yu.symm yv.symm rx ry ur
  have a1 : p ≠ y := fun e => nxy (e ▸ xp)
  have a2 : q ≠ x := fun e => nxy (e ▸ yq).symm
  have a3 : r ≠ v := fun e => nuv (e ▸ ur)
  have a4 : o ≠ u := fun e => nuv (e ▸ vo).symm
  have a5 : p ≠ q := fun e => npy (e ▸ yq)
  have a6 : r ≠ o := fun e => npr (e ▸ vo)
  have a7 : p ≠ r := fun e => dr x xW u uW p pW xu (e ▸ ur) xp
  have a8 : p ≠ o := fun e => dr x xW v vW p pW xv (e ▸ vo) xp
  have a9 : q ≠ r := fun e => dr y yW u uW q qW yu (e ▸ ur) yq
  have a0 : q ≠ o := fun e => dr y yW v vW q qW yv (e ▸ vo) yq
  exact lokal' L (l := [x, u, y, v, p, r, q, o]) (by
    simp [xy, uv, xu.ne, yu.ne.symm, xv.ne, yv.ne, xp.ne, yq.ne, ur.ne, vo.ne, pu.symm, pv.symm,
      qu.symm, qv.symm, rx.symm, ry.symm, ox.symm, oy.symm, a1.symm, a2.symm, a3.symm, a4.symm, a5,
      a6, a7, a8, a9.symm, a0]) (by simp)
    (r := [(0,1),(1,2),(2,3),(0,3),(0,4),(1,5),(2,6),(3,7)])
    (by simp [xu, yu.symm, yv, xv, xp, ur, yq, vo]) zertK2 wahrK2

end Kern.Dritt
