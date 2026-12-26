/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Local

/-! Two local facts, proved by degree counts after
replacing one point of the six-set by a fresh point, instead of trying all 64
patterns by computer. -/

open Finset
namespace Common
open scoped Classical
namespace World
variable (W : World)

theorem dgE (g : S → ℕ) {Q : S} {i x : V} (hi : i ∈ Q) :
    dg g x Q = g {x, i} + dg g x (Q.erase i) := by
  rw [← dg_insert g x (notMem_erase i Q), insert_erase hi]

theorem edge_le {g : S → ℕ} {i j : V} {T : S} (hj : j ∈ T) : g {i, j} ≤ dg g i T := by
  rw [dg_def]
  exact single_le_sum (f := fun j => g {i, j}) (fun _ _ => Nat.zero_le _) hj

/-- Everything the six replacements by one fresh point tell us. -/
theorem replace {Q : S} (cQ : Q.card = 6) :
    ∃ (x : V) (X : ℕ), X ≤ 6 ∧ X = dg W.a x Q ∧ (∀ i ∈ Q, W.a {x, i} ≤ 1) ∧
      ∀ i ∈ Q, x ≠ i ∧ x ∉ Q.erase i ∧ insert x (Q.erase i) ∉ W.Ex ∧
        (insert x (Q.erase i)).card = 6 ∧
        nE W.a (insert x (Q.erase i)) + dg W.a i (Q.erase i) + W.a {x, i} = nE W.a Q + X ∧
        nE W.s (insert x (Q.erase i)) + dg W.s i (Q.erase i) = nE W.s Q ∧
        nE W.a (insert x (Q.erase i)) + nE W.y (insert x (Q.erase i)) +
          nE W.s (insert x (Q.erase i)) = 15 := by
  obtain ⟨x, xQ, sx, ex⟩ := W.fresh Q (by omega)
  refine ⟨x, _, ?_, rfl, ?_, ?_⟩
  · have := W.dgTot xQ; omega
  · intro i hi
    have := W.tot x i (fun e => xQ (e ▸ hi)); omega
  intro i hi
  have xi : x ∉ Q.erase i := fun m => xQ (mem_of_mem_erase m)
  have c : (insert x (Q.erase i)).card = 6 := by
    rw [card_insert_of_notMem xi, card_erase_of_mem hi, cQ]
  have t := W.nTot (insert x (Q.erase i))
  rw [c, show Nat.choose 6 2 = 15 by decide] at t
  have e1 := nE_erase W.a hi
  have e2 := nE_erase W.s hi
  have e3 := dgE W.a hi (x := x)
  have e4 := dgE W.s hi (x := x)
  have e5 := nE_insert W.a xi
  have e6 := nE_insert W.s xi
  exact ⟨fun e => xQ (e ▸ hi), xi, ex _ (erase_subset _ _), c, by omega, by omega, t⟩

theorem fullTot {Q : S} (cQ : Q.card = 6) : nE W.a Q + nE W.y Q + nE W.s Q = 15 := by
  rw [W.nTot, cQ]; decide

theorem degTot {Q : S} (cQ : Q.card = 6) {i : V} (hi : i ∈ Q) :
    dg W.a i (Q.erase i) + dg W.y i (Q.erase i) + dg W.s i (Q.erase i) = 5 := by
  rw [W.dgTot (notMem_erase i Q), card_erase_of_mem hi, cQ]

/-- If u has no a-edge in Q then no other point has five. -/
theorem lose {Q : S} (cQ : Q.card = 6) {i u : V} (hi : i ∈ Q) (hu : u ∈ Q) (ne : i ≠ u)
    (z : dg W.a u (Q.erase u) = 0) : dg W.a i (Q.erase i) ≤ 4 := by
  have h1 := edge_le (g := W.a) (i := u) (mem_erase.mpr ⟨ne, hi⟩)
  have h2 := edge_le (g := W.y) (i := i) (mem_erase.mpr ⟨ne.symm, hu⟩)
  have h3 := edge_le (g := W.s) (i := i) (mem_erase.mpr ⟨ne.symm, hu⟩)
  have h4 := W.tot i u ne
  have h5 := W.degTot cQ hi
  rw [pair_comm] at h1
  omega

theorem loseTwo {Q : S} (cQ : Q.card = 6) {i u v : V} (hi : i ∈ Q) (hu : u ∈ Q) (hv : v ∈ Q)
    (iu : i ≠ u) (iv : i ≠ v) (uv : u ≠ v)
    (z : dg W.a u (Q.erase u) = 0) (z' : dg W.a v (Q.erase v) = 0) :
    dg W.a i (Q.erase i) ≤ 3 := by
  have h1 := edge_le (g := W.a) (i := u) (mem_erase.mpr ⟨iu, hi⟩)
  have h2 := edge_le (g := W.a) (i := v) (mem_erase.mpr ⟨iv, hi⟩)
  rw [pair_comm] at h1 h2
  have uQ : u ∈ Q.erase i := mem_erase.mpr ⟨iu.symm, hu⟩
  have vQ : v ∈ (Q.erase i).erase u := mem_erase.mpr ⟨uv.symm, mem_erase.mpr ⟨iv.symm, hv⟩⟩
  have h3 := dgE W.a uQ (x := i)
  have h4 := dgE W.a vQ (x := i)
  have h5 : dg W.a i (((Q.erase i).erase u).erase v) ≤ 3 := by
    have := W.dgTot (x := i) (T := ((Q.erase i).erase u).erase v)
      (fun m => notMem_erase i Q (mem_of_mem_erase (mem_of_mem_erase m)))
    rw [card_erase_of_mem vQ, card_erase_of_mem uQ, card_erase_of_mem hi, cQ] at this
    omega
  omega

private theorem sums {Q R : S} (RQ : R ⊆ Q) :
    ∑ i ∈ Q \ R, dg W.a i (Q.erase i) + ∑ i ∈ R, dg W.a i (Q.erase i) = 2 * nE W.a Q := by
  rw [← handshake, sum_sdiff RQ]

/-- One s-edge: at most five y-edges. -/
theorem one (M : W.Major) {Q : S} (cQ : Q.card = 6) (e : Q ∉ W.Ex) (sQ : nE W.s Q = 1) :
    nE W.y Q ≤ 5 := by
  by_contra bad
  have g := (W.good Q cQ e).resolve_right bad
  obtain ⟨u, hu, v, hv, uv, su⟩ : ∃ u ∈ Q, ∃ v ∈ Q, u ≠ v ∧ W.s {u, v} ≠ 0 := by
    by_contra! no
    have : nE W.s Q = 0 := (nE_def _ _).trans <| sum_eq_zero fun p hp => by
      obtain ⟨pQ, cp⟩ := mem_powersetCard.mp hp
      obtain ⟨i, j, ne, rfl⟩ := card_eq_two.mp cp
      exact no i (pQ (by simp)) j (pQ (by simp)) ne
    omega
  obtain ⟨x, X, X6, -, x1, rep⟩ := W.replace cQ
  have ends : ∀ w ∈ Q, ∀ w' ∈ Q, w ≠ w' → W.s {w, w'} ≠ 0 →
      dg W.a w (Q.erase w) = 0 ∧ X = 5 + W.a {x, w} ∧ nE W.a Q = 5 := by
    intro w hw w' hw' ne sw
    obtain ⟨-, xw, ex, c6, h1, h2, h3⟩ := rep w hw
    have h4 := edge_le (g := W.s) (i := w) (mem_erase.mpr ⟨ne.symm, hw'⟩)
    have h5 := M _ ⟨c6, by omega, ex⟩
    have h6 := nE_erase W.a hw
    have h7 := nE_insert W.a xw
    have h8 := W.dgTot xw
    rw [card_erase_of_mem hw, cQ] at h8
    omega
  obtain ⟨u0, Xu, a5⟩ := ends u hu v hv uv su
  obtain ⟨v0, Xv, -⟩ := ends v hv u hu uv.symm (by rwa [pair_comm])
  have RQ : ({u, v} : S) ⊆ Q := insert_subset hu (singleton_subset_iff.mpr hv)
  have tot := W.sums RQ
  rw [sum_pair uv, u0, v0, a5] at tot
  have X6' : X = 6 := by
    by_contra ne
    have h0 : W.a {x, u} = 0 ∧ W.a {x, v} = 0 := by omega
    have h2 := edge_le (g := W.y) (i := x) hu
    have xQ : x ∉ Q := fun m => (rep u hu).2.1 (mem_erase.mpr ⟨(rep u hu).1, m⟩)
    have k1 := dgE W.a hu (x := x)
    have k2 := dgE W.a (mem_erase.mpr ⟨uv.symm, hv⟩) (x := x)
    have k3 := W.dgTot (x := x) (T := (Q.erase u).erase v)
      (fun m => xQ (mem_of_mem_erase (mem_of_mem_erase m)))
    rw [card_erase_of_mem (mem_erase.mpr ⟨uv.symm, hv⟩), card_erase_of_mem hu, cQ] at k3
    have := (W.replace cQ)
    have k4 := (rep u hu).2.2.2.2.1
    have k5 := nE_insert W.a (rep u hu).2.1
    have k6 := nE_erase W.a hu
    omega
  have low : ∀ i ∈ Q \ {u, v}, dg W.a i (Q.erase i) ≤ 1 := by
    intro i hi
    simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hi
    obtain ⟨iQ, iu, iv⟩ := hi
    have l := W.lose cQ iQ hu iu u0
    obtain ⟨-, -, ex, c6, h1, h2, h3⟩ := rep i iQ
    have := x1 i iQ
    have k1 := dgE W.a iQ (x := x)
    have g := W.good _ c6 ex
    have xi := x1 i iQ
    have h7 := nE_insert W.a (rep i iQ).2.1
    have h8 := W.dgTot (rep i iQ).2.1
    rw [card_erase_of_mem iQ, cQ] at h8
    have h9 := nE_erase W.a iQ
    omega
  have := sum_le_card_nsmul _ _ _ low
  rw [card_sdiff_of_subset RQ, cQ, card_pair uv, nsmul_eq_mul] at this
  simp at this
  omega

/-- Two s-edges with a common point: at most five y-edges. -/
theorem fork (M : W.Major) {Q : S} (cQ : Q.card = 6) (e : Q ∉ W.Ex) (sQ : nE W.s Q = 2)
    {u : V} (hu : u ∈ Q) (su : dg W.s u (Q.erase u) = 2) : nE W.y Q ≤ 5 := by
  by_contra bad
  have g := (W.good Q cQ e).resolve_right bad
  -- the two neighbours
  obtain ⟨v, hv, w, hw, vw, sv, sw⟩ : ∃ v ∈ Q.erase u, ∃ w ∈ Q.erase u, v ≠ w ∧
      W.s {u, v} = 1 ∧ W.s {u, w} = 1 := by
    let F := (Q.erase u).filter (fun i => W.s {u, i} = 1)
    have : dg W.s u (Q.erase u) = F.card := by
      unfold dg
      rw [card_eq_sum_ones, sum_filter]
      refine sum_congr rfl fun i hi => ?_
      have := W.tot u i (mem_erase.mp hi).1.symm
      split <;> omega
    obtain ⟨v, hv, w, hw, ne⟩ := one_lt_card.mp (show 1 < F.card by omega)
    exact ⟨v, (mem_filter.mp hv).1, w, (mem_filter.mp hw).1, ne, (mem_filter.mp hv).2,
      (mem_filter.mp hw).2⟩
  obtain ⟨vu, hv⟩ := mem_erase.mp hv
  obtain ⟨wu, hw⟩ := mem_erase.mp hw
  obtain ⟨x, X, X6, Xd, x1, rep⟩ := W.replace cQ
  have tQ := W.fullTot cQ
  have bnd : ∀ i ∈ Q, X ≤ 5 + W.a {x, i} := by
    intro i hi
    have k1 := dgE W.a hi (x := x)
    have k2 := W.dgTot (rep i hi).2.1
    rw [card_erase_of_mem hi, cQ] at k2
    omega
  have fu : dg W.a u (Q.erase u) = 0 ∧ X = 5 + W.a {x, u} ∧ nE W.a Q = 5 := by
    obtain ⟨-, xw, ex, c6, h1, h2, h3⟩ := rep u hu
    have h5 := M _ ⟨c6, by omega, ex⟩
    have := bnd u hu
    omega
  obtain ⟨u0, Xu, a5⟩ := fu
  have side : ∀ z ∈ Q, z ≠ u → W.s {u, z} = 1 → dg W.a z (Q.erase z) ≤ W.a {x, u} := by
    intro z hz zu sz
    obtain ⟨-, xw, ex, c6, h1, h2, h3⟩ := rep z hz
    have h4 := edge_le (g := W.s) (i := z) (mem_erase.mpr ⟨zu.symm, hu⟩)
    rw [pair_comm, sz] at h4
    -- the s-degree of z is one, because both s-edges meet u
    have h6 := nE_erase W.s hu
    have h7 : dg W.s z ((Q.erase u).erase z) ≤ nE W.s (Q.erase u) := by
      rw [nE_erase W.s (mem_erase.mpr ⟨zu, hz⟩)]; omega
    have h8 := dgE W.s (mem_erase.mpr ⟨zu.symm, hu⟩ : u ∈ Q.erase z) (x := z)
    rw [erase_right_comm, pair_comm, sz] at h8
    have h5 : nE W.y (insert x (Q.erase z)) ≤ 5 := W.one M c6 ex (by omega)
    have k := bnd z hz
    have xz := x1 z hz
    have k1 := dgE W.a hu (x := x)
    have xQ : x ∉ Q := fun m => (rep u hu).2.1 (mem_erase.mpr ⟨(rep u hu).1, m⟩)
    -- x is joined by a to every point other than u
    have k2 : W.a {x, z} = 1 := by
      have q1 := dgE W.a (mem_erase.mpr ⟨zu, hz⟩ : z ∈ Q.erase u) (x := x)
      have q2 := W.dgTot (x := x) (T := (Q.erase u).erase z)
        (fun m => xQ (mem_of_mem_erase (mem_of_mem_erase m)))
      rw [card_erase_of_mem (mem_erase.mpr ⟨zu, hz⟩), card_erase_of_mem hu, cQ] at q2
      omega
    omega
  have v1 := side v hv vu sv
  have w1 := side w hw wu sw
  have RQ : ({u, v, w} : S) ⊆ Q :=
    insert_subset hu (insert_subset hv (singleton_subset_iff.mpr hw))
  have c3 : ({u, v, w} : S).card = 3 := card_eq_three.mpr ⟨u, v, w, vu.symm, wu.symm, vw, rfl⟩
  have tot := W.sums RQ
  rw [sum_insert (by simp [vu.symm, wu.symm]), sum_pair vw, u0, a5] at tot
  have xu1 := x1 u hu
  have low : ∀ i ∈ Q \ {u, v, w}, dg W.a i (Q.erase i) ≤ 1 + W.a {x, u} := by
    intro i hi
    simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hi
    obtain ⟨iQ, iu, iv, iw⟩ := hi
    have l := W.lose cQ iQ hu iu u0
    obtain ⟨-, -, ex, c6, h1, h2, h3⟩ := rep i iQ
    have g := W.good _ c6 ex
    have k := bnd i iQ
    have xi := x1 i iQ
    have k2 : W.a {x, i} = 1 := by
      have xQ : x ∉ Q := fun m => (rep u hu).2.1 (mem_erase.mpr ⟨(rep u hu).1, m⟩)
      have k1 := dgE W.a hu (x := x)
      have q1 := dgE W.a (mem_erase.mpr ⟨iu, iQ⟩ : i ∈ Q.erase u) (x := x)
      have q2 := W.dgTot (x := x) (T := (Q.erase u).erase i)
        (fun m => xQ (mem_of_mem_erase (mem_of_mem_erase m)))
      rw [card_erase_of_mem (mem_erase.mpr ⟨iu, iQ⟩), card_erase_of_mem hu, cQ] at q2
      omega
    rcases (show W.a {x, u} = 0 ∨ W.a {x, u} = 1 by omega) with z | z
    · have := W.loseTwo cQ iQ hu hv iu iv vu.symm u0 (by omega)
      omega
    · omega
  have := sum_le_card_nsmul _ _ _ low
  rw [card_sdiff_of_subset RQ, cQ, c3, nsmul_eq_mul] at this
  simp at this
  omega

/-- Two disjoint s-edges uv, pq and more than five y-edges: some further point
is joined by y to all of u, v, p, q. -/
theorem matching (M : W.Major) {Q : S} (cQ : Q.card = 6) (e : Q ∉ W.Ex) (sQ : nE W.s Q = 2)
    {u v p q : V} (sub : ({u, v, p, q} : S) ⊆ Q) (uv : u ≠ v) (up : u ≠ p) (uq : u ≠ q)
    (vp : v ≠ p) (vq : v ≠ q) (pq : p ≠ q) (s1 : W.s {u, v} = 1) (s2 : W.s {p, q} = 1)
    (bad : ¬ nE W.y Q ≤ 5) :
    ∃ t ∈ Q, t ∉ ({u, v, p, q} : S) ∧ ∀ i ∈ ({u, v, p, q} : S), W.y {t, i} = 1 := by
  have g := (W.good Q cQ e).resolve_right bad
  have cF : ({u, v, p, q} : S).card = 4 := by
    rw [card_insert_of_notMem (by simp [uv, up, uq]), card_insert_of_notMem (by simp [vp, vq]),
      card_pair pq]
  obtain ⟨x, X, X6, Xd, x1, rep⟩ := W.replace cQ
  have tQ := W.fullTot cQ
  have partner : ∀ i ∈ ({u, v, p, q} : S), ∃ j ∈ ({u, v, p, q} : S), i ≠ j ∧ W.s {i, j} = 1 := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact ⟨v, by simp, uv, s1⟩
    · exact ⟨u, by simp, uv.symm, by rwa [pair_comm]⟩
    · exact ⟨q, by simp, pq, s2⟩
    · exact ⟨p, by simp, pq.symm, by rwa [pair_comm]⟩
  have main : ∀ i ∈ ({u, v, p, q} : S), 9 + dg W.a i (Q.erase i) + W.a {x, i} ≤ nE W.a Q + X := by
    intro i hi
    obtain ⟨j, hj, ij, sj⟩ := partner i hi
    obtain ⟨-, xw, ex, c6, h1, h2, h3⟩ := rep i (sub hi)
    have h4 := edge_le (g := W.s) (i := i) (mem_erase.mpr ⟨ij.symm, sub hj⟩)
    have h5 : nE W.y (insert x (Q.erase i)) ≤ 5 := by
      rcases (show nE W.s (insert x (Q.erase i)) = 0 ∨ nE W.s (insert x (Q.erase i)) = 1 by
        omega) with z | z
      · exact M _ ⟨c6, z, ex⟩
      · exact W.one M c6 ex z
    omega
  have bnd : ∀ i ∈ Q, X ≤ 5 + W.a {x, i} := by
    intro i hi
    have k1 := dgE W.a hi (x := x)
    have k2 := W.dgTot (rep i hi).2.1
    rw [card_erase_of_mem hi, cQ] at k2
    omega
  obtain ⟨r, t, rt, hR⟩ := card_eq_two.mp
    (show (Q \ {u, v, p, q}).card = 2 by rw [card_sdiff_of_subset sub, cQ, cF])
  have rR : r ∈ Q \ {u, v, p, q} := hR ▸ by simp
  have tR : t ∈ Q \ {u, v, p, q} := hR ▸ by simp
  obtain ⟨rQ, rF⟩ := mem_sdiff.mp rR
  obtain ⟨tQ', tF⟩ := mem_sdiff.mp tR
  -- s-edges occur only inside the four points
  have sF : ∀ z ∈ Q, z ∉ ({u, v, p, q} : S) → dg W.s z (Q.erase z) = 0 := by
    intro z hz zF
    have h1 := nE_erase W.s hz
    have sub' : ({u, v, p, q} : S) ⊆ Q.erase z := fun i hi =>
      mem_erase.mpr ⟨fun h => zF (h ▸ hi), sub hi⟩
    have h2 := nE_mono W.s sub'
    have h3 : 2 ≤ nE W.s {u, v, p, q} := by
      rw [nE_insert _ (by simp [uv, up, uq]), nE_insert _ (by simp [vp, vq]),
        nE_insert _ (by simp [pq])]
      have h4 := edge_le (g := W.s) (i := u) (j := v) (T := {v, p, q}) (by simp)
      have h5 := edge_le (g := W.s) (i := p) (j := q) (T := {q}) (by simp)
      omega
    omega
  -- a point with five a-edges leaves the other one as the center of y
  have finish : ∀ r t : V, r ∈ Q → r ∉ ({u, v, p, q} : S) → t ∈ Q → t ∉ ({u, v, p, q} : S) →
      r ≠ t → dg W.a r (Q.erase r) = 5 →
      ∃ t ∈ Q, t ∉ ({u, v, p, q} : S) ∧ ∀ i ∈ ({u, v, p, q} : S), W.y {t, i} = 1 := by
    intro r t rQ rF tQ' tF rt h5
    refine ⟨t, tQ', tF, fun i hi => ?_⟩
    have ir : i ≠ r := fun h => rF (h ▸ hi)
    have it : i ≠ t := fun h => tF (h ▸ hi)
    have d := W.degTot cQ rQ
    have h1 : W.a {i, r} = 1 := by
      have l1 := edge_le (g := W.y) (i := r) (mem_erase.mpr ⟨ir, sub hi⟩)
      have l2 := edge_le (g := W.s) (i := r) (mem_erase.mpr ⟨ir, sub hi⟩)
      have l3 := W.tot r i ir.symm
      rw [pair_comm i r]; omega
    have h2 := dgE W.a (mem_erase.mpr ⟨ir.symm, rQ⟩ : r ∈ Q.erase i) (x := i)
    have h3 := edge_le (g := W.a) (i := i) (mem_erase.mpr ⟨rt.symm, mem_erase.mpr ⟨it.symm, tQ'⟩⟩)
    have h4 := main i hi
    have h6 := bnd i (sub hi)
    have h7 := edge_le (g := W.s) (i := t) (mem_erase.mpr ⟨it, sub hi⟩)
    have h8 := sF t tQ' tF
    have h9 := W.tot t i it.symm
    rw [pair_comm i t] at h3
    omega
  have tot := W.sums sub
  rw [hR, sum_pair rt] at tot
  have dr := W.degTot cQ rQ
  have dt := W.degTot cQ tQ'
  have low : ∀ i ∈ ({u, v, p, q} : S), dg W.a i (Q.erase i) ≤ 1 := by
    intro i hi
    have := main i hi
    have := bnd i (sub hi)
    omega
  have low4 := sum_le_card_nsmul _ _ _ low
  rw [cF, nsmul_eq_mul] at low4
  simp only [Nat.cast_ofNat, mul_one] at low4
  -- a(Q) = 5
  have a5 : nE W.a Q = 5 := by
    by_contra ne
    have z : ∀ i ∈ ({u, v, p, q} : S), dg W.a i (Q.erase i) = 0 := by
      intro i hi
      have := main i hi
      have := bnd i (sub hi)
      omega
    have h1 := W.loseTwo cQ rQ (sub (by simp : u ∈ _)) (sub (by simp : v ∈ _))
      (fun h => rF (h ▸ by simp)) (fun h => rF (h ▸ by simp)) uv (z u (by simp)) (z v (by simp))
    have h2 := W.loseTwo cQ tQ' (sub (by simp : u ∈ _)) (sub (by simp : v ∈ _))
      (fun h => tF (h ▸ by simp)) (fun h => tF (h ▸ by simp)) uv (z u (by simp)) (z v (by simp))
    have := main u (by simp)
    have := bnd u (sub (by simp))
    rw [sum_eq_zero z] at tot
    omega
  by_cases h5 : dg W.a r (Q.erase r) = 5
  · exact finish r t rQ rF tQ' tF rt h5
  by_cases h6 : dg W.a t (Q.erase t) = 5
  · exact finish t r tQ' tF rQ rF rt.symm h6
  exfalso
  have X6' : X = 6 := by
    by_contra ne
    have h0 : ∀ i ∈ ({u, v, p, q} : S), dg W.a i (Q.erase i) + W.a {x, i} ≤ X - 4 := by
      intro i hi
      have := main i hi
      omega
    have h1 := sum_le_card_nsmul _ _ _ h0
    rw [cF, nsmul_eq_mul, sum_add_distrib] at h1
    simp only [Nat.cast_ofNat] at h1
    have h2 : dg W.a x Q = ∑ i ∈ Q \ {u, v, p, q}, W.a {x, i} + ∑ i ∈ {u, v, p, q}, W.a {x, i} :=
      (dg_def _ _ _).trans (sum_sdiff sub).symm
    rw [hR, sum_pair rt] at h2
    have := x1 r rQ
    have := x1 t tQ'
    have := main u (by simp)
    omega
  have last : ∀ z ∈ Q, z ∉ ({u, v, p, q} : S) → dg W.a z (Q.erase z) ≠ 5 →
      dg W.a z (Q.erase z) ≤ 2 := by
    intro z hz zF ne
    obtain ⟨-, xw, ex, c6, h1, h2, h3⟩ := rep z hz
    have g := W.good _ c6 ex
    have := sF z hz zF
    have := W.degTot cQ hz
    have := x1 z hz
    have := bnd z hz
    omega
  have := last r rQ rF h5
  have := last t tQ' tF h6
  omega

end World
end Common
