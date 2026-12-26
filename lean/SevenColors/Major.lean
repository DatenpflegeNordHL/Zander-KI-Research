/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Edges

/-! The majority color is the same on every good
six-set without s-edges.  Adjacent six-sets are compared through one fresh
point; longer distances use nine exchanges, or a detour at distance two. -/

open Finset
namespace Common
open scoped Classical
namespace World
variable (W : World)

/-- Good six-set without s-edges. -/
def Clean (Q : S) : Prop := Q.card = 6 ∧ nE W.s Q = 0 ∧ Q ∉ W.Ex

private theorem adjA {P : S} (cP : P.card = 5) {v x : V} (vP : v ∉ P) (xP : x ∉ P)
    (vx : v ≠ x) (sP : nE W.s P = 0) (sx : dg W.s x P = 0) (sv : dg W.s v P = 0)
    (sxv : W.s {x, v} = 0) (aP : nE W.a P = 5) (ax : dg W.y x P = 0) (yv : dg W.a v P = 0)
    (ex : ∀ i ∈ P, insert x (insert v (P.erase i)) ∉ W.Ex) : False := by
  have key : ∀ i ∈ P, dg W.a i (P.erase i) ≥ 4 * W.y {x, v} ∧
      dg W.y i (P.erase i) ≥ 4 * W.a {x, v} := by
    intro i hi
    have vi : v ∉ P.erase i := fun m => vP (mem_of_mem_erase m)
    have xi : x ∉ insert v (P.erase i) := by
      rw [mem_insert]; rintro (e | m)
      · exact vx e.symm
      · exact xP (mem_of_mem_erase m)
    have xi' : x ∉ P.erase i := fun m => xP (mem_of_mem_erase m)
    have c4 : (P.erase i).card = 4 := by rw [card_erase_of_mem hi, cP]
    have g := W.good _ (by rw [card_insert_of_notMem xi, card_insert_of_notMem vi, c4]) (ex i hi)
    rw [nE_insert _ xi, nE_insert _ vi, nE_insert _ xi, nE_insert _ vi,
      dg_insert _ _ vi, dg_insert _ _ vi] at g
    have t1 := W.dgTot vi
    have t2 := W.dgTot xi'
    have t3 := W.dgTot (notMem_erase i P)
    have t4 := W.nTot P
    rw [cP, show Nat.choose 5 2 = 10 by decide] at t4
    rw [c4] at t1 t2 t3
    have e1 := nE_erase W.a hi
    have e2 := nE_erase W.y hi
    have m1 := dg_mono W.a v (erase_subset i P)
    have m2 := dg_mono W.y x (erase_subset i P)
    have m3 := dg_mono W.s v (erase_subset i P)
    have m4 := dg_mono W.s x (erase_subset i P)
    have m5 := nE_mono W.s (erase_subset i P)
    have e3 := nE_erase W.s hi
    have t5 := W.tot x v vx.symm
    rcases (show W.a {x, v} = 0 ∨ W.a {x, v} = 1 by omega) with h | h
    · constructor <;> omega
    · constructor <;> omega
  have h1 := handshake W.a P
  have h2 := handshake W.y P
  have s1 := sum_le_sum fun i hi => (key i hi).1
  have s2 := sum_le_sum fun i hi => (key i hi).2
  simp only [sum_const, cP, nsmul_eq_mul, Nat.cast_id] at s1 s2
  have t4 := W.nTot P
  rw [cP, show Nat.choose 5 2 = 10 by decide] at t4
  have t5 := W.tot x v vx.symm
  omega

/-- Clean good six-sets that differ in one point have the same majority. -/
theorem adjacent {P : S} (cP : P.card = 5) {u v : V} (uP : u ∉ P) (vP : v ∉ P)
    (hu : W.Clean (insert u P)) (hv : W.Clean (insert v P))
    (yu : nE W.y (insert u P) ≤ 5) (av : nE W.a (insert v P) ≤ 5) : False := by
  obtain ⟨-, su, eu⟩ := hu
  obtain ⟨-, sv, ev⟩ := hv
  rw [nE_insert _ uP] at su yu
  rw [nE_insert _ vP] at sv av
  have t := W.nTot P
  rw [cP, show Nat.choose 5 2 = 10 by decide] at t
  have tu := W.dgTot uP
  have tv := W.dgTot vP
  rw [cP] at tu tv
  obtain ⟨x, xU, sx, ex⟩ := W.fresh (insert u (insert v P)) (by
    have := card_insert_le u (insert v P)
    have := card_insert_le v P
    omega)
  simp only [mem_insert, not_or] at xU
  obtain ⟨xu, xv, xP⟩ := xU
  have sub : P ⊆ insert u (insert v P) := (subset_insert _ _).trans (subset_insert _ _)
  have sxP : dg W.s x P = 0 := by have := dg_mono W.s x sub; omega
  have pt : ∀ i ∈ insert u (insert v P), W.s {x, i} = 0 := by
    intro i hi
    have := single_le_sum (f := fun i => W.s {x, i}) (fun _ _ => Nat.zero_le _) hi
    unfold dg at sx
    omega
  have tx := W.dgTot xP
  rw [cP] at tx
  have g := W.good (insert x P) (by rw [card_insert_of_notMem xP, cP]) (ex P sub)
  rw [nE_insert _ xP, nE_insert _ xP] at g
  rcases g with g | g
  · -- x behaves like v; compare with u in the swapped world
    refine W.swap.adjA cP uP xP (Ne.symm xu) (by change nE W.s P = 0; omega) sxP
      (by change dg W.s u P = 0; omega) (pt u (by simp)) (by change nE W.y P = 5; omega)
      (by change dg W.a x P = 0; omega) (by change dg W.y u P = 0; omega) ?_
    intro i _
    exact ex _ (insert_subset_insert _ ((erase_subset _ _).trans (subset_insert _ _)))
  · refine W.adjA cP vP xP (Ne.symm xv) (by omega) sxP
      (by omega) (pt v (by simp)) (by omega) (by omega) (by omega) ?_
    intro i _
    exact ex _ ((insert_subset_insert _ (erase_subset _ _)).trans (subset_insert _ _))

theorem clean_sub {M Q : S} (hM : nE W.s M = 0) (QM : Q ⊆ M) (c : Q.card = 6)
    (e : Q ∉ W.Ex) : W.Clean Q := ⟨c, by have := nE_mono W.s QM; omega, e⟩

/-- Majority a passes to a clean good neighbour. -/
theorem step {Q : S} {i x : V} (hQ : W.Clean Q) (yQ : nE W.y Q ≤ 5) (hi : i ∈ Q)
    (hx : x ∉ Q) (hR : W.Clean (insert x (Q.erase i))) :
    nE W.y (insert x (Q.erase i)) ≤ 5 := by
  rcases W.good _ hR.1 hR.2.2 with g | g
  · exfalso
    have e : insert i (Q.erase i) = Q := insert_erase hi
    exact W.adjacent (P := Q.erase i) (by rw [card_erase_of_mem hi, hQ.1]) (notMem_erase i Q)
      (fun m => hx (mem_of_mem_erase m)) (by rwa [e]) hR (by rwa [e]) g
  · exact g

theorem connected {M : S} (cM : M.card = 13) (hM : nE W.s M = 0) :
    ∀ r : ℕ, ∀ Q R : S, Q ⊆ M → R ⊆ M → W.Clean Q → W.Clean R → (R \ Q).card = r →
      nE W.y Q ≤ 5 → nE W.y R ≤ 5 := by
  intro r
  induction r with
  | zero =>
    intro Q R _ _ hQ hR c y
    have : R = Q := eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp c))
      (by rw [hQ.1, hR.1])
    rwa [this]
  | succ r ih =>
    intro Q R QM RM hQ hR c y
    have c' : (Q \ R).card = r + 1 := by
      rw [← c]; exact card_sdiff_comm (by rw [hQ.1, hR.1])
    have cardx : ∀ i ∈ Q, ∀ x, x ∉ Q → (insert x (Q.erase i)).card = 6 := by
      intro i hi x hx
      rw [card_insert_of_notMem (fun m => hx (mem_of_mem_erase m)), card_erase_of_mem hi, hQ.1]
    have subx : ∀ i, ∀ x ∈ M, insert x (Q.erase i) ⊆ M := fun i x hx =>
      insert_subset hx ((erase_subset _ _).trans QM)
    -- a good direct exchange lowers the distance
    by_cases ok : ∃ i ∈ Q \ R, ∃ x ∈ R \ Q, insert x (Q.erase i) ∉ W.Ex
    · obtain ⟨i, hi, x, hx, ne⟩ := ok
      obtain ⟨iQ, iR⟩ := mem_sdiff.mp hi
      obtain ⟨xR, xQ⟩ := mem_sdiff.mp hx
      have hN := W.clean_sub hM (subx i x (RM xR)) (cardx i iQ x xQ) ne
      refine ih _ R (subx i x (RM xR)) RM hN hR ?_ (W.step hQ y iQ xQ hN)
      have : R \ insert x (Q.erase i) = (R \ Q).erase x := by
        ext z
        simp only [mem_sdiff, mem_insert, mem_erase]
        constructor
        · rintro ⟨h1, h2⟩
          push Not at h2
          exact ⟨h2.1, h1, fun zq => h2.2 (fun e => iR (e ▸ h1)) zq⟩
        · rintro ⟨h1, h2, h3⟩
          exact ⟨h2, by rintro (e | ⟨_, e⟩); exacts [h1 e, h3 e]⟩
      rw [this, card_erase_of_mem hx, c]; rfl
    push Not at ok
    -- all direct exchanges are exceptional
    let f : V × V → S := fun z => insert z.2 (Q.erase z.1)
    have inj : Set.InjOn f ((Q \ R) ×ˢ (R \ Q) : Finset (V × V)) := by
      rintro ⟨i, x⟩ h ⟨j, z⟩ k e
      obtain ⟨h1, h2⟩ := mem_product.mp h
      obtain ⟨k1, k2⟩ := mem_product.mp k
      simp only [mem_sdiff] at h1 h2 k1 k2
      have e : insert x (Q.erase i) = insert z (Q.erase j) := e
      have xz : x = z := by
        have : x ∈ insert z (Q.erase j) := e ▸ mem_insert_self _ _
        rcases mem_insert.mp this with q | q
        · exact q
        · exact absurd (mem_of_mem_erase q) h2.2
      have ij : i = j := by
        by_contra ne
        have : i ∈ insert x (Q.erase i) := e ▸ mem_insert_of_mem (mem_erase.mpr ⟨ne, h1.1⟩)
        rcases mem_insert.mp this with q | q
        · exact h2.2 (q ▸ h1.1)
        · exact (mem_erase.mp q).1 rfl
      rw [xz, ij]
    let D := ((Q \ R) ×ˢ (R \ Q)).image f
    have cD : D.card = (r + 1) * (r + 1) := by
      rw [card_image_of_injOn inj, card_product, c, c']
    have DE : D ⊆ W.Ex := by
      intro s hs
      obtain ⟨⟨i, x⟩, h, rfl⟩ := mem_image.mp hs
      obtain ⟨h1, h2⟩ := mem_product.mp h
      exact ok i h1 x h2
    have le := (card_le_card DE).trans W.exc
    rw [cD] at le
    have r1 : r ≤ 1 := by by_contra h; have : 2 ≤ r := by omega
                          nlinarith
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
    · -- distance one: R itself is the direct exchange
      obtain ⟨i, hi⟩ := card_eq_one.mp c'
      obtain ⟨x, hx⟩ := card_eq_one.mp c
      have iQ : i ∈ Q \ R := hi ▸ mem_singleton_self i
      have xR : x ∈ R \ Q := hx ▸ mem_singleton_self x
      have e : insert x (Q.erase i) = R := by
        refine eq_of_subset_of_card_le (insert_subset (mem_sdiff.mp xR).1 ?_) (by
          rw [cardx i (mem_sdiff.mp iQ).1 x (mem_sdiff.mp xR).2, hR.1])
        intro z hz
        obtain ⟨h1, h2⟩ := mem_erase.mp hz
        by_contra zR
        exact h1 (mem_singleton.mp (hi ▸ mem_sdiff.mpr ⟨h2, zR⟩))
      exact absurd (ok i iQ x xR) (e ▸ hR.2.2)
    · -- distance two: detour through an outside point of M
      obtain ⟨i, j, ij, hi⟩ := card_eq_two.mp c'
      obtain ⟨p, q, pq, hp⟩ := card_eq_two.mp c
      have iQ : i ∈ Q \ R := hi ▸ by simp
      have jQ : j ∈ Q \ R := hi ▸ by simp
      have pR : p ∈ R \ Q := hp ▸ by simp
      have qR : q ∈ R \ Q := hp ▸ by simp
      obtain ⟨iQ, iR⟩ := mem_sdiff.mp iQ
      obtain ⟨jQ, jR⟩ := mem_sdiff.mp jQ
      obtain ⟨pR, pQ⟩ := mem_sdiff.mp pR
      obtain ⟨qR, qQ⟩ := mem_sdiff.mp qR
      -- candidates x
      let Z := M \ (Q ∪ R)
      have cZ : 5 ≤ Z.card := by
        have h1 := card_union_add_card_inter Q R
        have h2 := card_sdiff_add_card_inter Q R
        have h3 := card_sdiff_of_subset (union_subset QM RM)
        rw [hQ.1, hR.1] at *
        change 5 ≤ (M \ (Q ∪ R)).card
        rw [h3, cM]
        omega
      have rest : (W.Ex \ D).card ≤ 1 := by
        rw [card_sdiff_of_subset DE, cD]; have := W.exc; omega
      -- the two detour sets for x
      let A := fun x => insert x (Q.erase j)
      let B := fun x => insert x (R.erase q)
      have key : ∃ x ∈ Z, A x ∉ W.Ex ∧ B x ∉ W.Ex := by
        by_contra! no
        have : ∀ x ∈ Z, ∃ E ∈ W.Ex \ D, E \ (Q ∪ R) = {x} := by
          intro x hx
          obtain ⟨xM, xn⟩ := mem_sdiff.mp hx
          have xn' := xn
          rw [mem_union, not_or] at xn'
          have aux : ∀ T : S, T ⊆ Q ∪ R → insert x T \ (Q ∪ R) = {x} := by
            intro T hT
            rw [insert_sdiff_of_notMem _ xn, sdiff_eq_empty_iff_subset.mpr hT]; rfl
          have nD : ∀ T : S, insert x T ∉ D := by
            intro T hT
            obtain ⟨⟨i', x'⟩, h, e⟩ := mem_image.mp hT
            obtain ⟨h1, h2⟩ := mem_product.mp h
            have : x ∈ insert x' (Q.erase i') := by
              have e : insert x' (Q.erase i') = insert x T := e
              rw [e]; exact mem_insert_self _ _
            rcases mem_insert.mp this with g | g
            · exact xn'.2 (g ▸ (mem_sdiff.mp h2).1)
            · exact xn'.1 (mem_of_mem_erase g)
          by_cases hA : A x ∉ W.Ex
          · exact ⟨B x, mem_sdiff.mpr ⟨no x hx hA, nD _⟩,
              aux _ ((erase_subset _ _).trans subset_union_right)⟩
          · exact ⟨A x, mem_sdiff.mpr ⟨not_not.mp hA, nD _⟩,
              aux _ ((erase_subset _ _).trans subset_union_left)⟩
        choose! E hE eE using this
        have := card_le_card_of_injOn E (fun x hx => hE x hx) (by
          intro x hx z hz e
          have h := eE x hx
          rw [e, eE z hz] at h
          exact (singleton_injective h).symm)
        omega
      obtain ⟨x, hx, gA, gB⟩ := key
      obtain ⟨xM, xn⟩ := mem_sdiff.mp hx
      rw [mem_union, not_or] at xn
      have hA := W.clean_sub hM (subx j x xM) (cardx j jQ x xn.1) gA
      have yA := W.step hQ y jQ xn.1 hA
      have hB : W.Clean (B x) := W.clean_sub hM
        (insert_subset xM ((erase_subset _ _).trans RM))
        (by change (insert x (R.erase q)).card = 6
            rw [card_insert_of_notMem (fun m => xn.2 (mem_of_mem_erase m)),
              card_erase_of_mem qR, hR.1]) gB
      have pj : p ≠ j := fun e => pQ (e ▸ jQ)
      have xi : x ≠ i := fun e => xn.1 (e ▸ iQ)
      have xp : x ≠ p := fun e => xn.2 (e ▸ pR)
      have inR : ∀ z, z ∈ R ↔ (z ∈ Q ∧ z ≠ i ∧ z ≠ j) ∨ z = p ∨ z = q := by
        intro z
        have h1 : z ∈ Q \ R ↔ z = i ∨ z = j := by rw [hi]; simp
        have h2 : z ∈ R \ Q ↔ z = p ∨ z = q := by rw [hp]; simp
        rw [mem_sdiff] at h1 h2
        tauto
      have eB : insert p ((A x).erase i) = B x := by
        ext z
        change z ∈ insert p ((insert x (Q.erase j)).erase i) ↔ z ∈ insert x (R.erase q)
        simp only [mem_insert, mem_erase, inR]
        constructor
        · rintro (rfl | ⟨h1, rfl | ⟨h2, h3⟩⟩)
          · exact Or.inr ⟨pq, Or.inr (Or.inl rfl)⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨fun e => qQ (e ▸ h3), Or.inl ⟨h3, h1, h2⟩⟩
        · rintro (rfl | ⟨h1, ⟨h2, h3, h4⟩ | rfl | h⟩)
          · exact Or.inr ⟨xi, Or.inl rfl⟩
          · exact Or.inr ⟨h3, Or.inr ⟨h4, h2⟩⟩
          · exact Or.inl rfl
          · exact absurd h h1
      have yB : nE W.y (B x) ≤ 5 := by
        have := W.step hA yA (i := i) (x := p)
          (mem_insert_of_mem (mem_erase.mpr ⟨ij, iQ⟩))
          (by rw [mem_insert, not_or]; exact ⟨Ne.symm xp, fun m => pQ (mem_of_mem_erase m)⟩)
          (eB ▸ hB)
        rwa [show insert p ((insert x (Q.erase j)).erase i) = B x from eB] at this
      have eR : insert q ((B x).erase x) = R := by
        change insert q ((insert x (R.erase q)).erase x) = R
        rw [erase_insert (fun m => xn.2 (mem_of_mem_erase m)), insert_erase qR]
      have := W.step hB yB (i := x) (x := q) (mem_insert_self _ _)
        (by change q ∉ insert x (R.erase q)
            rw [mem_insert, not_or]; exact ⟨fun e => xn.2 (e ▸ qR), notMem_erase _ _⟩)
        (eR.symm ▸ hR)
      rwa [eR] at this

end World
end Common
