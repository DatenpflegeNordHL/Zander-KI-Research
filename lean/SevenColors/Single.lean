/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Cores

/-! Thin five-sets with exactly one s-edge uv.  Outside uv we
keep only the points without s-edges to u and v.  The remaining triples are
counted through points joined to both u and v by y, or, if there are none,
through pairs that determine their triple. -/

open Finset
namespace Common
open scoped Classical
namespace World
variable (W : World)

/-- Points outside uv with an s-edge to u or v. -/
noncomputable def nbr (u v : V) : S := (univ \ {u, v}).filter (fun w => W.s {w, u} + W.s {w, v} ≠ 0)
/-- Points outside uv without s-edges to u and v. -/
noncomputable def far (u v : V) : S := (univ \ {u, v}).filter (fun w => W.s {w, u} + W.s {w, v} = 0)
def del (u v w : V) : ℕ := W.y {w, u} + W.y {w, v}
noncomputable def wt (u v : V) (Z : S) : ℕ := ∑ i ∈ Z, W.del u v i + nE W.y Z

/-- The triples to be counted. -/
noncomputable def trip (u v : V) : Finset S :=
  (powersetCard 3 (W.far u v)).filter (fun Z => nE W.s Z = 0 ∧
    nE W.a (insert u (insert v Z)) ≤ 5 ∧ W.Free (insert u (insert v Z)))

theorem mem_far {u v w : V} : w ∈ W.far u v ↔ (w ≠ u ∧ w ≠ v) ∧ W.s {w, u} = 0 ∧ W.s {w, v} = 0 := by
  unfold far
  rw [mem_filter, mem_sdiff, mem_insert, mem_singleton, not_or, Nat.add_eq_zero_iff]
  simp only [mem_univ, true_and, ne_eq]

theorem mem_trip {u v : V} {Z : S} : Z ∈ W.trip u v ↔ (Z ⊆ W.far u v ∧ Z.card = 3) ∧
    nE W.s Z = 0 ∧ nE W.a (insert u (insert v Z)) ≤ 5 ∧ W.Free (insert u (insert v Z)) := by
  unfold trip; rw [mem_filter, mem_powersetCard]

theorem wt_insert (u v : V) {c : V} {P : S} (h : c ∉ P) :
    W.wt u v (insert c P) = W.wt u v P + (W.del u v c + dg W.y c P) := by
  unfold wt; rw [sum_insert h, nE_insert _ h]; omega

section
variable {W} {u v : V} (uv : u ≠ v) (suv : W.s {u, v} = 1)
include uv suv

theorem five_of {Z : S} (hZ : Z ⊆ W.far u v) (cZ : Z.card = 3) :
    (insert u (insert v Z)).card = 5 ∧ u ∉ insert v Z ∧ v ∉ Z ∧
    nE W.y (insert u (insert v Z)) = W.wt u v Z ∧
    nE W.s (insert u (insert v Z)) = 1 + nE W.s Z := by
  have vZ : v ∉ Z := fun h => ((W.mem_far.mp (hZ h)).1.2 rfl).elim
  have uZ : u ∉ Z := fun h => ((W.mem_far.mp (hZ h)).1.1 rfl).elim
  have uvZ : u ∉ insert v Z := by simp [uv, uZ]
  refine ⟨by rw [card_insert_of_notMem uvZ, card_insert_of_notMem vZ, cZ], uvZ, vZ, ?_, ?_⟩
  · rw [nE_insert _ uvZ, nE_insert _ vZ, dg_insert _ _ vZ]
    have : W.y {u, v} = 0 := by have := W.tot u v uv; omega
    unfold wt del
    rw [sum_add_distrib, this, dg_def, dg_def]
    simp only [pair_comm u, pair_comm v]
    omega
  · rw [nE_insert _ uvZ, nE_insert _ vZ, dg_insert _ _ vZ, suv]
    have h1 : dg W.s v Z = 0 := (dg_def _ _ _).trans <| sum_eq_zero fun i hi => by
      rw [pair_comm]; exact (W.mem_far.mp (hZ hi)).2.2
    have h2 : dg W.s u Z = 0 := (dg_def _ _ _).trans <| sum_eq_zero fun i hi => by
      rw [pair_comm]; exact (W.mem_far.mp (hZ hi)).2.1
    omega

theorem wt_ge {Z : S} (hZ : Z ∈ W.trip u v) : 4 ≤ W.wt u v Z := by
  obtain ⟨⟨h1, h2⟩, h3, h4, -⟩ := W.mem_trip.mp hZ
  obtain ⟨c, -, -, h5, h6⟩ := five_of uv suv h1 h2
  have := W.nTot (insert u (insert v Z))
  rw [c, show Nat.choose 5 2 = 10 by decide] at this
  omega

/-- Adding a point with at most one s-edge into the triple. -/
theorem extend (M : W.Major) {Z : S} (hZ : Z ∈ W.trip u v) {x : V} (hx : x ∈ W.far u v)
    (xZ : x ∉ Z) (sx : dg W.s x Z ≤ 1) :
    W.wt u v Z + (W.del u v x + dg W.y x Z) ≤ 5 ∨
    (dg W.s x Z = 1 ∧ ∃ t ∈ Z, W.del u v t = 2 ∧ W.y {t, x} = 1) := by
  obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := W.mem_trip.mp hZ
  obtain ⟨c, uvZ, vZ, h6, h7⟩ := five_of uv suv h1 h2
  obtain ⟨⟨xu, xv⟩, su, sv⟩ := W.mem_far.mp hx
  have xT : x ∉ insert u (insert v Z) := by simp [xu, xv, xZ]
  have c6 : (insert x (insert u (insert v Z))).card = 6 := by rw [card_insert_of_notMem xT, c]
  have ne : insert x (insert u (insert v Z)) ∉ W.Ex := fun m => h5 _ m (subset_insert _ _)
  have sQ := nE_insert W.s xT
  have yQ := nE_insert W.y xT
  rw [dg_insert _ _ uvZ, dg_insert _ _ vZ] at sQ yQ
  have yQ' : nE W.y (insert x (insert u (insert v Z))) =
      W.wt u v Z + (W.del u v x + dg W.y x Z) := by unfold del; omega
  rcases (show dg W.s x Z = 0 ∨ dg W.s x Z = 1 by omega) with e | e
  · left; rw [← yQ']; exact W.one M c6 ne (by omega)
  by_cases y5 : nE W.y (insert x (insert u (insert v Z))) ≤ 5
  · left; rw [← yQ']; exact y5
  right
  refine ⟨e, ?_⟩
  obtain ⟨q, qZ, hq⟩ : ∃ q ∈ Z, W.s {x, q} ≠ 0 := by
    by_contra! no
    rw [dg_def, sum_eq_zero no] at e; omega
  have xq : x ≠ q := fun h => xZ (h ▸ qZ)
  obtain ⟨⟨qu, qv⟩, -⟩ := W.mem_far.mp (h1 qZ)
  obtain ⟨t, tQ, tF, ty⟩ := W.matching M c6 ne (by omega) (u := u) (v := v) (p := x) (q := q)
    (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢
        rcases hz with rfl | rfl | rfl | rfl <;> simp [qZ])
    uv xu.symm qu.symm xv.symm qv.symm xq suv (by have := W.tot x q xq; omega) y5
  simp only [mem_insert, mem_singleton, not_or] at tQ tF
  refine ⟨t, by tauto, ?_, ty x (by simp)⟩
  unfold del; rw [ty u (by simp), ty v (by simp)]

set_option maxHeartbeats 1000000 in
/-- No point is joined to both u and v: every pair is used at most once. -/
theorem trip_none (M : W.Major) (none : ∀ w ∈ W.far u v, W.del u v w ≠ 2) :
    (W.trip u v).card * 2 ≤ ((W.far u v).card).choose 2 := by
  have del1 : ∀ w ∈ W.far u v, W.del u v w ≤ 1 := by
    intro w hw
    obtain ⟨⟨h1, h2⟩, -⟩ := W.mem_far.mp hw
    have := none w hw
    have := W.tot w u h1
    have := W.tot w v h2
    unfold del at *; omega
  let r : S → S → Prop := fun Z P => P ⊆ Z ∧
    (W.wt u v P ≤ 2 ∨ ∀ c ∈ Z \ P, 2 ≤ W.del u v c + dg W.y c P)
  rw [← card_powersetCard, ← mul_one (powersetCard 2 _).card]
  refine card_mul_le_card_mul r ?_ ?_
  · -- two good pairs in every triple
    intro Z hZ
    have w4 := wt_ge uv suv hZ
    obtain ⟨⟨h1, h2⟩, -⟩ := W.mem_trip.mp hZ
    obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := card_eq_three.mp h2
    have da := del1 a (h1 (by simp))
    have db := del1 b (h1 (by simp))
    have dc := del1 c (h1 (by simp))
    have ta := W.tot a b ab
    have tb := W.tot a c ac
    have tc := W.tot b c bc
    have pr : ∀ i j : V, i ≠ j → W.wt u v {i, j} = W.del u v i + W.del u v j + W.y {i, j} := by
      intro i j ij
      rw [W.wt_insert u v (by simp [ij]), ← insert_empty_eq j, W.wt_insert u v (by simp),
        dg_insert _ _ (by simp), dg_def, dg_def, sum_empty, sum_empty]
      unfold wt; rw [nE_empty, sum_empty, insert_empty_eq]; omega
    have dp : ∀ i j k : V, i ≠ j → dg W.y k {i, j} = W.y {k, i} + W.y {k, j} := by
      intro i j k ij; rw [dg_def, sum_pair ij]
    have gab : (W.wt u v {a, b} ≤ 2 ∨ 2 ≤ W.del u v c + dg W.y c {a, b}) →
        {a, b} ∈ bipartiteAbove r (powersetCard 2 (W.far u v)) {a, b, c} := by
      intro h
      refine (mem_bipartiteAbove _).mpr ⟨mem_powersetCard.mpr
        ⟨fun z hz => h1 (by simp at hz ⊢; tauto), card_pair ab⟩, by intro z; simp; tauto, ?_⟩
      refine h.imp_right fun h z hz => ?_
      have : z = c := by simp at hz; tauto
      exact this ▸ h
    have gac : (W.wt u v {a, c} ≤ 2 ∨ 2 ≤ W.del u v b + dg W.y b {a, c}) →
        {a, c} ∈ bipartiteAbove r (powersetCard 2 (W.far u v)) {a, b, c} := by
      intro h
      refine (mem_bipartiteAbove _).mpr ⟨mem_powersetCard.mpr
        ⟨fun z hz => h1 (by simp at hz ⊢; tauto), card_pair ac⟩, by intro z; simp; tauto, ?_⟩
      refine h.imp_right fun h z hz => ?_
      have : z = b := by simp at hz; tauto
      exact this ▸ h
    have gbc : (W.wt u v {b, c} ≤ 2 ∨ 2 ≤ W.del u v a + dg W.y a {b, c}) →
        {b, c} ∈ bipartiteAbove r (powersetCard 2 (W.far u v)) {a, b, c} := by
      intro h
      refine (mem_bipartiteAbove _).mpr ⟨mem_powersetCard.mpr
        ⟨fun z hz => h1 (by simp at hz ⊢; tauto), card_pair bc⟩, by intro z; simp; tauto, ?_⟩
      refine h.imp_right fun h z hz => ?_
      have : z = a := by simp at hz; tauto
      exact this ▸ h
    rw [pr a b ab, dp a b c ab, pair_comm c a, pair_comm c b] at gab
    rw [pr a c ac, dp a c b ac, pair_comm b a] at gac
    rw [pr b c bc, dp b c a bc] at gbc
    have n1 : ({a, b} : S) ≠ {a, c} := by
      intro e; have : b ∈ ({a, c} : S) := e ▸ by simp
      simp at this; tauto
    have n2 : ({a, b} : S) ≠ {b, c} := by
      intro e; have : a ∈ ({b, c} : S) := e ▸ by simp
      simp at this; tauto
    have n3 : ({a, c} : S) ≠ {b, c} := by
      intro e; have : a ∈ ({b, c} : S) := e ▸ by simp
      simp at this; tauto
    rcases (show
      ((W.del u v a + W.del u v b + W.y {a, b} ≤ 2 ∨ 2 ≤ W.del u v c + (W.y {a, c} + W.y {b, c})) ∧
       (W.del u v a + W.del u v c + W.y {a, c} ≤ 2 ∨ 2 ≤ W.del u v b + (W.y {a, b} + W.y {b, c}))) ∨
      ((W.del u v a + W.del u v b + W.y {a, b} ≤ 2 ∨ 2 ≤ W.del u v c + (W.y {a, c} + W.y {b, c})) ∧
       (W.del u v b + W.del u v c + W.y {b, c} ≤ 2 ∨ 2 ≤ W.del u v a + (W.y {a, b} + W.y {a, c}))) ∨
      ((W.del u v a + W.del u v c + W.y {a, c} ≤ 2 ∨ 2 ≤ W.del u v b + (W.y {a, b} + W.y {b, c})) ∧
       (W.del u v b + W.del u v c + W.y {b, c} ≤ 2 ∨ 2 ≤ W.del u v a + (W.y {a, b} + W.y {a, c})))
      by omega) with ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩
    · exact one_lt_card.mpr ⟨_, gab h, _, gac k, n1⟩
    · exact one_lt_card.mpr ⟨_, gab h, _, gbc k, n2⟩
    · exact one_lt_card.mpr ⟨_, gac h, _, gbc k, n3⟩
  · -- a pair is good for at most one triple
    intro P hP
    have cP := (mem_powersetCard.mp hP).2
    rw [card_le_one]
    intro Z hZ R hR
    obtain ⟨hZ, PZ, gZ⟩ := (mem_bipartiteBelow _).mp hZ
    obtain ⟨hR, PR, gR⟩ := (mem_bipartiteBelow _).mp hR
    by_contra ne
    have third : ∀ {A : S}, A ∈ W.trip u v → P ⊆ A → ∃ c, c ∉ P ∧ insert c P = A := by
      intro A hA PA
      obtain ⟨c, hc⟩ := card_eq_one.mp (show (A \ P).card = 1 by
        rw [card_sdiff_of_subset PA, cP, (W.mem_trip.mp hA).1.2])
      have cA : c ∈ A \ P := hc ▸ mem_singleton_self c
      refine ⟨c, (mem_sdiff.mp cA).2, ?_⟩
      rw [insert_eq, ← hc, sdiff_union_of_subset PA]
    obtain ⟨c, cP', rfl⟩ := third hZ PZ
    obtain ⟨d, dP', rfl⟩ := third hR PR
    have cd : c ≠ d := fun e => ne (by rw [e])
    have low : ∀ {c d : V}, c ∉ P → d ∉ P → c ≠ d → insert c P ∈ W.trip u v →
        insert d P ∈ W.trip u v → W.del u v d + dg W.y d P ≤ 1 := by
      intro c d cP dP cd hc hd
      have hdf := (W.mem_trip.mp hd).1.1 (mem_insert_self d P)
      have sd := (W.mem_trip.mp hd).2.1
      rw [nE_insert _ dP] at sd
      have h4 := wt_ge uv suv hc
      have hs := W.tot d c cd.symm
      rcases extend uv suv M hc hdf (by simp [cd.symm, dP])
        (by rw [dg_insert _ _ cP]; omega) with h | ⟨-, t, ht, h2, -⟩
      · rw [dg_insert _ _ cP] at h; omega
      · exact absurd h2 (none t ((W.mem_trip.mp hc).1.1 ht))
    have l1 := low cP' dP' cd hZ hR
    have l2 := low dP' cP' cd.symm hR hZ
    have w4 := wt_ge uv suv hZ
    rw [W.wt_insert u v cP'] at w4
    rcases gZ with g | g
    · omega
    · have := g c (by simp [cP']); omega

end
end World
end Common
