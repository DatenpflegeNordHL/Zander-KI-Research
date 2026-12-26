/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Fact

/-! Five-sets without s-edges.  A thin five-set carries all
y-edges at its points, up to one point with at least three s-edges into it.
Its four or five non-isolated points form a core; cores are equal or disjoint.
This gives 20 sets per choice of the exceptional point and 60 in total. -/

open Finset
namespace Common
open scoped Classical
namespace World
variable (W : World)

/-- Five-sets with five y-edges and no y-edge leaving, except towards O. -/
def Closed (O T : S) : Prop :=
  T.card = 5 ∧ nE W.y T = 5 ∧ Disjoint T O ∧ ∀ x, x ∉ T → x ∉ O → dg W.y x T = 0

noncomputable def core (T : S) : S := T.filter (fun v => dg W.y v (T.erase v) ≠ 0)

theorem core_sub (T : S) : W.core T ⊆ T := filter_subset _ _

theorem edge_core {T : S} {i j : V} (hi : i ∈ T) (hj : j ∈ T) (ne : i ≠ j)
    (h : W.y {i, j} ≠ 0) : i ∈ W.core T := by
  refine mem_filter.mpr ⟨hi, ?_⟩
  have := edge_le (g := W.y) (i := i) (mem_erase.mpr ⟨ne.symm, hj⟩)
  omega

theorem y_le (T : S) : nE W.y T ≤ T.card.choose 2 := by have := W.nTot T; omega

theorem core_card {O T : S} (h : W.Closed O T) : 4 ≤ (W.core T).card := by
  have h1 : nE W.y T ≤ nE W.y (W.core T) := by
    unfold nE
    rw [← sum_sdiff (powersetCard_mono (W.core_sub T) :
      powersetCard 2 (W.core T) ⊆ powersetCard 2 T)]
    rw [sum_eq_zero, zero_add]
    intro p hp
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hp
    obtain ⟨pT, cp⟩ := mem_powersetCard.mp h1
    by_contra ne
    obtain ⟨i, j, ij, rfl⟩ := card_eq_two.mp cp
    apply h2
    refine mem_powersetCard.mpr ⟨insert_subset ?_ (singleton_subset_iff.mpr ?_), cp⟩
    · exact W.edge_core (pT (by simp)) (pT (by simp)) ij ne
    · exact W.edge_core (pT (by simp)) (pT (by simp)) ij.symm (by rwa [pair_comm])
  have h2 := W.y_le (W.core T)
  rw [h.2.1] at h1
  by_contra lt
  have := Nat.choose_le_choose 2 (show (W.core T).card ≤ 3 by omega)
  rw [show Nat.choose 3 2 = 3 by decide] at this
  omega

theorem edges_split {T I : S} (IT : I ⊆ T) (z : ∀ x ∈ T \ I, dg W.y x I = 0) :
    nE W.y T ≤ nE W.y I + nE W.y (T \ I) := by
  have key : ∀ J : S, J ⊆ T \ I → nE W.y (I ∪ J) ≤ nE W.y I + nE W.y J := by
    intro J
    induction J using Finset.induction_on with
    | empty => simp
    | insert x J hx ih =>
      intro sub
      have hxT := mem_sdiff.mp (sub (mem_insert_self x J))
      have h0 := ih ((subset_insert _ _).trans sub)
      have dJ : Disjoint I J := disjoint_left.mpr fun i hi hj =>
        (mem_sdiff.mp (sub (mem_insert_of_mem hj))).2 hi
      rw [union_insert, nE_insert _ (by simp [hx, hxT.2]), nE_insert _ hx]
      have : dg W.y x (I ∪ J) = dg W.y x I + dg W.y x J := by
        simp only [dg_def]; exact sum_union dJ
      rw [this, z x (sub (mem_insert_self x J))]
      omega
  have := key _ (Subset.refl _)
  rwa [union_sdiff_of_subset IT] at this

/-- A closed set meeting the core of another one has the same core. -/
theorem core_eq {O T R : S} (hT : W.Closed O T) (hR : W.Closed O R) {v : V}
    (vT : v ∈ W.core T) (vR : v ∈ R) : W.core T = W.core R := by
  have zT : ∀ x ∈ T \ R, dg W.y x R = 0 := fun x hx =>
    hR.2.2.2 x (mem_sdiff.mp hx).2 (disjoint_left.mp hT.2.2.1 (mem_sdiff.mp hx).1)
  have zR : ∀ x ∈ R \ T, dg W.y x T = 0 := fun x hx =>
    hT.2.2.2 x (mem_sdiff.mp hx).2 (disjoint_left.mp hR.2.2.1 (mem_sdiff.mp hx).1)
  have noT : ∀ x ∈ T \ R, ∀ i ∈ R, W.y {i, x} = 0 := by
    intro x hx i hi
    have := edge_le (g := W.y) (i := x) hi
    rw [zT x hx] at this
    rw [pair_comm]; omega
  have noR : ∀ x ∈ R \ T, ∀ i ∈ T, W.y {i, x} = 0 := by
    intro x hx i hi
    have := edge_le (g := W.y) (i := x) hi
    rw [zR x hx] at this
    rw [pair_comm]; omega
  have wit : ∀ {U : S} {i : V}, i ∈ W.core U → ∃ j ∈ U, i ≠ j ∧ W.y {i, j} ≠ 0 := by
    intro U i hi
    by_contra! no
    exact (mem_filter.mp hi).2 ((dg_def _ _ _).trans <| sum_eq_zero fun j hj =>
      no j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm)
  have vTT := W.core_sub T vT
  -- sizes of the intersection
  have sz := W.edges_split (T := T) (I := T ∩ R) inter_subset_left (by
    intro x hx
    simp only [mem_sdiff, mem_inter, not_and] at hx
    have := dg_mono W.y x (inter_subset_right : T ∩ R ⊆ R)
    have := zT x (mem_sdiff.mpr ⟨hx.1, hx.2 hx.1⟩)
    omega)
  have b1 := W.y_le (T ∩ R)
  have b2 := W.y_le (T \ (T ∩ R))
  rw [hT.2.1] at sz
  have c1 : (T \ (T ∩ R)).card = 5 - (T ∩ R).card := by
    rw [card_sdiff_of_subset inter_subset_left, hT.1]
  have c2 : (T ∩ R).card ≤ 5 := hT.1 ▸ card_le_card inter_subset_left
  have c0 : 1 ≤ (T ∩ R).card := card_pos.mpr ⟨v, mem_inter.mpr ⟨vTT, vR⟩⟩
  have big : 4 ≤ (T ∩ R).card := by
    by_contra lt
    rcases (show (T ∩ R).card = 1 ∨ (T ∩ R).card = 2 ∨ (T ∩ R).card = 3 by omega) with e | e | e
    · obtain ⟨j, hj, vj, yj⟩ := wit vT
      by_cases jR : j ∈ R
      · have : 1 < (T ∩ R).card := one_lt_card.mpr
          ⟨v, mem_inter.mpr ⟨vTT, vR⟩, j, mem_inter.mpr ⟨hj, jR⟩, vj⟩
        omega
      · exact yj (noT j (mem_sdiff.mpr ⟨hj, jR⟩) v vR)
    · rw [c1, e, show Nat.choose (5 - 2) 2 = 3 by decide] at b2
      rw [e, show Nat.choose 2 2 = 1 by decide] at b1
      omega
    · rw [c1, e, show Nat.choose (5 - 3) 2 = 1 by decide] at b2
      rw [e, show Nat.choose 3 2 = 3 by decide] at b1
      omega
  have single : ∀ A B : S, A.card = 5 → 4 ≤ (A ∩ B).card → ∀ i ∈ A \ B, ∀ j ∈ A, i ≠ j → j ∈ B := by
    intro A B cA h i hi j hj ij
    by_contra jB
    have : 1 < (A \ B).card := one_lt_card.mpr ⟨i, hi, j, mem_sdiff.mpr ⟨hj, jB⟩, ij⟩
    have := card_sdiff_add_card_inter A B
    omega
  have sub : ∀ {A B : S}, A.card = 5 → 4 ≤ (A ∩ B).card →
      (∀ x ∈ A \ B, ∀ i ∈ B, W.y {i, x} = 0) → W.core A ⊆ W.core B := by
    intro A B cA h no i hi
    obtain ⟨j, hj, ij, yj⟩ := wit hi
    have iA := W.core_sub A hi
    by_cases iB : i ∈ B
    · by_cases jB : j ∈ B
      · exact W.edge_core iB jB ij yj
      · exact absurd (no j (mem_sdiff.mpr ⟨hj, jB⟩) i iB) yj
    · have jB := single A B cA h i (mem_sdiff.mpr ⟨iA, iB⟩) j hj ij
      exact absurd (no i (mem_sdiff.mpr ⟨iA, iB⟩) j jB) (by rwa [pair_comm])
  exact Subset.antisymm (sub hT.1 big noT) (sub hR.1 (by rwa [inter_comm]) noR)

theorem closed_card (O : S) : (univ.filter (W.Closed O)).card ≤ 20 := by
  set F := univ.filter (W.Closed O) with hF
  have cl : ∀ T ∈ F, W.Closed O T := fun T hT => (mem_filter.mp hT).2
  let C := F.image W.core
  let U := C.biUnion id
  have cU : 4 * C.card ≤ U.card := by
    have : U.card = ∑ c ∈ C, c.card := by
      apply card_biUnion
      intro c hc d hd ne
      obtain ⟨T, hT, rfl⟩ := mem_image.mp hc
      obtain ⟨R, hR, rfl⟩ := mem_image.mp hd
      change Disjoint (W.core T) (W.core R)
      rw [disjoint_left]
      intro v h1 h2
      exact ne (W.core_eq (cl T hT) (cl R hR) h1 (W.core_sub R h2))
    rw [this, mul_comm]
    refine (card_nsmul_le_sum _ _ 4 ?_)
    intro c hc
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hc
    exact W.core_card (cl T hT)
  have cU' : U.card ≤ 18 := (card_le_univ U).trans (by simp)
  have fib : ∀ c ∈ C, (F.filter (fun T => W.core T = c)).card ≤ 18 - U.card + 1 ∧
      (U.card ≤ 17 → (F.filter (fun T => W.core T = c)).card ≤ 18 - U.card) := by
    intro c hc
    obtain ⟨R, hR, rfl⟩ := mem_image.mp hc
    have c4 := W.core_card (cl R hR)
    have c5 := card_le_card (W.core_sub R)
    rw [(cl R hR).1] at c5
    have : (F.filter (fun T => W.core T = W.core R)).card ≤
        (powersetCard (5 - (W.core R).card) Uᶜ).card := by
      refine card_le_card_of_injOn (fun T => T \ W.core R) ?_ ?_
      · intro T hT
        obtain ⟨TF, e⟩ := mem_filter.mp hT
        refine mem_powersetCard.mpr ⟨?_, ?_⟩
        · intro z hz
          obtain ⟨zT, zc⟩ := mem_sdiff.mp hz
          rw [mem_compl]
          intro zU
          obtain ⟨d, hd, zd⟩ := mem_biUnion.mp zU
          obtain ⟨P, hP, rfl⟩ := mem_image.mp hd
          have := W.core_eq (cl P hP) (cl T TF) zd zT
          exact zc (by rw [← e, ← this]; exact zd)
        · rw [← e, card_sdiff_of_subset (W.core_sub T), (cl T TF).1]
      · intro T hT P hP e
        have h1 := W.core_sub T
        have h2 := W.core_sub P
        rw [(mem_filter.mp hT).2] at h1
        rw [(mem_filter.mp hP).2] at h2
        rw [← sdiff_union_of_subset h1, ← sdiff_union_of_subset h2]
        exact congrArg (· ∪ W.core R) e
    rw [card_powersetCard, card_compl, Fintype.card_fin] at this
    rcases (show (W.core R).card = 4 ∨ (W.core R).card = 5 by omega) with e | e
    · rw [e, show 5 - 4 = 1 from rfl, Nat.choose_one_right] at this
      exact ⟨by omega, fun _ => this⟩
    · rw [e, show 5 - 5 = 0 from rfl, Nat.choose_zero_right] at this
      exact ⟨by omega, fun _ => by omega⟩
  have k : C.card ≤ 4 := by omega
  have tot : F.card = ∑ c ∈ C, (F.filter (fun T => W.core T = c)).card :=
    card_eq_sum_card_image W.core F
  have le : F.card ≤ C.card * (18 - 4 * C.card) := by
    rw [tot]
    refine sum_le_card_nsmul _ _ _ fun c hc => ?_
    obtain ⟨h1, h2⟩ := fib c hc
    by_cases h : U.card ≤ 17
    · have := h2 h; omega
    · omega
  refine le.trans ?_
  interval_cases C.card <;> decide

/-- At most two points have three or more s-edges. -/
theorem centers (U : S) (few : nE W.s U ≤ 5) {x y z : V} (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (dx : 3 ≤ dg W.s x (U.erase x))
    (dy : 3 ≤ dg W.s y (U.erase y)) (dz : 3 ≤ dg W.s z (U.erase z)) : False := by
  have h1 := nE_erase W.s hx
  have my : y ∈ U.erase x := mem_erase.mpr ⟨xy.symm, hy⟩
  have h2 := nE_erase W.s my
  have mz : z ∈ (U.erase x).erase y := mem_erase.mpr ⟨yz.symm, mem_erase.mpr ⟨xz.symm, hz⟩⟩
  have h3 := nE_erase W.s mz
  have h4 := dgE W.s (mem_erase.mpr ⟨xy, hx⟩ : x ∈ U.erase y) (x := y)
  rw [erase_right_comm] at h4
  have h5 := dgE W.s (mem_erase.mpr ⟨yz, hy⟩ : y ∈ U.erase z) (x := z)
  have h6 := dgE W.s (mem_erase.mpr ⟨xy, mem_erase.mpr ⟨xz, hx⟩⟩ :
    x ∈ (U.erase z).erase y) (x := z)
  rw [show ((U.erase z).erase y).erase x = ((U.erase x).erase y).erase z by
    ext i; simp only [mem_erase]; tauto] at h6
  have := W.tot y x xy.symm
  have := W.tot z y yz.symm
  have := W.tot z x xz.symm
  omega

noncomputable def bigs : S := univ.filter (fun x => 3 ≤ dg W.s x (univ.erase x))

theorem bigs_card : W.bigs.card ≤ 2 := by
  by_contra! h
  obtain ⟨x, hx, y, hy, z, hz, xy, xz, yz⟩ := two_lt_card.mp h
  exact W.centers univ W.few (mem_univ x) (mem_univ y) (mem_univ z) xy xz yz
    (mem_filter.mp hx).2 (mem_filter.mp hy).2 (mem_filter.mp hz).2

noncomputable def options : Finset S := insert ∅ (W.bigs.image (fun x => {x}))

theorem options_card : W.options.card ≤ 3 :=
  (card_insert_le _ _).trans (Nat.succ_le_succ (card_image_le.trans W.bigs_card))

/-- Five-sets with a given property. -/
noncomputable def five (P : S → Prop) : Finset S := (powersetCard 5 (univ : S)).filter P

theorem mem_five {P : S → Prop} {T : S} : T ∈ five P ↔ T.card = 5 ∧ P T := by
  unfold five
  rw [mem_filter, mem_powersetCard]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨subset_univ _, h.1⟩, h.2⟩⟩

/-- Not contained in an exceptional six-set. -/
def Free (T : S) : Prop := ∀ E ∈ W.Ex, ¬ T ⊆ E

/-- Thin five-sets without s-edges outside the exceptional six-sets. -/
theorem thin_clean (M : W.Major) :
    (five (fun T => nE W.a T ≤ 5 ∧ nE W.s T = 0 ∧ W.Free T)).card ≤ 60 := by
  have sub : five (fun T => nE W.a T ≤ 5 ∧ nE W.s T = 0 ∧ W.Free T) ⊆
      W.options.biUnion (fun O => univ.filter (W.Closed O)) := by
    intro T hT
    have hT := mem_five.mp hT
    have cT := hT.1
    have aT := hT.2.1
    have sT := hT.2.2.1
    have eT := hT.2.2.2
    have nT := W.nTot T
    rw [cT, show Nat.choose 5 2 = 10 by decide] at nT
    have near : ∀ x, x ∉ T → dg W.s x T ≤ 2 → nE W.y T + dg W.y x T ≤ 5 := by
      intro x xT hx
      rw [← nE_insert _ xT]
      have c6 : (insert x T).card = 6 := by rw [card_insert_of_notMem xT, cT]
      have ne : insert x T ∉ W.Ex := fun m => eT _ m (subset_insert _ _)
      have s6 := nE_insert W.s xT
      rcases (show dg W.s x T = 0 ∨ dg W.s x T = 1 ∨ dg W.s x T = 2 by omega) with e | e | e
      · exact M _ ⟨c6, by omega, ne⟩
      · exact W.one M c6 ne (by omega)
      · exact W.fork M c6 ne (by omega) (mem_insert_self x T) (by rwa [erase_insert xT])
    have y5 : nE W.y T = 5 := by
      obtain ⟨x0, hx0⟩ := W.fresh T (cT.trans_le (by decide))
      have := near x0 hx0.1 (hx0.2.1.trans_le (by decide))
      omega
    by_cases big : ∃ o, o ∉ T ∧ 3 ≤ dg W.s o T
    · obtain ⟨o, oT, ho⟩ := big
      refine mem_biUnion.mpr ⟨{o}, mem_insert_of_mem (mem_image.mpr ⟨o, ?_, rfl⟩),
        mem_filter.mpr ⟨mem_univ _, cT, y5, disjoint_singleton_right.mpr oT, ?_⟩⟩
      · refine mem_filter.mpr ⟨mem_univ _, ho.trans (dg_mono W.s o ?_)⟩
        exact fun i hi => mem_erase.mpr ⟨fun e => oT (e ▸ hi), mem_univ _⟩
      · intro x xT xo
        have xo : x ≠ o := fun e => xo (mem_singleton.mpr e)
        have cr := cross W.s T {x, o} (by simp [xT, oT])
        rw [sum_pair xo] at cr
        have := nE_mono W.s (subset_univ (T ∪ {x, o}))
        have := W.few
        have := near x xT (by omega)
        omega
    · push Not at big
      refine mem_biUnion.mpr ⟨∅, mem_insert_self _ _,
        mem_filter.mpr ⟨mem_univ _, cT, y5, disjoint_empty_right _, ?_⟩⟩
      intro x xT _
      have := near x xT (by have := big x xT; omega)
      omega
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  refine (sum_le_card_nsmul _ _ 20 fun O _ => W.closed_card O).trans ?_
  exact Nat.mul_le_mul_right 20 W.options_card

end World
end Common
