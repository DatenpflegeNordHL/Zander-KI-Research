/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.SchlussGrad

open Finset
namespace Kern
variable {d k : ℕ} {c : Finset (Fin d) → Fin k} {P L H : Finset (Fin k)}
  {X Y S W Z : Finset (Fin d)} {R B i : Fin k}

private def ausfallZahl : ℕ → ℕ
  | 0 => 26
  | j+1 => (10+j-1) * ausfallZahl j / (10+j-4)

private theorem zahl116 : ausfallZahl 106 = 107324 := by decide +kernel

theorem ZweiU.grenze (a : ZweiU c P L H W R B) (p : NeuU c H X) :
    AusfallGrenze c R X W 116 107324 := by
  have q (j : ℕ) : AusfallGrenze c R X W (10+j) (ausfallZahl j) := by
    induction j with
    | zero => exact a.fuenf_zehn p
    | succ j ih =>
      apply ih.schritt p.zwei (by omega)
      rw [ausfallZahl]
      exact (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self _)
  rw [← zahl116]
  exact q 106

theorem ZweiU.blau_sum (a : ZweiU c P L H W R B) (gross : 9 ≤ W.card) (sw : S ⊆ W) :
    (blaue c B S).card ≤ 3 * S.card := by
  have le : ∑ v ∈ S, ((blaue c B S).filter fun z => v ∈ z).card ≤ S.card • (6 : ℕ) := by
    refine sum_le_card_nsmul _ _ 6 fun v _ => le_trans (card_le_card ?_) (a.grad gross v)
    intro z hz
    obtain ⟨h,m⟩ := mem_filter.mp hz
    obtain ⟨zs,rest⟩ := mem_blaue.mp h
    exact mem_filter.mpr ⟨mem_blaue.mpr ⟨zs.trans sw,rest⟩,m⟩
  have eq : ∑ z ∈ blaue c B S, (S.filter fun v => v ∈ z).card = (blaue c B S).card • (2 : ℕ) := by
    rw [← sum_const]
    refine sum_congr rfl ?_
    intro z hz
    obtain ⟨zs,q,_⟩ := mem_blaue.mp hz
    rwa [show S.filter (· ∈ z) = z by ext v; simp only [mem_filter, and_iff_right_of_imp (fun h => zs h)]]
  rw [count_swap S (blaue c B S) (fun v z => v ∈ z), eq, smul_eq_mul, smul_eq_mul] at le
  omega

theorem ZweiU.blau_kosten (a : ZweiU c P L H W R B) (p : NeuU c H X) (xw : X ⊆ W)
    (w : W.card = 116) :
    ∑ S ∈ band X W 5, (blaue c B S).card ≤ 12 * 6328 + 342 * 112 := by
  classical
  let E := blaue c B W
  let innen (z : Finset (Fin d)) := ∃ v ∈ X, v ∈ z
  have x2 := p.zwei
  have le : (E.filter innen).card ≤ 12 := by
    have sub : E.filter innen ⊆ X.biUnion (fun v => E.filter fun z => v ∈ z) := by
      intro z hz
      obtain ⟨h,v,hv,m⟩ := mem_filter.mp hz
      exact mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨h,m⟩⟩
    refine (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ 6
      (fun v _ => a.grad (by omega) v)).trans ?_)
    omega
  have rest : (E.filter fun z => ¬ innen z).card ≤ 342 := by
    have sub : E.filter (fun z => ¬ innen z) ⊆ blaue c B (W \ X) := by
      intro z hz
      obtain ⟨h,no⟩ := mem_filter.mp hz
      obtain ⟨zw,info⟩ := mem_blaue.mp h
      exact mem_blaue.mpr ⟨fun v hv => mem_sdiff.mpr ⟨zw hv,fun vx => no ⟨v,vx,hv⟩⟩,info⟩
    refine (card_le_card sub).trans ((a.blau_sum (by omega) sdiff_subset).trans ?_)
    rw [card_sdiff_of_subset xw,w,x2]
  let g (z : Finset (Fin d)) := ((band X W 5).filter (z ⊆ ·)).card
  have cost (z) (hz : z ∈ E) :
      g z = if innen z then 6328 else 112 := by
    obtain ⟨zw,z2,eq⟩ := mem_blaue.mp hz
    have e : (band X W 5).filter (z ⊆ ·) = band (X ∪ z) W 5 := by
      ext Y
      simp only [mem_filter,mem_band,union_subset_iff]
      tauto
    have k := card_union_add_card_inter X z
    unfold g
    rw [e,card_band (union_subset xw zw) (by omega),w]
    split
    · rename_i h
      obtain ⟨v,vx,vz⟩ := h
      have := card_pos.mpr (show (X ∩ z).Nonempty from ⟨v,mem_inter.mpr ⟨vx,vz⟩⟩)
      have lo : 2 < (X ∪ z).card := by
        by_contra! h
        have ex := eq_of_subset_of_card_le (show X ⊆ X ∪ z from subset_union_left) (by omega)
        have ez := eq_of_subset_of_card_le (show z ⊆ X ∪ z from subset_union_right) (by omega)
        exact p.neu ((ex.trans ez.symm).symm ▸ eq.symm ▸ (mem_sdiff.mp a.blau).1)
      rw [show (X ∪ z).card = 3 by omega, Nat.choose_eq_descFactorial_div_factorial]
      decide
    · rename_i no
      have dis : Disjoint X z := disjoint_left.mpr fun v vx vz => no ⟨v,vx,vz⟩
      rw [card_union_of_disjoint dis,x2,z2,Nat.choose_one_right]
  have sums : ∑ S ∈ band X W 5, (blaue c B S).card = ∑ z ∈ E, g z := by
    unfold g
    rw [count_swap E (band X W 5) (fun z S => z ⊆ S)]
    refine sum_congr rfl ?_
    intro S hs
    have sw := (mem_band.mp hs).2.1
    congr 1
    ext z
    rw [mem_blaue,mem_filter,mem_blaue]
    exact ⟨fun ⟨zs,b⟩ => ⟨⟨zs.trans sw,b⟩,zs⟩,fun ⟨⟨_,b⟩,zs⟩ => ⟨zs,b⟩⟩
  rw [sums,← sum_filter_add_sum_filter_not E innen g]
  refine Nat.add_le_add ?_ ?_
  · refine (sum_le_card_nsmul _ _ 6328 ?_).trans (Nat.mul_le_mul_right _ le)
    intro z hz
    rw [cost z (mem_filter.mp hz).1, ite_eq_left (mem_filter.mp hz).2]
  · refine (sum_le_card_nsmul _ _ 112 ?_).trans (Nat.mul_le_mul_right _ rest)
    intro z hz
    rw [cost z (mem_filter.mp hz).1, ite_eq_right (mem_filter.mp hz).2]

def dreiKosten (c : Finset (Fin d) → Fin k) (R : Fin k) (X S : Finset (Fin d)) :=
  ((band X S 3).filter fun z => c z ≠ R).card

theorem ZweiU.drei_kosten (a : ZweiU c P L H W R B) (p : NeuU c H X) (xw : X ⊆ W)
    (w : W.card = 116) :
    ∑ S ∈ band X W 5, dreiKosten c R X S ≤ 12 * 6328 := by
  let T := (band X W 3).filter fun z => c z ≠ R
  have le : T.card ≤ 12 := a.dreizeile p xw
  have eq : ∑ S ∈ band X W 5, dreiKosten c R X S =
      ∑ S ∈ band X W 5, (T.filter (· ⊆ S)).card := by
    refine sum_congr rfl ?_
    intro S hs
    have sw := (mem_band.mp hs).2.1
    unfold dreiKosten
    congr 1
    ext z
    simp only [T,mem_filter,mem_band]
    exact ⟨fun ⟨⟨xz,zs,h⟩,ne⟩ => ⟨⟨⟨xz,zs.trans sw,h⟩,ne⟩,zs⟩,
      fun ⟨⟨⟨xz,_,h⟩,ne⟩,zs⟩ => ⟨⟨xz,zs,h⟩,ne⟩⟩
  rw [eq,count_swap (band X W 5) T (fun S z => z ⊆ S)]
  refine (sum_le_card_nsmul _ _ 6328 ?_).trans (Nat.mul_le_mul_right _ le)
  intro z hz
  obtain ⟨_,zw,z3⟩ := mem_band.mp (mem_filter.mp hz).1
  have e : (band z W 5).card = 6328 := by
    rw [card_band zw (by omega),w,z3,Nat.choose_eq_descFactorial_div_factorial]
    decide
  rw [← e]
  refine card_le_card fun Y hy => ?_
  obtain ⟨h,zy⟩ := mem_filter.mp hy
  exact mem_band.mpr ⟨zy,(mem_band.mp h).2⟩

end Kern
