/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNZ12MaxAlle

open Finset
namespace Kern.ZN.Z12
set_option maxHeartbeats 2400000
abbrev X := Finset (Fin 12)
abbrev F := Finset X
def induced (E : F) (V : X) := E.filter (fun e => e ⊆ V)
def edges (E : F) (V : X) := (induced E V).card
variable {E : F}

theorem upper (two : ∀ e ∈ E, e.card = 2) (V : X) : edges E V ≤ V.card.choose 2 := by
  rw [← card_powersetCard]
  refine card_le_card fun e he => mem_powersetCard.mpr ⟨(mem_filter.mp he).2,two _ (mem_filter.mp he).1⟩

theorem deletion (two : ∀ e ∈ E, e.card = 2) (V : X) (pos : 0 < V.card) :
    ∃ x ∈ V, ∃ h ≤ 2 * edges E V / V.card,
      edges E (V.erase x) = edges E V - h ∧
      ∀ Y ⊆ V.erase x, edges E (insert x Y) ≤ edges E Y + h := by
  let G := induced E V
  let f (x : Fin 12) := G.filter (fun e => x ∈ e)
  obtain ⟨x,hx,small⟩ := exists_min_image V (fun y => (f y).card) (card_pos.mp pos)
  refine ⟨x,hx,(f x).card,?_,?_,?_⟩
  · have b := (card_nsmul_le_sum _ _ _ small).trans
      (zwei8_hand G (fun _ m => two _ (mem_filter.mp m).1) V)
    rw [nsmul_eq_mul,Nat.cast_id,mul_comm V.card] at b
    refine (Nat.le_div_iff_mul_le pos).mpr (b.trans ?_)
    apply Nat.mul_le_mul_left
    apply card_le_card
    have gen (A : F) (p : X → Prop) (dc : DecidablePred p) : @Finset.filter _ p dc A ⊆ A := by
      exact filter_subset p A
    apply gen
  · have eq : induced E (V.erase x) = G.filter (fun e => x ∉ e) := by
      ext e
      simp only [G,induced,mem_filter,subset_erase]
      grind
    have := card_filter_add_card_filter_not (s := G) (fun e => x ∈ e)
    change (induced E (V.erase x)).card = G.card - (G.filter fun e => x ∈ e).card
    rw [eq]
    omega
  · intro Y hy
    refine le_trans (card_le_card (show induced E (insert x Y) ⊆ induced E Y ∪ f x from ?_))
      (card_union_le _ _)
    intro e he
    obtain ⟨b,t⟩ := mem_filter.mp he
    by_cases q : x ∈ e
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr
        ⟨b,t.trans (insert_subset hx (hy.trans (erase_subset _ _)))⟩,q⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨b,fun y m =>
        (mem_insert.mp (t m)).resolve_left fun eq => q (eq ▸ m)⟩)

theorem bound (two : ∀ e ∈ E, e.card = 2) (n : ℕ) (V : X) (vn : V.card = n)
    (k p : ℕ) (uk : k ≤ 9) (un : n ≤ k+3) (um : edges E V < 42) (up : edges E V - p ≤ 10) :
    (∑ Y ∈ powersetCard k V, (edges E Y - p)) ≤ val n k (edges E V) p := by
  induction n generalizing V k p with
  | zero =>
    have z := upper two V
    rw [vn,show Nat.choose 0 2 = 0 by decide] at z
    refine le_trans (b := 0) ?_ (Nat.zero_le _)
    apply le_of_eq
    refine sum_eq_zero fun Y hy => ?_
    have w := card_le_card (show induced E Y ⊆ induced E V from fun _ h =>
      mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.trans (mem_powersetCard.mp hy).1⟩)
    change edges E Y ≤ edges E V at w
    omega
  | succ n ih =>
    let m := edges E V
    by_cases short : k.choose 2 ≤ p ∨ m ≤ p ∨ n+1 < k
    · refine le_trans (b := 0) ?_ (Nat.zero_le _)
      apply le_of_eq
      refine sum_eq_zero fun Y hy => ?_
      obtain ⟨yv,yk⟩ := mem_powersetCard.mp hy
      have l := upper two Y
      rw [yk] at l
      have a := card_le_card yv
      have b : edges E Y ≤ m := card_le_card fun _ h =>
        mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.trans yv⟩
      omega
    by_cases eq : k = n+1
    · rw [← vn] at eq
      rw [eq,powersetCard_self,sum_singleton,val,ite_eq_left vn]
    have low : 2 ≤ k := by
      have z (i : ℕ) (b : i < 2) : Nat.choose i 2 = 0 := Nat.choose_eq_zero_of_lt b
      by_contra! h
      rw [z k h] at short
      omega
    obtain ⟨x,hx,h,dh,erase,step⟩ := deletion two V (by omega)
    rw [vn] at dh
    have y := all_good n k low uk (by omega) (by omega)
    have z := List.all_eq_true.mp (List.all_eq_true.mp y m (List.mem_range.mpr um))
      (m-p) (List.mem_range.mpr (by omega))
    dsimp only at z
    rw [show m-(m-p) = p by omega,binom_eq] at z
    refine le_trans ?_ ((mx_le _ dh).trans (of_decide_eq_true z (by omega) (by omega)))
    let R := V.erase x
    have rn : R.card = n := by unfold R; rw [card_erase_of_mem hx,vn];omega
    have xR : x ∉ R := notMem_erase _ _
    have a := ih R rn k p uk (by omega) (by unfold R;omega) (by unfold R;omega)
    have b := ih R rn (k-1) (p-h) (by omega) (by omega) (by unfold R;omega) (by unfold R;omega)
    change edges E R = m-h at erase
    rw [erase] at a b
    have sep : Disjoint (powersetCard k R) ((powersetCard (k-1) R).image (insert x)) := by
      refine disjoint_left.mpr fun Y y z => ?_
      obtain ⟨U,hu,rfl⟩ := mem_image.mp z
      exact xR ((mem_powersetCard.mp y).1 (mem_insert_self _ _))
    have part : powersetCard k V =
        powersetCard k R ∪ (powersetCard (k-1) R).image (insert x) := by
      have u := powersetCard_succ_insert xR (k-1)
      rw [show (k-1).succ = k by omega,show insert x R = V from insert_erase hx] at u
      exact u
    have inj : Set.InjOn (insert x) (↑(powersetCard (k-1) R) : Set X) := by
      intro A hA B hB eq
      have e (Y : X) (hy : Y ∈ powersetCard (k-1) R) : (insert x Y).erase x = Y :=
        erase_insert (fun h => xR ((mem_powersetCard.mp hy).1 h))
      exact (e A hA).symm.trans ((congrArg (fun U : X => U.erase x) eq).trans (e B hB))
    rw [part,sum_union sep,sum_image inj,score,Nat.add_assoc]
    refine Nat.add_le_add a ?_
    have t (Y) (hy : Y ∈ powersetCard (k-1) R) :
        edges E (insert x Y) - p ≤ (edges E Y - (p-h)) + (h-p) := by
      have := step Y (mem_powersetCard.mp hy).1
      omega
    apply (sum_le_sum t).trans
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,card_powersetCard,rn,binom_eq,mul_comm]
    exact Nat.add_le_add_right b _

theorem graph (two : ∀ e ∈ E, e.card = 2) {B : F} (nine : ∀ Y ∈ B, Y.card = 9)
    (small : B.card ≤ 40) : (∑ Y ∈ B, edges E Y) ≤ 33*E.card+74 := by
  by_cases large : 42 ≤ E.card
  · have a (Y) (hy : Y ∈ B) : edges E Y ≤ 36 := by
      have := upper two Y
      rw [nine Y hy] at this
      exact this.trans (by decide)
    apply (sum_le_sum a).trans
    rw [sum_const,nsmul_eq_mul,Nat.cast_id]
    omega
  have eq : edges E univ = E.card := by simp [edges,induced]
  let i : Fin 42 := ⟨E.card,by omega⟩
  let p := lim E.card
  have z := bound two 12 univ (by simp) 9 p (by decide) (by decide)
    (by rw [eq]; omega) (by rw [eq];exact limit_gap i)
  rw [eq] at z
  have add (Y) (_ : Y ∈ B) : edges E Y ≤ p + (edges E Y - p) := by omega
  apply (sum_le_sum add).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id]
  have sub : B ⊆ powersetCard 9 univ :=
    fun Y hy => mem_powersetCard.mpr ⟨subset_univ _,nine Y hy⟩
  exact (Nat.add_le_add (Nat.mul_le_mul_right _ small)
    ((sum_le_sum_of_subset sub).trans z)).trans (verify i)

end Kern.ZN.Z12
