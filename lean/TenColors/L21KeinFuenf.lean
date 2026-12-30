/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.L21Wald

open Finset
namespace Kern.ZN.L21
open Neuner
noncomputable section
open scoped Classical
variable {f : Bild21} {B : Finset Stelle21} {a b c : Fin 3} {X Y S T : Stelle21}

theorem plus_aussen (ac : a ≠ c) (d : Disjoint Y S) (u : Y ⊆ X) (v : S ⊆ X) :
    (treffer f a c Y).card + anz f S c ≤ (treffer f a c X).card := by
  let E := (S.powersetCard 2).filter fun Q => f Q = some c
  have p : Disjoint (treffer f a c Y) E := by
    refine disjoint_left.mpr fun Q m n => ?_
    obtain ⟨s,t⟩ := mem_powersetCard.mp (mem_filter.mp n).1
    obtain ⟨i,z⟩ := card_pos.mp (by omega : 0 < Q.card)
    exact disjoint_left.mp d ((mem_t.mp m).1 z) (s z)
  have l : treffer f a c Y ∪ E ⊆ treffer f a c X := by
    intro Q m
    rcases mem_union.mp m with t|t
    · obtain ⟨s,g⟩ := mem_t.mp t
      exact mem_t.mpr ⟨s.trans u,g⟩
    obtain ⟨w,e⟩ := mem_filter.mp t
    obtain ⟨s,q⟩ := mem_powersetCard.mp w
    exact mem_t.mpr ⟨s.trans v,Or.inl ⟨q,fun g => ac (Option.some.inj (g.symm.trans e))⟩,e⟩
  have n := card_le_card l
  rw [card_union_of_disjoint p] at n
  exact n

theorem kein_fuenf (h : Feld f B) (y : Y.card = 5) (r : Rein f a Y) : False := by
  obtain ⟨b,c,l⟩ := lage h r y
  have t := l.viele
  obtain ⟨V,v,s,q⟩ := sauber h (by omega : Y.card ≤ 8)
  let W := V \ Y
  have d : Disjoint Y W := disjoint_right.mpr fun _ m => (mem_sdiff.mp m).2
  have w : W.card = 11 := by unfold W;rw [card_sdiff_of_subset s,v,y]
  let D := W.filter fun i => 1 ≤ (neu f a c Y i).card
  have e : D ⊆ W := filter_subset _ _
  have g := l.wenig (Disjoint.mono_right e d) 1 (fun _ m => (mem_filter.mp m).2) (by omega)
  let X := W \ D
  have k : 9 ≤ X.card := by unfold X;rw [card_sdiff_of_subset e,w];omega
  have xs : X ⊆ V := sdiff_subset.trans sdiff_subset
  have dx : Disjoint Y X := Disjoint.mono_right sdiff_subset d
  have u (i) (m : i ∈ X) : (neu f a c Y i).card = 0 := by
    obtain ⟨n,o⟩ := mem_sdiff.mp m
    exact Nat.eq_zero_of_not_pos (fun p => o (mem_filter.mpr ⟨n,p⟩))
  have small (S : Stelle21) (p : S ⊆ X) (z : S.card ≤ 4) : anz f S c ≤ 2 := by
    obtain ⟨T,st,tx,tc⟩ := exists_subsuperset_card_eq p z (by omega : 4 ≤ X.card)
    have n : (Y ∪ T).card = 9 := by rw [card_union_of_disjoint (Disjoint.mono_right tx dx),y,tc]
    have may := l.frei _ subset_union_left n (fun m => q _ m (union_subset s (tx.trans xs)))
    have more := plus_aussen (f := f) l.ac (Disjoint.mono_right p dx)
      (X := Y ∪ T) subset_union_left (st.trans subset_union_right)
    by_contra! no
    exact may (sperre_t (a := a) (by omega) (by omega))
  obtain ⟨T,tx,n,j⟩ := wald small 5 (by omega)
  have z : (Y ∪ T).card = 10 := by rw [card_union_of_disjoint (Disjoint.mono_right tx dx),y,n]
  obtain ⟨Q,bq,bn,bf⟩ := zehn h z (fun _ m p => q _ m (p.trans (union_subset s (tx.trans xs)))) c
  exact l.keine (fun i m => u i (tx m)) j Q bq bn bf

end
end Kern.ZN.L21
