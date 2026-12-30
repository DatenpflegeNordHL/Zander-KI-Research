/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.L21Klein

open Finset
namespace Kern.ZN.L21
open Neuner
noncomputable section
open scoped Classical
set_option maxHeartbeats 1300000
variable {f : Bild21} {E : Finset Stelle21} {a b c : Fin 3} {X Y S T : Stelle21} {i j : Punkt}

def Stark (f : Bild21) (c : Fin 3) (Y : Stelle21) (i : Punkt) : Prop :=
  ∃ Q ⊆ insert i Y, i ∈ Q ∧ 2 ≤ Q.card ∧ f Q = some c

theorem Rahmen.marken (r : Rahmen f E a b c) (y : Y.card = 5) (g : 6 ≤ anz f Y b)
    (d : Disjoint Y S) (sc : S.card = 4) (v : ∀ i ∈ S, Stark f c Y i) (k : 2 ≤ anz f S c) :
    Y ∪ S ∈ E := by
  by_contra no
  have nine : (Y ∪ S).card = 9 := by rw [card_union_of_disjoint d,y,sc]
  apply r.frei nine no (g.trans (anz_mono subset_union_left _))
  obtain ⟨F,u,t⟩ := exists_subset_card_eq
    (s := (S.powersetCard 2).filter (fun Q => f Q = some c)) k
  unfold Stark at v
  choose! p sub hit lb col using v
  have idp {i j} (m : i ∈ S) (z : j ∈ S) (s : p i ⊆ p j) : i = j :=
    (mem_insert.mp (sub j z (s (hit i m)))).resolve_right (disjoint_right.mp d m)
  let G := S.image p
  have gc : G.card = 4 := by
    unfold G
    rw [card_image_of_injOn,sc]
    exact fun _ i _ j e => idp i j (subset_of_eq e)
  have f2 {Q} (q : Q ∈ F) : Q ⊆ S ∧ Q.card = 2 := mem_powersetCard.mp (mem_filter.mp (u q)).1
  have gcross {Q} (q : Q ∈ G) : (Q ∩ S).card ≤ 1 := by
    obtain ⟨i,m,rfl⟩ := mem_image.mp q
    refine le_trans (card_le_card (t := {i}) ?_) (card_singleton _).le
    intro j n
    exact mem_singleton.mpr ((mem_insert.mp (sub i m (mem_inter.mp n).1)).resolve_right
      (disjoint_right.mp d (mem_inter.mp n).2))
  have cross {P Q} (m : P ∈ F) (z : Q ∈ G) (l : P ⊆ Q) : False := by
    have := (card_le_card (subset_inter l (f2 m).1)).trans (gcross z)
    rw [(f2 m).2] at this
    omega
  have dis : Disjoint G F := disjoint_left.mpr fun _ m z => cross z m Subset.rfl
  refine ⟨G ∪ F,by rw [card_union_of_disjoint dis,gc,t],?_,?_⟩
  · intro Q m
    obtain ⟨a1,a2,a3,a4⟩ : Q ⊆ Y ∪ S ∧ 2 ≤ Q.card ∧ Q.card ≤ 6 ∧ f Q = some c := by
      rcases mem_union.mp m with q|q
      · obtain ⟨i,l,rfl⟩ := mem_image.mp q
        refine ⟨(sub i l).trans (insert_subset (mem_union_right _ l) subset_union_left),
          lb i l,(card_le_card (sub i l)).trans ?_,col i l⟩
        rw [card_insert_of_notMem (disjoint_right.mp d l),y]
      exact ⟨(f2 q).1.trans subset_union_right,(f2 q).2.ge,by rw [(f2 q).2];decide,(mem_filter.mp (u q)).2⟩
    refine ⟨a4,fun e => ?_,Finset.ssubset_iff_subset_ne.mpr ⟨a1,fun e => ?_⟩⟩
    · rw [e,card_empty] at a2;omega
    rw [e] at a3;omega
  intro P m Q z n l
  have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨l,n⟩)
  rcases mem_union.mp m with w|w
  · obtain ⟨i,h,rfl⟩ := mem_image.mp w
    rcases mem_union.mp z with e|e
    · obtain ⟨j,o,rfl⟩ := mem_image.mp e
      exact n (congrArg p (idp h o l))
    have := lb i h
    rw [(f2 e).2] at lt;omega
  rcases mem_union.mp z with e|e
  · exact cross w e l
  rw [(f2 w).2,(f2 e).2] at lt
  omega
