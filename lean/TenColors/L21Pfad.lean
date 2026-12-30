/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.L21Paare

open Finset
namespace Kern.ZN.L21
open Neuner
noncomputable section
open scoped Classical
set_option maxHeartbeats 1300000
variable {f : Bild21} {c : Fin 3} {X Y S T U Q : Stelle21} {i j : Punkt}

def OhneDrei (f : Bild21) (c : Fin 3) (X : Stelle21) : Prop :=
  ∀ Z ⊆ X, Z.card ≤ 3 → anz f Z c ≤ 2

def schwer (f : Bild21) (c : Fin 3) (X : Stelle21) :=
  (X.powersetCard 4).filter fun S => 3 ≤ anz f S c

def mitte (f : Bild21) (c : Fin 3) (X : Stelle21) :=
  X.filter fun i => 2 ≤ (nach f X c i).card

theorem mem_schwer : S ∈ schwer f c X ↔ (S ⊆ X ∧ S.card = 4) ∧ 3 ≤ anz f S c := by
  simp only [schwer,mem_filter,mem_powersetCard]

theorem schwer_mono (f : Bild21) (c : Fin 3) (s : Y ⊆ X) :
    schwer f c Y ⊆ schwer f c X :=
  filter_subset_filter _ (powersetCard_mono s)

theorem Frei.nach (h : Frei f c X) (m : i ∈ X) : (L21.nach f X c i).card = 0 := by
  have t := anz_ohne (f := f) X c i
  rw [grad_nach f c m,anz_null.mpr h] at t
  omega

theorem nach_paar (q : Q.card = 2) (z : f Q = some c) (m : i ∈ Q) :
    1 ≤ (nach f Q c i).card := by
  have h := anz_pos q z
  have r : anz f (Q.erase i) c = 0 := by
    refine anz_null.mpr fun S s p _ => ?_
    have := card_le_card s
    rw [card_erase_of_mem m,q,p] at this
    omega
  rw [anz_ohne Q c i,grad_nach f c m,r] at h
  omega

theorem pfad_mitte (u : OhneDrei f c X) (s : Q ⊆ X) (q : Q.card = 2)
    (z : f Q = some c) (v : T ⊆ X) (d : Disjoint T Q) (w : Frei f c T)
    (h : ∀ i ∈ Q, ∃ j ∈ T, j ∈ nach f X c i) :
    ∃ S ∈ schwer f c X, mitte f c S = Q ∧ ∃ j ∈ S, (nach f S c j).card ≤ 1 := by
  choose! p a b using h
  let V := Q.image p
  have vs : V ⊆ T := image_subset_iff.mpr a
  have vx := vs.trans v
  have dis := Disjoint.mono_left vs d
  have lo : ∀ i ∈ Q, 1 ≤ (nach f V c i).card := by
    intro i m
    obtain ⟨⟨ne,_⟩,e⟩ := mem_nach.mp (b i m)
    exact card_pos.mpr ⟨p i,mem_nach.mpr ⟨⟨ne,mem_image_of_mem _ m⟩,e⟩⟩
  have big := anz_union_ge f c dis lo
  have e := anz_pos q z
  have k : 3 ≤ anz f (V ∪ Q) c := by omega
  have sub := union_subset vx s
  have eq : (V ∪ Q).card = 4 := by
    have r : V.card ≤ Q.card := card_image_le
    have r1 := card_union_of_disjoint dis
    by_contra no
    have := u _ sub (by omega)
    omega
  have low (j) (m : j ∈ V) : (nach f (V ∪ Q) c j).card ≤ 1 := by
    have n := disjoint_left.mp dis m
    have z1 := u (insert j Q) (insert_subset (vx m) s) (by rw [card_insert_of_notMem n,q])
    rw [plus_grad f c n] at z1
    have y : Frei f c V := fun S l => w S (l.trans vs)
    rw [nach_union f c _ dis,y.nach m]
    omega
  refine ⟨V ∪ Q,mem_schwer.mpr ⟨⟨sub,eq⟩,k⟩,?_,?_⟩
  · ext i
    simp only [mitte,mem_filter,mem_union]
    constructor
    · rintro ⟨x,g⟩
      exact x.resolve_left fun m => (not_lt_of_ge (low i m)) g
    intro m
    refine ⟨Or.inr m,?_⟩
    rw [nach_union f c _ dis]
    have := lo i m
    have := nach_paar q z m
    omega
  have := card_union_of_disjoint dis
  obtain ⟨j,m⟩ := card_pos.mp (by omega : 0 < V.card)
  exact ⟨j,mem_union_left _ m,low _ m⟩
