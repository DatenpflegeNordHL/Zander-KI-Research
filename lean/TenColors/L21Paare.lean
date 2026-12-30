/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.L21Palette

open Finset
namespace Kern.ZN.L21
open Neuner
noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000
variable {f : Bild21} {E : Finset Stelle21} {a b c : Fin 3} {X Y S T : Stelle21} {i j : Punkt}

theorem nach_mono (f : Bild21) (c : Fin 3) (i : Punkt) (s : X ⊆ Y) :
    nach f X c i ⊆ nach f Y c i := by
  intro j u
  obtain ⟨⟨ne,m⟩,v⟩ := mem_nach.mp u
  exact mem_nach.mpr ⟨⟨ne,s m⟩,v⟩

theorem nach_union (f : Bild21) (c : Fin 3) (i : Punkt) (d : Disjoint X Y) :
    (nach f (X ∪ Y) c i).card = (nach f X c i).card + (nach f Y c i).card := by
  have e : nach f (X ∪ Y) c i = nach f X c i ∪ nach f Y c i := by
    ext j
    simp only [mem_nach,mem_union]
    tauto
  rw [e,card_union_of_disjoint (Disjoint.mono (nach_sub _ _ _ _) (nach_sub _ _ _ _) d)]

theorem anz_union (f : Bild21) (c : Fin 3) (d : Disjoint X Y) :
    anz f (X ∪ Y) c = anz f X c + anz f Y c + ∑ i ∈ Y, (nach f X c i).card := by
  induction Y using Finset.induction_on with
  | empty => simp [anz]
  | @insert j Y n ih =>
    have u := disjoint_insert_right.mp d
    rw [union_insert,plus_grad f c (by simpa using And.intro u.1 n),plus_grad f c n,
      nach_union f c _ u.2,ih u.2,sum_insert n]
    omega

theorem anz_union_ge (f : Bild21) (c : Fin 3) (d : Disjoint X Y) {k : ℕ}
    (l : ∀ i ∈ Y, k ≤ (nach f X c i).card) :
    anz f X c + anz f Y c + Y.card*k ≤ anz f (X ∪ Y) c := by
  have := sum_le_sum (s := Y) (f := fun _ => k) (fun i m => l i m)
  rw [sum_const,smul_eq_mul] at this
  rw [anz_union f c d]
  omega

theorem anz_null : anz f X c = 0 ↔ Frei f c X := by
  simp only [anz,card_eq_zero,eq_empty_iff_forall_notMem,mem_filter,mem_powersetCard,Frei]
  exact ⟨fun h Q s q p => h Q ⟨⟨s,q⟩,p⟩,fun h Q m => h _ m.1.1 m.1.2 m.2⟩

theorem anz_pos (x : X.card = 2) (u : f X = some c) : 1 ≤ anz f X c :=
  card_pos.mpr ⟨X,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨Subset.rfl,x⟩,u⟩⟩

theorem anz_strikt (s : X ⊆ Y) (v : S ⊆ Y) (n : ¬ S ⊆ X) (p : S.card = 2)
    (u : f S = some c) : anz f X c < anz f Y c := by
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset_filter _ (powersetCard_mono s),?_⟩
  intro z
  have q : S ∈ (X.powersetCard 2).filter (fun Q => f Q = some c) := by
    rw [z]
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨v,p⟩,u⟩
  exact n (mem_powersetCard.mp (mem_filter.mp q).1).1
