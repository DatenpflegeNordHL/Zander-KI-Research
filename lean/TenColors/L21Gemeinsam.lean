/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.L21Dreieck

open Finset
namespace Kern.ZN.L21
open Neuner
noncomputable section
open scoped Classical
variable {f : Bild21} {B : Finset Stelle21} {a : Fin 3} {X Y S T L : Stelle21} {i : Punkt}

theorem gemeinsam (g : ∀ i ∈ S, X.card ≤ (nach f X a i).card + 1) :
    ∃ V ⊆ X, X.card ≤ V.card + S.card ∧ ∀ i ∈ S, V ⊆ nach f X a i := by
  induction S using Finset.induction_on with
  | empty => exact ⟨X,Subset.rfl,by simp,by simp⟩
  | @insert i S n ih =>
    obtain ⟨W,t,p,w⟩ := ih (fun j m => g j (mem_insert_of_mem m))
    have step := g i (mem_insert_self _ _)
    refine ⟨W ∩ nach f X a i,inter_subset_left.trans t,?_,?_⟩
    · have := card_union_add_card_inter W (nach f X a i)
      have := card_le_card (union_subset t (nach_sub f X a i))
      rw [card_insert_of_notMem n];omega
    intro j m
    rcases mem_insert.mp m with rfl|b
    · exact inter_subset_right
    exact inter_subset_left.trans (w _ b)

theorem verbinde (r : Rein f a S) (v : Rein f a T) (g : ∀ i ∈ S, T ⊆ nach f X a i) :
    Rein f a (S ∪ T) := by
  induction S using Finset.induction_on with
  | empty => simpa using v
  | @insert i S n ih =>
    have u := ih (rein_mono r (subset_insert _ _)) (fun j m => g j (mem_insert_of_mem m))
    rw [insert_union]
    apply rein_add (X := S ∪ X) _ u
    intro j w
    rcases mem_union.mp w with m|m
    · have ne : j ≠ i := fun e => n (e ▸ m)
      exact mem_nach.mpr ⟨⟨ne,mem_union_left _ m⟩,r _
        (insert_subset_insert _ (singleton_subset_iff.mpr m)) (card_pair_eq_two_iff.mpr ne.symm)⟩
    obtain ⟨⟨ne,p⟩,c⟩ := mem_nach.mp (g _ (mem_insert_self _ _) m)
    exact mem_nach.mpr ⟨⟨ne,mem_union_right _ p⟩,c⟩

theorem Dicht.aussen (h : Dicht f B a) (z : Eng f a L) (s : X ⊆ L) (x : X.card = 8)
    (d : Disjoint X Y) (g : ∀ i ∈ Y, 7 ≤ (nach f X a i).card) : Y.card ≤ 9 := by
  by_contra! no
  obtain ⟨S,sy,sc,r⟩ := h.drei no
  obtain ⟨V,v,t,j⟩ := gemeinsam (X := X) (S := S) (a := a) (f := f)
    (by intro i m;have := g i (sy m);omega)
  obtain ⟨Q,q,e,c⟩ := z _ (v.trans s) (by omega)
  have k := verbinde r (rein_zwei e c) (fun i m => q.trans (j i m))
  have p := Disjoint.mono sy (q.trans v) d.symm
  exact kein_fuenf h.feld (by rw [card_union_of_disjoint p,sc,e]) k

theorem plus_grad (f : Bild21) (a : Fin 3) (n : i ∉ X) :
    anz f (insert i X) a = anz f X a + (nach f X a i).card := by
  rw [anz_ohne (insert i X) a i,grad_nach f a (mem_insert_self _ _),erase_insert n]
  have e : nach f (insert i X) a i = nach f X a i := by
    ext j
    simp only [mem_nach,mem_insert]
    tauto
  rw [e]

def erben (B : Finset Stelle21) (X : Stelle21) := B.filter (fun Y => X ⊆ Y)

theorem Dicht.acht (h : Dicht f B a) (z : Eng f a L) (s : X ⊆ L) (x : X.card = 8) :
    13 ≤ anz f X a ∧ (anz f X a ≤ 14 → 4 ≤ (erben B X).card) := by
  let V := Xᶜ.filter fun i => insert i X ∉ B
  let W := Xᶜ \ V
  have v : V ⊆ Xᶜ := filter_subset _ _
  have sub : W.image (fun i => insert i X) ⊆ erben B X := by
    intro Q m
    obtain ⟨i,p,rfl⟩ := mem_image.mp m
    obtain ⟨g,b⟩ := mem_sdiff.mp p
    have d : insert i X ∈ B := Classical.byContradiction fun a => b (mem_filter.mpr ⟨g,a⟩)
    exact mem_filter.mpr ⟨d,subset_insert _ _⟩
  have t := card_le_card sub
  have inj : Set.InjOn (fun i => insert i X) ↑W := by
    intro i hi j _ t
    change insert i X = insert j X at t
    exact (mem_insert.mp (show i ∈ insert j X by rw [← t];simp)).resolve_right
      (mem_compl.mp (mem_sdiff.mp hi).1)
  rw [card_image_of_injOn inj] at t
  have k : W.card = 13 - V.card := by
    unfold W
    rw [card_sdiff_of_subset v,card_compl,x,show Fintype.card Punkt = 21 by simp [Punkt]]
  have top : (erben B X).card ≤ 5 := (card_le_card (filter_subset _ _)).trans h.feld.few
  have adj (i) (m : i ∈ V) : 21 ≤ anz f X a + (nach f X a i).card := by
    obtain ⟨b,e⟩ := mem_filter.mp m
    rw [← plus_grad f a (mem_compl.mp b)]
    exact h.gut _ (by rw [card_insert_of_notMem (mem_compl.mp b),x]) e
  constructor
  · obtain ⟨i,m⟩ := card_pos.mp (by omega : 0 < V.card)
    have := adj i m
    have := card_le_card (nach_sub f X a i)
    omega
  intro small
  have d : Disjoint X V := Disjoint.mono_right v disjoint_compl_right
  have := h.aussen z s x d (by intro i m;have := adj i m;omega)
  omega

end
end Kern.ZN.L21
