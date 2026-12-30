/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLKuerzFeld
import ExplicitBound.ZLTrio

open Finset
namespace ZL
variable {d k D : ℕ} {X Y U : Finset (Fin d)} {c : Finset (Fin d) → Fin k}
  {a : Fin k} {x y : Fin d} {E R : Finset (Finset (Fin d))}

def armfeld (c : Finset (Fin d) → Fin k) (E : Finset (Finset (Fin d))) (x : Fin d) (a : Fin k) :=
  (fach c E a).filter fun e => x ∈ e

def grad (c : Finset (Fin d) → Fin k) (E : Finset (Finset (Fin d))) (x : Fin d) (a : Fin k) :=
  (armfeld c E x a).card

def Deckel (c : Finset (Fin d) → Fin k) (E : Finset (Finset (Fin d))) (X : Finset (Fin d)) (D : ℕ) :=
  ∀ x ∈ X, ∀ a, grad c E x a ≤ D

theorem Deckel.fach_grad (h : Deckel c E X D) (a : Fin k) : Grad X (fach c E a) D :=
  fun x hx => h x hx a

theorem grad_mono (sub : R ⊆ E) (x : Fin d) (a : Fin k) : grad c R x a ≤ grad c E x a :=
  card_le_card (filter_subset_filter _ (filter_subset_filter _ sub))

theorem Deckel.mono (h : Deckel c E X D) (sub : R ⊆ E) : Deckel c R X D :=
  fun x hx a => (grad_mono sub x a).trans (h x hx a)

def blatt (c : Finset (Fin d) → Fin k) (E : Finset (Finset (Fin d))) (x : Fin d) (a : Fin k)
    (Y : Finset (Fin d)) : Finset (Fin d) := Y.filter fun y => {x,y} ∈ fach c E a

theorem mem_blatt : y ∈ blatt c E x a Y ↔ y ∈ Y ∧ {x,y} ∈ E ∧ c {x,y} = a := by
  simp [blatt,fach]

theorem blatt_sub : blatt c E x a Y ⊆ Y := filter_subset _ _

theorem blatt_le (c : Finset (Fin d) → Fin k) (E : Finset (Finset (Fin d))) (x : Fin d) (a : Fin k)
    (Y : Finset (Fin d)) : (blatt c E x a Y).card ≤ grad c E x a := by
  let f (z : Fin d) : Finset (Fin d) := {x,z}
  have sub : (blatt c E x a Y).image f ⊆ armfeld c E x a := by
    intro e he
    obtain ⟨z,hz,rfl⟩ := mem_image.mp he
    exact mem_filter.mpr ⟨(mem_filter.mp hz).2,mem_insert_self _ _⟩
  have inj : Function.Injective f := by
    intro u v eq
    have hu : u ∈ f v := eq ▸ (show u ∈ f u by simp [f])
    have hv : v ∈ f u := eq.symm ▸ (show v ∈ f v by simp [f])
    simp only [f,mem_insert,mem_singleton] at hu hv
    grind
  rw [← card_image_of_injective _ inj]
  exact card_le_card sub

def Gegen (X Y : Finset (Fin d)) (E : Finset (Finset (Fin d))) : Prop :=
  ∀ x ∈ X, ∀ e ∈ E, x ∈ e → ∃ y ∈ Y, x ≠ y ∧ e = {x,y}

theorem Gegen.mono (h : Gegen X Y E) (sub : R ⊆ E) : Gegen X Y R :=
  fun x hx e he => h x hx e (sub he)

theorem innen_gegen (sub : E ⊆ X.powersetCard 2) : Gegen X X E := by
  intro x _ e he xe
  obtain ⟨ex,ee⟩ := mem_powersetCard.mp (sub he)
  obtain ⟨u,v,ne,rfl⟩ := card_eq_two.mp ee
  rcases mem_insert.mp xe with rfl|v'
  · exact ⟨v,ex (by simp),ne,rfl⟩
  obtain rfl := mem_singleton.mp v'
  exact ⟨u,ex (by simp),ne.symm,pair_comm _ _⟩

theorem Quer.gegenueber (h : Quer X Y E) (dis : Disjoint X Y) : Gegen X Y E := by
  intro x hx e he xe
  obtain ⟨a,ha,b,hb,rfl⟩ := h e he
  have xb : x ≠ b := fun eq => disjoint_left.mp dis hx (eq.symm ▸ hb)
  have xa : x = a := (mem_insert.mp xe).resolve_right (fun h => xb (mem_singleton.mp h))
  exact ⟨b,hb,xb,by rw [xa]⟩

theorem Gegen.grad_eq (h : Gegen X Y E) (hx : x ∈ X) (c : Finset (Fin d) → Fin k) (a : Fin k) :
    grad c E x a = (blatt c E x a Y).card := by
  apply le_antisymm _ (blatt_le _ _ _ _ _)
  apply le_trans _ (card_image_le (s := blatt c E x a Y) (f := fun z => ({x,z} : Finset (Fin d))))
  apply card_le_card
  intro e he
  obtain ⟨ee,xe⟩ := mem_filter.mp he
  obtain ⟨y,hy,_,rfl⟩ := h x hx e (mem_filter.mp ee).1 xe
  exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,ee⟩,rfl⟩

end ZL
