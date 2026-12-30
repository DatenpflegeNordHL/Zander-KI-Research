/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.Z10Achter

open Finset
namespace Kern.ZN.Z10
variable {k : ℕ} {c : Finset (Fin 32) → Fin k} {P L H D : Finset (Fin k)}
    {X Y R : Finset (Fin 32)} {a b : Fin k}

def Gleich (c : Finset (Fin 32) → Fin k) (X : Finset (Fin 32)) (a : Fin k) :=
  ∀ x ∈ X, c {x} = a

theorem Gleich.sub (g : Gleich c X a) (s : Y ⊆ X) : Gleich c Y a :=
  fun _ m => g _ (s m)

theorem Gleich.sperrt (g : Gleich c X a) (sz : 6 ≤ X.card) : Sperre c X a := by
  apply rang (A := X.powersetCard 1) (Subset.refl _) (by decide) (by omega)
  · rwa [card_powersetCard,Nat.choose_one_right]
  intro U m
  obtain ⟨s,v⟩ := mem_powersetCard.mp m
  obtain ⟨x,rfl⟩ := card_eq_one.mp v
  exact g x (singleton_subset_iff.mp s)

theorem Start.innen (h : Start c P L H) (g : Gleich c X a) (big : 11 ≤ X.card)
    (s : R ⊆ X) (r : R.card = 2) : c R ∈ L := by
  by_contra neu
  obtain ⟨x,m⟩ := card_pos.mp (show 0 < X.card by omega)
  have ma : a ∈ L := by rw [← g x m];exact h.ein _
  have p : Paar c P L H R a 2 := ⟨h,r,by decide,neu,ma⟩
  have all (V) (v : V ⊆ X) (sz : 6 ≤ V.card) : Weg c H V a :=
    weg_alt h.st ma ((g.sub v).sperrt sz)
  obtain ⟨W,t,u,n⟩ := exists_subsuperset_card_eq s (by omega : R.card ≤ 11) big
  obtain ⟨U,hu,_,lim⟩ := p.eng_elf t n (by
    intro V hv
    obtain ⟨_,vw,sz⟩ := im.mp hv
    exact all V (vw.trans u) (by omega))
  obtain ⟨q,w,v⟩ := im.mp hu
  have z := lim _ (Subset.refl _) (by
    intro V hv
    obtain ⟨_,vu,sz⟩ := im.mp hv
    exact all V (vu.trans (w.trans u)) (by omega))
  rw [fach_zahl q (by omega),r,v] at z
  exact absurd z (by decide)

theorem rein (g : Geschlossen c P L H) :
    ∃ V : Finset (Fin 32), 32 ≤ V.card + 5 * (L ∩ H).card ∧
      ∀ X ⊆ V, X.Nonempty → c X ∉ L ∩ H := by
  classical
  let D := univ.filter fun X => X.Nonempty ∧ c X ∈ L ∩ H
  obtain ⟨K,kd,le,_,deckt⟩ := zwei8_minimal (c := c) D (L ∩ H)
    (fun _ hx => (mem_filter.mp hx).2.2)
    (fun i hi s => g.beide i (mem_inter.mp hi).1 (mem_inter.mp hi).2 (s.mono fun _ _ => trivial))
  let p (X : Finset (Fin 32)) := if m : X.Nonempty then X.min' m else 0
  let V := (K.image p)ᶜ
  refine ⟨V,?_,?_⟩
  · have l : (K.image p).card ≤ K.card := card_image_le
    unfold V
    rw [card_compl,Fintype.card_fin]
    omega
  intro X s nx m
  obtain ⟨Y,y,yx⟩ := deckt X (mem_filter.mpr ⟨mem_univ _,nx,m⟩)
  have ny := (mem_filter.mp (kd y)).2.1
  have z : p Y ∈ Y := by simp only [p,dite_eq_left ny];exact min'_mem Y ny
  exact mem_compl.mp (s (yx z)) (mem_image_of_mem p y)

theorem klasse_gross {V : Finset (Fin 32)} (m : ∀ x ∈ V, c {x} ∈ D)
    {n : ℕ} (size : D.card * n < V.card) :
    ∃ a ∈ D, ∃ X ⊆ V, n < X.card ∧ Gleich c X a := by
  by_contra! h
  rw [mul_comm] at size
  refine size.not_ge (card_le_mul_card_image_of_maps_to (f := fun x => c {x}) m n ?_)
  intro t ht
  by_contra! large
  exact h t ht _ (filter_subset _ V) large (fun _ hy => (mem_filter.mp hy).2)

end Kern.ZN.Z10
