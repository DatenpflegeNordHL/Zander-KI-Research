/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLGebiet

open Finset
namespace ZL.Zahl
variable {d k r s : ℕ} {c : Finset (Fin d) → Fin k} {a b : Fin k} {K : Finset (Fin k)}
  {X Y W : Finset (Fin d)} {x : Fin d} {E : Finset (Finset (Fin d))}

def seite (E : Finset (Finset (Fin d))) (x : Fin d) := E.filter fun e => x ∈ e

def zwischen (c : Finset (Fin d) → Fin k) (K : Finset (Fin k))
    (X Y : Finset (Fin d)) :=
  (fremd c K (X ∪ Y)).filter fun e => ∃ x ∈ X, ∃ y ∈ Y, e = {x,y}

theorem zwischen_sub : zwischen c K X Y ⊆ fremd c K (X ∪ Y) := filter_subset _ _
theorem zwischen_quer : Quer X Y (zwischen c K X Y) := fun _ h => (mem_filter.mp h).2
theorem zwischen_leer : zwischen c K X ∅ = ∅ := by simp [zwischen]

theorem seite_alle (h : x ∈ W) : W.card ≤ 1 + (seite (W.powersetCard 2) x).card := by
  let f (z : Fin d) : Finset (Fin d) := {x,z}
  have sub : (W.erase x).image f ⊆ seite (W.powersetCard 2) x := by
    intro e he
    obtain ⟨y,hy,rfl⟩ := mem_image.mp he
    obtain ⟨ne,hy⟩ := mem_erase.mp hy
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset h (singleton_subset_iff.mpr hy),by simp [f,ne.symm]⟩,
      mem_insert_self _ _⟩
  have inj : Function.Injective f := by
    intro u v eq
    have hu : u ∈ f v := eq ▸ (show u ∈ f u by simp [f])
    have hv : v ∈ f u := eq.symm ▸ (show v ∈ f v by simp [f])
    simp only [f,mem_insert,mem_singleton] at hu hv
    grind
  have hh := card_le_card sub
  rw [card_image_of_injective _ inj,card_erase_of_mem h] at hh
  omega

theorem seite_summe (X : Finset (Fin d)) (E : Finset (Finset (Fin d))) :
    ∑ x ∈ X, (seite E x).card = ∑ e ∈ E, (X ∩ e).card := by
  have eq (x) : (seite E x).card = ∑ e ∈ E, if x ∈ e then 1 else (0:ℕ) := by
    rw [← sum_filter]
    simp [seite]
  simp_rw [eq]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro e _
  rw [← sum_filter,show X.filter (· ∈ e) = X ∩ e by ext; simp]
  simp

theorem seite_innen (sub : E ⊆ X.powersetCard 2) :
    ∑ x ∈ X, (seite E x).card = 2 * E.card := by
  rw [seite_summe]
  have eq (e) (he : e ∈ E) : (X ∩ e).card = 2 := by
    obtain ⟨h,n⟩ := mem_powersetCard.mp (sub he)
    rw [inter_eq_right.mpr h,n]
  rw [sum_congr rfl eq]
  simp [mul_comm]

theorem seite_quer (q : Quer X Y E) (dis : Disjoint X Y) :
    ∑ x ∈ X, (seite E x).card = E.card := by
  rw [seite_summe]
  have eq (e) (he : e ∈ E) : (X ∩ e).card = 1 := by
    obtain ⟨x,hx,y,hy,rfl⟩ := q e he
    have ny : y ∉ X := fun h => disjoint_left.mp dis h hy
    rw [show X ∩ ({x,y} : Finset (Fin d)) = {x} by
      ext z; simp only [mem_inter,mem_insert,mem_singleton]; grind]
    exact card_singleton _
  rw [sum_congr rfl eq]
  simp

theorem seite_wahl (hx : x ∈ X) (w : X ∪ Y = W) (a b : Fin k) (c : Finset (Fin d) → Fin k) :
    W.card ≤ 1 + grad c (W.powersetCard 2) x a + grad c (fremd c {a} W) x b +
      (seite (fremd c {a,b} X) x).card + (seite (zwischen c {a,b} X Y) x).card := by
  have xw : x ∈ W := w ▸ mem_union_left _ hx
  have sub : seite (W.powersetCard 2) x ⊆
      armfeld c (W.powersetCard 2) x a ∪ armfeld c (fremd c {a} W) x b ∪
      seite (fremd c {a,b} X) x ∪ seite (zwischen c {a,b} X Y) x := by
    intro e he
    obtain ⟨ew,xe⟩ := mem_filter.mp he
    by_cases ha : c e = a
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_filter.mpr ⟨mem_filter.mpr ⟨ew,ha⟩,xe⟩)))
    have fa : e ∈ fremd c {a} W := mem_filter.mpr ⟨ew,by simpa using ha⟩
    by_cases hb : c e = b
    · exact mem_union_left _ (mem_union_left _
        (mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨fa,hb⟩,xe⟩)))
    have col : c e ∉ ({a,b} : Finset (Fin k)) := by simp [ha,hb]
    obtain ⟨y,hy,ne,eq⟩ := innen_gegen (Subset.refl (W.powersetCard 2)) x xw e ew xe
    rw [← w] at hy
    rcases mem_union.mp hy with hy|hy
    · have ex : e ⊆ X := by rw [eq]; exact insert_subset hx (singleton_subset_iff.mpr hy)
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨ex,(mem_powersetCard.mp ew).2⟩,col⟩,xe⟩))
    · have fe : e ∈ fremd c {a,b} (X ∪ Y) := by rw [w]; exact mem_filter.mpr ⟨ew,col⟩
      exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨fe,x,hx,y,hy,eq⟩,xe⟩)
  have old := seite_alle xw
  have tot := (card_le_card sub).trans (card_union_le _ _)
  have aux {A B C : Finset (Finset (Fin d))} : (A ∪ B ∪ C).card ≤ A.card + B.card + C.card :=
    (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  unfold grad
  exact le_trans old (by
    have lem := tot.trans (Nat.add_le_add_right aux _)
    omega)

theorem bilanz (w : X ∪ Y = W) (dis : Disjoint X Y)
    (red : ∀ x ∈ X, 1 + grad c (W.powersetCard 2) x a ≤ r)
    (blue : ∀ x ∈ X, grad c (fremd c {a} W) x b ≤ s) :
    X.card * W.card ≤ X.card * (r+s) + 2 * (fremd c {a,b} X).card +
      (zwischen c {a,b} X Y).card := by
  have forx (x) (hx : x ∈ X) :
      W.card ≤ r+s + (seite (fremd c {a,b} X) x).card + (seite (zwischen c {a,b} X Y) x).card :=
    (seite_wahl hx w a b c).trans (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add (red x hx) (blue x hx)) _) _)
  have t := sum_le_sum forx
  rw [sum_add_distrib,sum_add_distrib,seite_innen (fremd_sub _ _ _),
    seite_quer zwischen_quer dis,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at t
  exact t

theorem nur_rot (a : Fin k) (x : Fin d) (W : Finset (Fin d)) (c : Finset (Fin d) → Fin k) :
    grad c (fremd c {a} W) x a ≤ 0 := by
  simp [grad,armfeld,fach_leer (Subset.refl (fremd c {a} W)) (mem_singleton_self a)]

theorem bilanz_rot (w : X ∪ Y = W) (dis : Disjoint X Y)
    (red : ∀ x ∈ X, 1 + grad c (W.powersetCard 2) x a ≤ r) :
    X.card * W.card ≤ X.card * r + 2 * (fremd c {a} X).card + (zwischen c {a} X Y).card := by
  simpa using bilanz w dis red (fun x _ => nur_rot a x W c)
end ZL.Zahl
