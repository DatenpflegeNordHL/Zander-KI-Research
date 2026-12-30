/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.L21Wenig

open Finset
namespace Kern.ZN.L21
open Neuner
noncomputable section
open scoped Classical
variable {f : Bild21} {a : Fin 3} {X Y S : Stelle21} {i j : Punkt}

def nach (f : Bild21) (X : Stelle21) (a : Fin 3) (i : Punkt) :=
  (X.erase i).filter fun j => f {i,j} = some a

theorem mem_nach : j ∈ nach f X a i ↔ (j ≠ i ∧ j ∈ X) ∧ f {i,j} = some a := by
  simp only [nach,mem_filter,mem_erase]

theorem nach_sub (f : Bild21) (X : Stelle21) (a : Fin 3) (i : Punkt) : nach f X a i ⊆ X :=
  (filter_subset _ _).trans (erase_subset _ _)

theorem selbst (f : Bild21) (X : Stelle21) (a : Fin 3) (i : Punkt) : i ∉ nach f X a i :=
  fun m => (mem_nach.mp m).1.1 rfl

theorem grad_nach (f : Bild21) (a : Fin 3) (m : i ∈ X) :
    Neuner.grad f X a i = (nach f X a i).card := by
  let e (j : Punkt) : Stelle21 := {i,j}
  have eq : ((X.powersetCard 2).filter fun Q => f Q = some a ∧ i ∈ Q) =
      (nach f X a i).image e := by
    ext Q
    constructor
    · intro w
      obtain ⟨p,h,v⟩ := mem_filter.mp w
      obtain ⟨s,t⟩ := mem_powersetCard.mp p
      obtain ⟨j,g⟩ := card_eq_one.mp (show (Q.erase i).card = 1 by rw [card_erase_of_mem v,t])
      have n := mem_erase.mp (show j ∈ Q.erase i by rw [g];simp)
      have b : Q = e j := by rw [← insert_erase v,g]
      exact mem_image.mpr ⟨j,mem_nach.mpr ⟨⟨n.1,s n.2⟩,by change f (e j) = some a;rw [← b];exact h⟩,b.symm⟩
    intro w
    obtain ⟨j,b,rfl⟩ := mem_image.mp w
    obtain ⟨⟨n,v⟩,t⟩ := mem_nach.mp b
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset m (singleton_subset_iff.mpr v),
      card_pair_eq_two_iff.mpr n.symm⟩,t,mem_insert_self _ _⟩
  unfold Neuner.grad
  rw [eq,card_image_of_injOn]
  intro j u k _ g
  exact mem_singleton.mp ((mem_insert.mp
    (show j ∈ e k by rw [← g];simp [e])).resolve_left (mem_nach.mp u).1.1)

theorem grad_summe (f : Bild21) (X : Stelle21) (a : Fin 3) :
    ∑ i ∈ X, Neuner.grad f X a i = 2 * anz f X a := by
  let E := (X.powersetCard 2).filter fun Q => f Q = some a
  have eq (i : Punkt) : Neuner.grad f X a i = (E.filter fun Q => i ∈ Q).card := by
    simp only [E,filter_filter,Neuner.grad]
  simp_rw [eq]
  rw [count_swap X E (fun i Q => i ∈ Q)]
  have val (Q) (m : Q ∈ E) : (X.filter fun i => i ∈ Q).card = 2 := by
    obtain ⟨s,t⟩ := mem_powersetCard.mp (mem_filter.mp m).1
    rwa [show X.filter (fun i => i ∈ Q) = Q from by ext;simp;exact fun w => s w]
  rw [sum_congr rfl val,sum_const,smul_eq_mul,mul_comm]
  rfl

theorem nach_gross {k : ℕ} (u : X.card*k < 2*anz f X a) :
    ∃ i ∈ X, k < (nach f X a i).card := by
  by_contra! h
  have b := sum_le_sum (s := X) (f := fun i => Neuner.grad f X a i) (g := fun _ => k)
    (fun i m => (grad_nach f a m).le.trans (h i m))
  rw [grad_summe,sum_const,smul_eq_mul] at b
  omega

theorem grad_gleich (m : i ∈ X) (eq : i ≠ j) (n : f {i,j} ≠ some a) :
    Neuner.grad f X a i = Neuner.grad f (X.erase j) a i := by
  rw [grad_nach f a m,grad_nach f a (mem_erase.mpr ⟨eq,m⟩)]
  congr 1
  ext k
  simp only [mem_nach,mem_erase]
  by_cases v : k = j
  · subst k;simp [n]
  tauto

theorem rein_add (s : Y ⊆ nach f X a i) (r : Rein f a Y) : Rein f a (insert i Y) := by
  intro Q t q
  by_cases m : i ∈ Q
  · obtain ⟨j,e⟩ := card_eq_one.mp (show (Q.erase i).card = 1 by rw [card_erase_of_mem m,q])
    have u := mem_erase.mp (show j ∈ Q.erase i by rw [e];simp)
    rw [← insert_erase m,e]
    exact (mem_nach.mp (s ((mem_insert.mp (t u.2)).resolve_left u.1))).2
  exact r Q (fun j v => (mem_insert.mp (t v)).resolve_left (fun e => m (e ▸ v))) q

theorem rein_zwei (s : X.card = 2) (c : f X = some a) : Rein f a X :=
  fun Q u q => (eq_of_subset_of_card_le u (q.symm ▸ s.le : X.card ≤ Q.card)).symm ▸ c

end
end Kern.ZN.L21
