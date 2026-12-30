/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNG14Sum
import TenColors.ZNR18Ende

open Finset
namespace Kern.ZN.G14
variable {k : ℕ} {c : X → Fin k} {P L H : Finset (Fin k)}

def marks (c : X → Fin k) (L H : Finset (Fin k)) (i : ℕ) :=
  (powersetCard i (univ : X)).filter fun V => c V ∈ L ∩ H

theorem limit (st : System c P L H) (cs : (L ∩ H).card = 6)
    (i : ℕ) (lo : 0 < i) (hi : i < 14) : (marks c L H i).card ≤ 30 := by
  rw [show 30 = 5 * (L ∩ H).card by rw [cs]]
  refine card_le_mul_card_image_of_maps_to (f := c) (fun _ m => (mem_filter.mp m).2) 5 ?_
  intro t ht
  by_contra! h
  have eq (V) (m : V ∈ (marks c L H i).filter fun V => c V = t) :=
    (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp m).1).1).2
  exact st.beide _ (mem_inter.mp ht).1 (mem_inter.mp ht).2
    (sechs_ebene h (fun V m => ⟨(mem_filter.mp m).2,offen_iff.mpr (by rw [eq V m];omega)⟩) eq)

def poor (c : X → Fin k) (L H : Finset (Fin k)) :=
  (powersetCard 5 (univ : X)).filter fun V => 5 ≤ cnt (marks c L H 2) V

theorem few (st : System c P L H) (cs : (L ∩ H).card = 6) :
    (poor c L H).card ≤ 913 := by
  have h := rare (E := marks c L H 2) (fun _ m => (mem_powersetCard.mp (mem_filter.mp m).1).2)
    (limit st cs 2 (by decide) (by decide))
  simpa only [B,bad,← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_one,poor] using h

theorem block (st : System c P L H) (cl : L.card = 7) (cs : (L ∩ H).card = 6)
    (old : ∀ V, Offen V → V.card ≤ 2 → c V ∈ L)
    {V W : X} (v5 : V.card = 5) (good : V ∉ poor c L H)
    (sub : V ⊆ W) (ow : Offen W) (nw : c W ∉ L ∩ H) : c W ∉ L := by
  intro w
  have one : (L \ (L ∩ H)).card = 1 := by rw [card_sdiff_of_subset inter_subset_left,cl,cs]
  have z : cnt (marks c L H 2) V < 5 :=
    lt_of_not_ge (fun h => good (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,v5⟩,h⟩))
  simp only [cnt,bit,decide_eq_true_eq,← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,
      Nat.mul_one] at z
  have size : (powersetCard 2 V).card = 10 := by rw [card_powersetCard,v5];decide
  have six : 6 ≤ ((powersetCard 2 V).filter fun e => ¬ e ∈ marks c L H 2).card := by
    have balance := card_filter_add_card_filter_not (s := powersetCard 2 V) (· ∈ marks c L H 2)
    have upper : ((powersetCard 2 V).filter fun e => e ∈ marks c L H 2).card < 5 := z
    exact (by omega : 6 ≤ 10 - ((powersetCard 2 V).filter fun e => e ∈ marks c L H 2).card).trans (by rw [← size,← balance,Nat.add_sub_cancel_left])
  apply st.unten _ ow w
  refine sechs_ebene six ?_ (fun _ m => (mem_powersetCard.mp (mem_filter.mp m).1).2)
  intro e he
  obtain ⟨es,e2⟩ := mem_powersetCard.mp (mem_filter.mp he).1
  have oe : Offen e := offen_iff.mpr (by omega)
  have ne : c e ∉ L ∩ H := fun h =>
    (mem_filter.mp he).2 (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,e2⟩,h⟩)
  have eq : c e = c W := by
    obtain ⟨t,ht⟩ := card_eq_one.mp one
    exact (mem_singleton.mp (ht ▸ (mem_sdiff.mpr ⟨old e oe e2.le,ne⟩ :
      c e ∈ L \ (L ∩ H)) : c e ∈ ({t} : Finset (Fin k)))).trans
        (mem_singleton.mp (ht ▸ (mem_sdiff.mpr ⟨w,nw⟩ :
          c W ∈ L \ (L ∩ H)) : c W ∈ ({t} : Finset (Fin k)))).symm
  have := card_le_card sub
  exact ⟨eq,oe,Finset.ssubset_iff_subset_ne.mpr ⟨es.trans sub,fun h => by rw [h] at e2;omega⟩⟩
end Kern.ZN.G14
