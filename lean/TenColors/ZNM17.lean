/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNM17F

open Finset
namespace Kern.ZN.M17
variable {k : ℕ} {c : Finset (Fin 17) → Fin k} {P L H : Finset (Fin k)} {f : Fin k}
theorem Data.shared (h : Data c P L H f) :
    pay univ (group c (L ∩ H)) w 18 ≤ total * (univ : Orders 17).card := by
  change masse _ w ≤ _
  rw [← mass_group]
  have each (j) (hj : j ∈ L ∩ H) :
      masse (treffer c j) w ≤ hoechst 1 w [0] [17] * (univ : Orders 17).card := by
    obtain ⟨l,r⟩ := mem_inter.mp hj
    have b := masse_le 1 w (A := [0]) (B := [17]) (h.st.schmal j)
      (by simp) (by simp [l]) (by simp) (by simp [r])
    rwa [one_mul] at b
  refine (sum_le_sum each).trans ?_
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,h.cs,← Nat.mul_assoc,narrow]

theorem Data.upper (h : Data c P L H f) :
    pay univ (group c (H \ L)) w 18 ≤ 596518 * (univ : Orders 17).card := by
  change masse _ w ≤ _
  rw [← mass_group]
  have each (j) (hj : j ∈ H \ L) :
      masse (treffer c j) w ≤ hoechst 1 w [12,13,14,15,16] [17] * (univ : Orders 17).card := by
    obtain ⟨r,l⟩ := mem_sdiff.mp hj
    have b := masse_le 1 w (A := [12,13,14,15,16]) (B := [17]) (h.st.schmal j)
      (by simp [l]) (fun _ x a => ?_) (by simp) (by simp [r])
    · rwa [one_mul] at b
    obtain ⟨o,e⟩ := mem_treffer.mp a
    have g := h.cap x o (by rw [e];exact hj)
    have := offen_iff.mp o
    simp only [List.mem_cons,List.not_mem_nil]
    omega
  have one : (H \ L).card = 1 := by rw [Diff,inter_comm,h.ch,h.cs]
  refine (sum_le_sum each).trans ?_
  have it : 1 * hoechst 1 w [12,13,14,15,16] [17] = 596518 := by rw [one_mul,blue]
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,one,← Nat.mul_assoc,it]

theorem Data.exclude (h : Data c P L H f) : False := by
  have b := sum_le_sum (s := univ) (fun s _ => h.bill s)
  have card : (∑ s, (h.side s).card) = (univ : Orders 17).card :=
    (card_eq_sum_card_fiberwise (f := h.key) (fun _ _ => mem_univ _)).symm
  have part (M : Fam 17) : (∑ s, pay (h.side s) M w 18) = pay univ M w 18 :=
    (pay_split h.key (fun _ _ => mem_univ _)).symm
  rw [← mul_sum,card,sum_add_distrib,part,part] at b
  have pos : 0 < (univ : Orders 17).card := card_pos.mpr univ_nonempty
  have a := h.shared
  have u := h.upper
  rw [Nat.add_mul,Nat.add_mul] at b
  omega

theorem result (st : System c P L H) (cp : P.card = 6) (cl : L.card = 2)
    (ch : H.card = 4) (cs : (L ∩ H).card = 1)
    (cap : ∀ X, Offen X → c X ∈ L \ H → X.card ≤ 5) : False := by
  have one : (P \ (H ∪ L)).card = 1 := by
    rw [card_sdiff_of_subset (union_subset st.teilH st.teilL),union_comm]
    have := card_union_add_card_inter L H
    omega
  obtain ⟨f,hf⟩ := card_eq_one.mp one
  refine Data.exclude (c := dual c) (P := P) (L := H) (H := L) (f := f)
    ⟨st.spiegel,ch,cl,by rw [inter_comm,cs],hf,?_⟩
  intro X o a
  have z := cap Xᶜ o.compl a
  rw [card_compl,Fintype.card_fin] at z
  omega
end Kern.ZN.M17
