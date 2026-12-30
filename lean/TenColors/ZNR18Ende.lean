/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNR18

open Finset
namespace Kern.ZN.R18
variable {k : ℕ} {c : Finset (Fin 18) → Fin k} {P L H : Finset (Fin k)} {f : Fin k}

theorem Data.part (h : Data c P L H f) (s : S) (M : Fam 18) (u : W) :
    (∑ t, pay (h.block s t) M u 19) = pay (h.side s) M u 19 :=
  (pay_split (fun p => h.flip.key (rev p)) (fun _ _ => mem_univ _)).symm

theorem Data.count (h : Data c P L H f) (s : S) :
    (∑ t, (h.block s t).card) = (h.side s).card :=
  (card_eq_sum_card_fiberwise (f := fun p => h.flip.key (rev p)) (fun _ _ => mem_univ _)).symm

theorem Data.half (h : Data c P L H f) :
    (∑ s, ∑ t, h.a s t) ≤ ∑ s, ∑ t, cost s * (h.block s t).card := by
  refine sum_le_sum fun s _ => ?_
  unfold Data.a
  rw [h.part,← mul_sum,h.count]
  exact h.low s

theorem Data.common (h : Data c P L H f) :
    (∑ s, ∑ t, pay (h.block s t) (group c (L ∩ H)) w 19) ≤
      total * (univ : Orders 18).card := by
  simp_rw [h.part]
  have z : (∑ s, pay (h.side s) (group c (L ∩ H)) w 19) =
      pay univ (group c (L ∩ H)) w 19 :=
    (pay_split h.key (fun _ _ => mem_univ _)).symm
  rw [z]
  change masse _ w ≤ _
  rw [← mass_group]
  have each (j) (hj : j ∈ L ∩ H) :
      masse (treffer c j) w ≤ hoechst 1 w [0] [18] * (univ : Orders 18).card := by
    obtain ⟨l,r⟩ := mem_inter.mp hj
    have b := masse_le 1 w (A := [0]) (B := [18]) (h.st.schmal j)
      (by simp) (by simp [l]) (by simp) (by simp [r])
    rwa [one_mul] at b
  refine (sum_le_sum each).trans ?_
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,h.cs,← Nat.mul_assoc,narrow]

theorem Data.exclude (h : Data c P L H f) : False := by
  have b := sum_le_sum (s := univ) (fun s _ =>
    sum_le_sum (s := univ) (fun t _ => h.bill s t))
  have card : (∑ s, ∑ t, (h.block s t).card) = (univ : Orders 18).card := by
    simp_rw [h.count]
    exact (card_eq_sum_card_fiberwise (f := h.key) (fun _ _ => mem_univ _)).symm
  have upper : (∑ s, ∑ t, h.flip.a t s) ≤ ∑ s, ∑ t, cost t * (h.block s t).card := by
    rw [sum_comm, sum_comm (f := fun s t => cost t * (h.block s t).card)]
    refine h.flip.half.trans ?_
    have f (s t) : (h.flip.block t s).card = (h.block s t).card := by
      rw [← h.mirror,card_image_of_injective _ (Function.LeftInverse.injective rev_rev)]
    simp_rw [f]
    exact le_rfl
  have lower := h.half
  have shared := h.common
  have pos : 0 < (univ : Orders 18).card := card_pos.mpr univ_nonempty
  have tt : (∑ s, ∑ t, total * (h.block s t).card) = total * (univ : Orders 18).card := by
    simp_rw [← mul_sum,card]
  simp only [Nat.add_mul,one_mul,sum_add_distrib,card,tt] at b
  omega

theorem result (four : Stufe 8 14 5 6 4) : Innen 9 18 6 4 := by
  intro k c P L H st cp cl ch cs old high
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < L.card)
  obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < H.card)
  let c' := fun X => if X = ∅ then x else if X = univ then y else c X
  have eq : ∀ X, Offen X → c' X = c X := fun X h => by simp [c',h.1,h.2]
  have g : Geschlossen c' P L H :=
    st.schliessen eq (by simpa [c'] using hx) (by simpa [c'] using hy)
  have st' : System c' P L H :=
    ⟨g.teilL,g.teilH,fun X _ => g.farben X trivial,
      fun X Y _ _ e b => g.frei X Y trivial trivial e (b.mono fun _ a => ⟨trivial,a.2⟩),
      fun X _ a b => g.unten X trivial a (b.mono fun _ z => ⟨trivial,z.2⟩),
      fun X _ a b => g.oben X trivial a (b.mono fun _ z => ⟨trivial,z.2⟩),
      fun i a b z => g.beide i a b (z.mono fun _ _ => trivial)⟩
  have one : (P \ (L ∪ H)).card = 1 := by
    rw [card_sdiff_of_subset (union_subset st.teilL st.teilH)]
    have := card_union_add_card_inter L H
    omega
  obtain ⟨f,hf⟩ := card_eq_one.mp one
  refine Data.exclude (c := c') (P := P) (L := L) (H := H) (f := f) ⟨st',g,cp,cl,ch,cs,hf,?_,?_,four⟩
  · intro X o a; rw [eq X o]; exact old X o a
  · intro X o a; unfold dual; rw [eq _ o.compl]; exact high X o a
end Kern.ZN.R18

theorem Kern.ZN.neun_zwei
    (g14 : Kern.ZN.Innen 9 14 7 6)
    (g26 : Kern.Stufe 8 22 3 4 1 → Kern.Stufe 7 20 2 4 1 → Kern.ZN.Innen 9 26 4 1) :
    ∀ s, Kern.Aus 9 30 3 3 s := Kern.ZN.neun_drei g14 Kern.ZN.R18.result g26
