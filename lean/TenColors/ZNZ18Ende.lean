/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNZ18

open Finset
namespace Kern.ZN.Z18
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

theorem Data.pen (h : Data c P L H f) :
    816 * (∑ s, ∑ t, gift s * (h.block s t).card) ≤ 4900000 * (univ : Orders 18).card := by
  simp_rw [← mul_sum,h.count]
  rw [sum_eq_single (5 : S)]
  · have bound : (h.side 5).card ≤ freq univ (late c L H) 15 := by
      refine card_le_card fun p hp => mem_filter.mpr ⟨mem_univ _,?_⟩
      have g := h.atA (p := p) (s := 5) (mem_filter.mp hp).2 (by rfl)
      exact mem_filter.mpr ⟨mem_univ _,cut_size _ _ (by decide),(mem_group.mp g).2⟩
    have z := Nat.mul_le_mul_left (Nat.choose 18 15) bound
    rw [uniform _ (by decide),show Nat.choose 18 15 = 816 by decide] at z
    have b := z.trans (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans h.rare))
    rw [show gift 5 = 490000 by rfl]
    omega
  · intro s _ ne; simp [gift,ne]
  · simp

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
  have base : (∑ s, ∑ t, 14000 * (h.block s t).card) = 14000 * (univ : Orders 18).card := by
    simp_rw [← mul_sum,card]
  have pen := h.pen
  have other : 816 * (∑ s, ∑ t, gift t * (h.block s t).card) ≤ 4900000 * (univ : Orders 18).card := by
    rw [sum_comm]
    have f (t s) : (h.block s t).card = (h.flip.block t s).card := by
      rw [← h.mirror,card_image_of_injective _ (Function.LeftInverse.injective rev_rev)]
    simp_rw [f]
    exact h.flip.pen
  simp only [Nat.add_mul,sum_add_distrib,tt,base] at b
  simp only [cost_split,Nat.add_mul,sum_add_distrib] at lower upper
  omega

theorem main (four : Stufe 9 14 6 7 5) : Innen 10 18 7 5 := by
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

theorem result : Innen 10 18 7 5 :=
  main ⟨fun _ => innen (d := 12) ⟨fun _ => zwoelfB.dual,fun _ => zwoelfA.dual⟩ G14.result,
    fun _ => k14⟩
end Kern.ZN.Z18
