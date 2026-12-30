/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNR22Rand
import TenColors.ZNR22Z

open Finset
namespace Kern.ZN.R22
variable {k : ℕ} {c : Finset (Fin 22) → Fin k} {P L H : Finset (Fin k)} {f : Fin k}

theorem triple (h : Data c P L H) : (L \ H).card = 3 := by rw [Diff,h.cl,h.cs]

theorem cut19r (h : Data c P L H) (G : Orders 22) (w : W) :
    pay G (group c (L \ H)) w 20 = pay G (group c (L \ H)) w 19 := by
  have hz : freq G (group c (L \ H)) 19 = 0 := by
    refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun p _ hit => ?_)
    exact h.cap (cut_size p 19 (by decide)) (mem_group.mp hit).2
  unfold pay
  rw [sum_range_succ, hz, mul_zero, add_zero]

theorem upper22 (h : Data c P L H) :
    pay univ (group c (H \ L)) u 20 ≤ 3254388 * (univ : Orders 22).card := by
  have trunc : pay univ (group (dual c) (H \ L)) vu 20 = masse (group (dual c) (H \ L)) vu := by
    refine sum_subset (range_mono (by decide : 20 ≤ 22+1)) fun i hi outi => ?_
    have a := Nat.le_of_not_gt (mt mem_range.mpr outi)
    have b := mem_range.mp hi
    have e : freq univ (group (dual c) (H \ L)) i = 0 := by
      refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun p _ hit => ?_)
      obtain ⟨o,m⟩ := mem_group.mp hit
      apply (mem_sdiff.mp m).2
      have l := h.flip.high _ o.compl (by rw [card_compl, Fintype.card_fin, cut_size _ _ (by omega)]; omega)
      unfold dual at l
      rwa [compl_compl] at l
    exact (congrArg (vu i * ·) e).trans (mul_zero _)
  unfold vu at trunc
  rw [truncate _ _ u_zero, ← flip_mass, ← trunc, cut19r h.flip]
  have b := price_bound (G := univ) (w := vu) h.flip.st sdiff_subset fee2 3 0 (triple h.flip)
    (by decide : 19 ≤ 22) (fun _ _ q _ => mem_univ q)
  rw [val2] at b
  exact b

theorem shared22 (h : Data c P L H) :
    pay univ (group c (L ∩ H)) u 20 ≤ 19804 * (univ : Orders 22).card := by
  rw [truncate _ _ u_zero,← mass_group]
  have each (t) (ht : t ∈ L ∩ H) :
      masse (treffer c t) u ≤ 9902 * (univ : Orders 22).card := by
    obtain ⟨l,r⟩ := mem_inter.mp ht
    have b := masse_le 1 u (A := [0]) (B := [22]) (h.st.schmal t)
      (by simp) (by simp [l]) (by simp) (by simp [r])
    rwa [one_mul,narrow] at b
  refine (sum_le_sum each).trans ?_
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,h.cs,← Nat.mul_assoc,show (2:ℕ)*9902=19804 by rfl]

theorem coverR (h : Data c P L H) (hF : P \ (L ∪ H) = {f})
    (G : Orders 22) {i : ℕ} (i0 : 0 < i) (i20 : i < 20) :
    G.card ≤ freq G (group c (L \ H)) i + freq G (treffer c f) i +
      freq G (group c (H \ L)) i + freq G (group c (L ∩ H)) i := by
  let A := G.filter (fun p => cut p i ∈ group c (L \ H))
  let F := G.filter (fun p => cut p i ∈ treffer c f)
  let U := G.filter (fun p => cut p i ∈ group c (H \ L))
  let T := G.filter (fun p => cut p i ∈ group c (L ∩ H))
  have sub : G ⊆ A ∪ F ∪ U ∪ T := by
    intro p hp
    have o : Offen (cut p i) := offen_iff.mpr (by rw [cut_size p i (by omega)]; omega)
    have m := h.st.farben _ o
    simp only [A,F,U,T,mem_union,mem_filter,hp,true_and,mem_group,mem_treffer,o,mem_sdiff]
    by_cases l : c (cut p i) ∈ L
    · by_cases r : c (cut p i) ∈ H
      · exact .inr (mem_inter.mpr ⟨l,r⟩)
      · exact .inl (.inl (.inl ⟨l,r⟩))
    · by_cases r : c (cut p i) ∈ H
      · exact .inl (.inr ⟨r,l⟩)
      · have mf : c (cut p i) ∈ P \ (L ∪ H) := mem_sdiff.mpr ⟨m,by simp [l,r]⟩
        exact .inl (.inl (.inr (mem_singleton.mp (hF ▸ mf))))
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right ?_ _))
  exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le A F) _)

theorem cover22 (h : Data c P L H) (hF : P \ (L ∪ H) = {f})
    (G : Orders 22) {w : W} (zero : w 0 = 0) (le : ∀ i : Fin 20, w i ≤ u i) :
    ((List.range 20).map w).sum * G.card ≤
    pay G (group c (L \ H)) w 20 + pay G (treffer c f) w 20 +
    pay G (group c (H \ L)) u 20 + pay G (group c (L ∩ H)) u 20 := by
  unfold pay
  rw [list_sum, sum_mul, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  by_cases e : i = 0
  · rw [e,zero,zero_mul]; exact Nat.zero_le _
  have lt := mem_range.mp hi
  have cmp : w i ≤ u i := le ⟨i,lt⟩
  refine (Nat.mul_le_mul_left (w i) (coverR h hF G (by omega) lt)).trans ?_
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
  exact Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ cmp))
    (Nat.mul_le_mul_right _ cmp)

theorem need22 (h : Data c P L H) (hF : P \ (L ∪ H) = {f})
    {G : Orders 22} (st : Stable G 0 19) (s : Bool)
    (obs : ∀ p ∈ G, cut p 19 ∈ treffer c f ↔ s = true) :
    3274964 * G.card ≤ pay G (group c (H \ L)) u 20 + pay G (group c (L ∩ H)) u 20 := by
  have lower (w : W) (z : Fees) : pay G (group c (L \ H)) w 20 ≤ price z 3 0 19 w * G.card := by
    rw [cut19r h]
    exact price_bound h.st sdiff_subset z 3 0 (triple h) (by decide) st
  have free := free_bound (h.st.schmal f) st (by decide) obs
  cases s
  · have all := cover22 h hF G (by decide) le0
    have a := lower v0 fee0
    have b := free v0
    rw [total0] at all
    rw [val0] at a
    simp only [Bool.false_eq_true, ite_false, Nat.reduceAdd, bound0] at b
    omega
  · have all := cover22 h hF G (w := v1) (by decide) le1
    have a := lower v1 fee1
    have b := free v1
    rw [total1] at all
    rw [val1] at a
    simp only [ite_true, Nat.reduceAdd, bound1] at b
    omega

theorem exclude (h : Data c P L H) : False := by
  have one : (P \ (L ∪ H)).card = 1 := by
    rw [card_sdiff_of_subset (union_subset h.st.teilL h.st.teilH)]
    have := card_union_add_card_inter L H
    have := h.cl; have := h.ch; have := h.cs; have := h.cp
    omega
  obtain ⟨f,hF⟩ := card_eq_one.mp one
  let tag := fun p : Equiv.Perm (Fin 22) => decide (cut p 19 ∈ treffer c f)
  let D := fun s => (univ : Orders 22).filter fun p => tag p = s
  have full : ∀ p ∈ (univ : Orders 22), tag p ∈ (univ : Finset Bool) := fun _ _ => mem_univ _
  have bill : 3274964 * (univ : Orders 22).card ≤
      pay univ (group c (H \ L)) u 20 + pay univ (group c (L ∩ H)) u 20 := by
    rw [card_eq_sum_card_fiberwise full, mul_sum, pay_split tag full,
      pay_split (M := group c (L ∩ H)) tag full, ← sum_add_distrib]
    refine sum_le_sum fun s _ => need22 h hF (G := D s) ?_ s ?_
    · intro p hp q eq
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      change decide (cut q 19 ∈ treffer c f) = s
      rw [← eq 19 (.inr le_rfl)]
      exact (mem_filter.mp hp).2
    · intro p hp
      rw [← (mem_filter.mp hp).2]
      exact decide_eq_true_iff.symm
  have up :=  upper22 h
  have b := shared22 h
  have pos : 0 < (univ : Orders 22).card := card_pos.mpr univ_nonempty
  omega

theorem result (four : Stufe 8 18 4 5 2) (six : Stufe 7 16 3 5 2) : Innen 9 22 5 2 := by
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
  refine exclude (c := c') (P := P) (L := L) (H := H) ⟨st',g,cp,cl,ch,cs,?_,?_,four,six⟩
  · intro X o a; rw [eq X o]; exact old X o a
  · intro X o a; unfold dual; rw [eq _ o.compl]; exact high X o a
end Kern.ZN.R22
