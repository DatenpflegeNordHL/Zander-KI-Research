/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNM20F

open Finset
namespace Kern.ZN.M20
variable {k : ℕ} {c : Finset (Fin 20) → Fin k} {P L H A D : Finset (Fin k)} {f : Fin k}
    {q r m : ℕ} {G : Orders 20}

theorem x_zero : ∀ i : Fin 18, x i i = 0 := by decide +kernel

theorem Data.lift (h : Data c P L H f) {t : Fin k} (tl : t ∈ L) (qr : q ≤ 17)
    (st : Stable G 0 q) (hit : ∀ p ∈ G, cut p q ∈ treffer c t)
    (dl : ∀ p ∈ G, ∀ i, q < i → i ≤ 20 → cut p i ∉ group c {t})
    (s : score c L H {t} q G) : score c L H ∅ 0 G := by
  have b := mark (G := G) (v := x q) (w := x q) h.st (singleton_subset_iff.mpr tl)
    (mem_singleton_self t) (by omega : q < 20) st hit (fun _ => le_rfl)
  have z : pay G (group c ({t} \ {t})) (x q) q = 0 := by simp [pay,group,freq]
  have z' : pay G (group c (({t} : Finset _).erase t)) (x q) q = 0 := by
    simpa only [sdiff_singleton_eq_erase] using z
  rw [z',add_zero] at b
  have zero : pay G (group c {t}) (x q) 21 = pay G (group c {t}) (x q) q := by
    rw [short _ (r := q+1) (by omega) dl]
    unfold pay
    rw [sum_range_succ,show x q q = 0 from x_zero ⟨q,by omega⟩,zero_mul,add_zero]
  unfold score at *
  rw [zero,Nat.add_mul] at s
  rw [show charge 0 (x 0) (x 0) = 0 by rfl,add_zero]
  omega

set_option maxHeartbeats 1300000
theorem Data.walk (h : Data c P L H f) (n : ℕ) (ln : 12 ≤ n) (un : n ≤ 18)
    (eq : A ∪ D = L \ H) (ca : A.card = num q) (st : Stable G 0 n)
    (dq : q=0 → D=∅) (bq : q=0 ∨ n ≤ q ∧ q ≤ 17)
    (late : ∀ p ∈ G, ∀ i, n ≤ i → i ≤ 20 → cut p i ∉ group c A ∧ cut p i ∉ treffer c f)
    (dl : ∀ p ∈ G, ∀ i, q < i → i ≤ 20 → cut p i ∉ group c D) :
    score c L H D q G := by
  induction n generalizing A D q G with
  | zero => omega
  | succ r ih =>
    by_cases small : r+1 = 12
    · refine h.bill (m := 0) (r := r+1) (by unfold good;omega) eq ca st dq
        (fun p hp i l => late p hp i l.le) dl ?_ ?_
      · exact fun p hp => iff_of_false (late p hp _ le_rfl (by omega)).1 (by decide)
      exact fun p hp => iff_of_false (late p hp _ le_rfl (by omega)).2 (by decide)
    refine split_score (fun p => c (cut p r)) fun t => ?_
    let E := G.filter (fun p => c (cut p r) = t)
    have se : Stable E 0 r := by
      intro p hp j e
      obtain ⟨pG,y⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨st p pG j (fun i a => e i (by omega)),
        by rw [← e r (.inr le_rfl)];exact y⟩
    have eA (p) (hp : p ∈ E) : cut p r ∈ group c A ↔ t ∈ A := by
      rw [mem_group,and_iff_right (offen_iff.mpr (by rw [cut_size p r (by omega)]; omega)),
        (mem_filter.mp hp).2]
    have eF (p) (hp : p ∈ E) : cut p r ∈ treffer c f ↔ t=f := by
      rw [mem_treffer,and_iff_right (offen_iff.mpr (by rw [cut_size p r (by omega)]; omega)),
        (mem_filter.mp hp).2]
    have next (p) (hp : p ∈ E) := late p (mem_filter.mp hp).1
    have dnext (p) (hp : p ∈ E) := dl p (mem_filter.mp hp).1
    have sa : A ⊆ L := (subset_union_left.trans eq.subset).trans sdiff_subset
    have af : t ∈ A → t ≠ f := by
      intro a z
      have l := sa a
      rw [z] at l
      have fl := mem_sdiff.mp (h.hf.symm ▸ (mem_singleton_self f) : f ∈ P \ (L ∪ H))
      exact fl.2 (mem_union_left _ l)
    by_cases tf : t=f
    · exact h.bill (m := 2) (by unfold good;omega) eq ca se dq next dnext
        (fun p hp => (eA p hp).trans (iff_of_false (fun a => af a tf) (by decide)))
        (fun p hp => (eF p hp).trans (iff_of_true tf rfl))
    by_cases ta : t ∈ A
    · by_cases z : q=0
      · subst q
        have dz := dq rfl
        subst D
        rw [union_empty] at eq
        have hit (p) (hp : p ∈ E) : cut p r ∈ treffer c t :=
          mem_treffer.mpr ⟨(mem_group.mp ((eA p hp).mpr ta)).1,(mem_filter.mp hp).2⟩
        have dl' (p) (hp : p ∈ E) (i) (l : r < i) (u : i ≤ 20) : cut p i ∉ group c {t} := by
          intro a
          obtain ⟨o,j⟩ := mem_group.mp a
          exact (next p hp i l u).1 (mem_group.mpr ⟨o,by rwa [mem_singleton.mp j]⟩)
        refine h.lift (sa ta) (by omega) se hit dl' (ih (A := A.erase t) (by omega) (by omega)
          ?_ ?_ se (by omega) (by omega) ?_ dl')
        · rw [union_comm,singleton_union,insert_erase ta,eq]
        · rw [card_erase_of_mem ta,ca,num,num,ite_eq_right (by omega : r ≠ 0)]
          rfl
        intro p hp i l u
        rcases l.eq_or_lt with rfl|b
        · refine ⟨fun a => ?_,fun a => tf ((eF p hp).mp a)⟩
          exact (mem_erase.mp (mem_group.mp a).2).1 (mem_filter.mp hp).2
        obtain ⟨a,b⟩ := next p hp i b u
        exact ⟨fun z => a (mem_group.mpr ⟨(mem_group.mp z).1,
          (mem_erase.mp (mem_group.mp z).2).2⟩),b⟩
      exact h.bill (m := 1) (by unfold good;omega) eq ca se dq next dnext
        (fun p hp => (eA p hp).trans (iff_of_true ta rfl))
        (fun p hp => (eF p hp).trans (iff_of_false tf (by decide)))
    refine ih (by omega) (by omega) eq ca se dq (by omega) ?_ dnext
    intro p hp i l u
    rcases l.eq_or_lt with rfl|b
    · exact ⟨fun a => ta ((eA p hp).mp a),fun a => tf ((eF p hp).mp a)⟩
    exact next p hp _ b u
end Kern.ZN.M20
