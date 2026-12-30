/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.L21KeinFuenf

open Finset
namespace Kern.ZN.L21
open Neuner
noncomputable section
open scoped Classical
variable {f : Bild21} {B : Finset Stelle21} {a : Fin 3} {X Y S T L : Stelle21} {i : Punkt}

structure Dicht (f : Bild21) (B : Finset Stelle21) (a : Fin 3) : Prop where
  feld : Feld f B
  gut : ∀ X : Stelle21, X.card = 9 → X ∉ B → 21 ≤ anz f X a

def Eng (f : Bild21) (a : Fin 3) (L : Stelle21) : Prop :=
  ∀ X ⊆ L, 5 ≤ X.card → ∃ Q ⊆ X, Q.card = 2 ∧ f Q = some a

theorem ergaenze (t : Y ⊆ nach f X a i) (r : Rein f a Y) (m : i ∈ X) {k : ℕ} (y : Y.card = k) :
    ∃ S ⊆ X, S.card = k+1 ∧ Rein f a S := by
  have n : i ∉ Y := fun b => selbst f X a i (t b)
  exact ⟨insert i Y,insert_subset m (t.trans (nach_sub _ _ _ _)),
    by rw [card_insert_of_notMem n,y],rein_add t r⟩

theorem Eng.drei (z : Eng f a L) (s : X ⊆ L) (x : X.card = 9) (u : 19 ≤ anz f X a) :
    ∃ S ⊆ X, S.card = 3 ∧ Rein f a S := by
  obtain ⟨i,m,n⟩ := nach_gross (f := f) (X := X) (a := a) (k := 4) (by omega)
  obtain ⟨Q,t,q,e⟩ := z _ ((nach_sub f X a i).trans s) n
  exact ergaenze t (rein_zwei q e) m q

theorem ausgrad (x : X.card = 9) (u : 21 ≤ anz f X a) :
    ∃ S ⊆ X, S.card = 3 ∧ Rein f a S := by
  obtain ⟨i,m,p⟩ := exists_max_image X (Neuner.grad f X a) (card_pos.mp (by omega))
  let N := nach f X a i
  have sub : N ⊆ X := nach_sub _ _ _ _
  have v : Neuner.grad f X a i = N.card := grad_nach f a m
  by_cases b : ∃ Q ⊆ N, Q.card = 2 ∧ f Q = some a
  · obtain ⟨Q,t,q,e⟩ := b
    exact ergaenze t (rein_zwei q e) m q
  have d (j) (y : j ∈ N) : Neuner.grad f X a j ≤ (X \ N).card := by
    rw [grad_nach f a (sub y)]
    apply card_le_card
    intro k w
    obtain ⟨⟨kj,kx⟩,e⟩ := mem_nach.mp w
    exact mem_sdiff.mpr ⟨kx,fun kn => b ⟨{j,k},insert_subset y (singleton_subset_iff.mpr kn),
      card_pair_eq_two_iff.mpr kj.symm,e⟩⟩
  have q := sum_le_sum (s := N) (g := fun _ => (X \ N).card) d
  have l := sum_le_sum (s := X \ N) (f := Neuner.grad f X a) (g := fun _ => N.card)
    (fun j w => (p j (mem_sdiff.mp w).1).trans v.le)
  have both := Nat.add_le_add l q
  rw [sum_sdiff sub,grad_summe,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
    card_sdiff_of_subset sub,x] at both
  have k := card_le_card sub
  have dn : N.card ≤ 9 := by omega
  have bound : ∀ r : Fin 10, (9-r.val)*r.val+r.val*(9-r.val) ≤ 40 := by decide
  have ex : (9-N.card)*N.card+N.card*(9-N.card) ≤ 40 := bound ⟨N.card,by omega⟩
  omega

theorem gut_innen (h : Feld f B) (x : 10 ≤ X.card) :
    ∃ S ⊆ X, S.card = 9 ∧ S ∉ B := by
  obtain ⟨T,ts,t⟩ := exists_subset_card_eq x
  by_contra! no
  have q : T.powersetCard 9 ⊆ B := fun Q v =>
    no Q ((mem_powersetCard.mp v).1.trans ts) (mem_powersetCard.mp v).2
  have k := (card_le_card q).trans h.few
  rw [card_powersetCard,t] at k
  exact (by decide : ¬ Nat.choose 10 9 ≤ 5) k

theorem Dicht.drei (h : Dicht f B a) (x : 10 ≤ X.card) :
    ∃ S ⊆ X, S.card = 3 ∧ Rein f a S := by
  obtain ⟨Y,s,y,u⟩ := gut_innen h.feld x
  obtain ⟨S,t,v,w⟩ := ausgrad y (h.gut _ y u)
  exact ⟨S,t.trans s,v,w⟩

end
end Kern.ZN.L21
