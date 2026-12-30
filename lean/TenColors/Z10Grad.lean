/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.Eins8f
import SevenColors.Kette

open Finset
namespace Kern.ZN.Z10
variable {α : Type} [DecidableEq α] {V : Finset α} {E : Finset (Finset α)}
    {x y : α} {m : ℕ}

def treffer (E : Finset (Finset α)) (X : Finset α) := E.filter (· ⊆ X)

def gut (V : Finset α) (E : Finset (Finset α)) (m : ℕ) :=
  (V.powersetCard (V.card-2)).filter fun U => (treffer E U).card + 3 ≤ m

def partner (V : Finset α) (E : Finset (Finset α)) (m : ℕ) (x : α) :=
  ((gut V E m).filter fun U => x ∉ U).card

def klasse (V : Finset α) (E : Finset (Finset α)) (r : ℕ) :=
  V.filter fun x => r ≤ eins8Grad E x

theorem grad_summe (g : Eins8Graph V E) :
    ∑ x ∈ V, eins8Grad E x = 2 * E.card := by
  unfold eins8Grad
  rw [count_swap V E (fun x e => x ∈ e)]
  have eq (e) (me : e ∈ E) : (V.filter fun x => x ∈ e).card = 2 := by
    obtain ⟨sz,sub⟩ := g e me
    rwa [show V.filter (fun x => x ∈ e) = e from by ext;simp;exact fun w => sub w]
  rw [sum_congr rfl eq,sum_const,smul_eq_mul,mul_comm]

theorem partner_summe (n : 2 ≤ V.card) (E : Finset (Finset α)) (m : ℕ) :
    ∑ x ∈ V, partner V E m x = 2 * (gut V E m).card := by
  unfold partner
  rw [count_swap V (gut V E m) (fun x U => x ∉ U)]
  have eq (U) (mu : U ∈ gut V E m) : (V.filter fun x => x ∉ U).card = 2 := by
    obtain ⟨s,e⟩ := mem_powersetCard.mp (mem_filter.mp mu).1
    rw [show V.filter (fun x => x ∉ U) = V \ U by ext;simp,card_sdiff_of_subset s]
    omega
  rw [sum_congr rfl eq,sum_const,smul_eq_mul,mul_comm]

theorem fort (g : Eins8Graph V E) (em : E.card = m) (xv : x ∈ V)
    (yv : y ∈ V) (ne : y ≠ x)
    (h : 3 ≤ eins8Grad E x ∨ 3 ≤ eins8Grad E y ∨
      4 ≤ eins8Grad E x + eins8Grad E y ∨
      3 ≤ eins8Grad E x + eins8Grad E y ∧ {x,y} ∉ E) :
    (V.erase x).erase y ∈ gut V E m := by
  have yx := mem_erase.mpr ⟨ne,yv⟩
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset y _).trans (erase_subset _ _),
    by rw [card_erase_of_mem yx,card_erase_of_mem xv];omega⟩,?_⟩
  let A := E.filter fun e => x ∈ e
  let B := E.filter fun e => y ∈ e
  let T := treffer E ((V.erase x).erase y)
  have size : T.card + (A ∪ B).card ≤ m := by
    have d : Disjoint T (A ∪ B) := by
      apply disjoint_left.mpr
      intro e et ab
      have sub := (mem_filter.mp et).2
      rcases mem_union.mp ab with a|b
      · exact notMem_erase x _ (erase_subset _ _ (sub (mem_filter.mp a).2))
      · exact notMem_erase y _ (sub (mem_filter.mp b).2)
    rw [← card_union_of_disjoint d,← em]
    exact card_le_card (union_subset (filter_subset _ _) (union_subset
      (filter_subset _ _) (filter_subset _ _)))
  suffices 3 ≤ (A ∪ B).card by change T.card + 3 ≤ m;omega
  have ab := card_union_add_card_inter A B
  have sub : A ∩ B ⊆ {{x,y}} := by
    intro e me
    obtain ⟨a,b⟩ := mem_inter.mp me
    apply mem_singleton.mpr
    exact (eq_of_subset_of_card_le
      (insert_subset (mem_filter.mp a).2 (singleton_subset_iff.mpr (mem_filter.mp b).2))
      (by rw [(g e (mem_filter.mp a).1).1,card_pair ne.symm])).symm
  have lim := card_le_card sub
  rw [card_singleton] at lim
  change 3 ≤ A.card ∨ 3 ≤ B.card ∨ 4 ≤ A.card + B.card ∨
    3 ≤ A.card + B.card ∧ {x,y} ∉ E at h
  rcases h with a|b|s|⟨s,u⟩
  · exact a.trans (card_le_card subset_union_left)
  · exact b.trans (card_le_card subset_union_right)
  · omega
  · have z : A ∩ B = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      have r := mem_singleton.mp (sub he)
      exact u (r ▸ (mem_filter.mp (mem_inter.mp he).1).1)
    rw [z,card_empty] at ab
    omega

theorem viele (g : Eins8Graph V E) (em : E.card = m) (xv : x ∈ V)
    {Y : Finset α} (ys : Y ⊆ V.erase x)
    (h : ∀ y ∈ Y, 3 ≤ eins8Grad E x ∨ 3 ≤ eins8Grad E y ∨
      4 ≤ eins8Grad E x + eins8Grad E y ∨
      3 ≤ eins8Grad E x + eins8Grad E y ∧ {x,y} ∉ E) :
    Y.card ≤ partner V E m x := by
  apply card_le_card_of_injOn (fun y => (V.erase x).erase y)
  · intro y hy
    obtain ⟨ne,v⟩ := mem_erase.mp (ys hy)
    exact mem_filter.mpr ⟨fort g em xv v ne (h _ hy),fun m => notMem_erase x _ (erase_subset _ _ m)⟩
  · intro y hy z _ e
    by_contra ne
    have m := mem_erase.mpr ⟨ne,ys hy⟩
    change (V.erase x).erase y = (V.erase x).erase z at e
    exact notMem_erase y _ (e.symm ▸ m)

theorem hoch (g : Eins8Graph V E) (em : E.card = m) (xv : x ∈ V) (ge : 3 ≤ eins8Grad E x) :
    V.card-1 ≤ partner V E m x := by
  rw [← card_erase_of_mem xv]
  exact viele g em xv (Subset.refl _) (fun _ _ => .inl ge)

theorem immer (g : Eins8Graph V E) (em : E.card = m) (xv : x ∈ V) (lt : eins8Grad E x < 3) :
    (klasse V E 3).card ≤ partner V E m x := by
  refine viele g em xv (fun y my => ?_) (fun _ my => .inr (.inl (mem_filter.mp my).2))
  obtain ⟨v,u⟩ := mem_filter.mp my
  exact mem_erase.mpr ⟨fun h => (h ▸ u : 3 ≤ eins8Grad E x).not_gt lt,v⟩

theorem nachbarn_frei (g : Eins8Graph V E) (em : E.card = m) (xv : x ∈ V)
    (r : ℕ) (e : 3 ≤ eins8Grad E x + r) :
    (klasse V E r).card - 1 - eins8Grad E x ≤ partner V E m x := by
  obtain ⟨N,_,size,_,all⟩ := g.nachbarn x
  let Y := (klasse V E r).erase x
  have bound : Y.card ≥ (klasse V E r).card - 1 := by
    unfold Y
    by_cases v : x ∈ klasse V E r
    · rw [card_erase_of_mem v]
    rw [erase_eq_of_notMem v]
    omega
  apply le_trans (b := (Y \ N).card)
  · have := card_sdiff_add_card_inter Y N
    have := card_le_card (show Y ∩ N ⊆ N from inter_subset_right)
    omega
  · refine viele g em xv (fun y h => erase_subset_erase x (filter_subset _ _) (mem_sdiff.mp h).1) ?_
    intro y my
    obtain ⟨v,ny⟩ := mem_sdiff.mp my
    obtain ⟨ne,cl⟩ := mem_erase.mp v
    have q := (mem_filter.mp cl).2
    refine .inr (.inr (.inr ⟨by omega,?_⟩))
    intro pair
    obtain ⟨z,zn,b⟩ := all _ pair (mem_insert_self _ _)
    have yz := mem_singleton.mp ((mem_insert.mp (show y ∈ ({x,z} : Finset α) by rw [← b];simp)).resolve_left ne)
    exact ny (yz.symm ▸ zn)

theorem grad_zwei (g : Eins8Graph V E) (em : E.card = m) (xv : x ∈ V)
    (eq : eins8Grad E x = 2) :
    max ((klasse V E 1).card-3) ((klasse V E 2).card-1) ≤ partner V E m x := by
  apply max_le
  · simpa only [eq,Nat.sub_sub] using nachbarn_frei g em xv 1 (by omega)
  rw [← card_erase_of_mem (show x ∈ klasse V E 2 from mem_filter.mpr ⟨xv,eq.ge⟩)]
  refine viele g em xv (erase_subset_erase _ (filter_subset _ _)) ?_
  intro y m
  have z : 2 ≤ eins8Grad E y := (mem_filter.mp (mem_erase.mp m).2).2
  exact .inr (.inr (.inl (by omega)))

theorem grad_eins (g : Eins8Graph V E) (em : E.card = m) (xv : x ∈ V)
    (eq : eins8Grad E x = 1) : (klasse V E 2).card-1 ≤ partner V E m x := by
  obtain ⟨N,_,size,_,all⟩ := g.nachbarn x
  have small := card_le_card (show klasse V E 2 ∩ N ⊆ N from inter_subset_right)
  have := card_sdiff_add_card_inter (klasse V E 2) N
  refine le_trans (b := (klasse V E 2 \ N).card) (by omega) (viele g em xv ?_ ?_)
  · intro y my
    obtain ⟨v,z⟩ := mem_filter.mp (mem_sdiff.mp my).1
    exact mem_erase.mpr ⟨fun h => by subst y;omega,v⟩
  · intro y my
    obtain ⟨v,ny⟩ := mem_sdiff.mp my
    have z := (mem_filter.mp v).2
    have ne : y ≠ x := fun h => by subst y;omega
    refine .inr (.inr (.inr ⟨by omega,?_⟩))
    intro pair
    obtain ⟨u,un,b⟩ := all _ pair (mem_insert_self _ _)
    have yu := mem_singleton.mp ((mem_insert.mp (show y ∈ ({x,u} : Finset α) by rw [← b];simp)).resolve_left ne)
    exact ny (yu.symm ▸ un)
end Kern.ZN.Z10
