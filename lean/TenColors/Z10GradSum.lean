/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.Z10Grad

open Finset
namespace Kern.ZN.Z10
variable {α : Type} [DecidableEq α] {V : Finset α} {E : Finset (Finset α)}
    {m : ℕ}

def wert (a b c d r : ℕ) :=
  a + (if 1 ≤ r then b-a else 0) + (if 2 ≤ r then c-b else 0) +
  (if 3 ≤ r then d-c else 0)

def sumwert (n i j t a b c d : ℕ) :=
  n*a + i*(b-a) + j*(c-b) + t*(d-c)

theorem wert_summe (V : Finset α) (E : Finset (Finset α)) (a b c d : ℕ) :
    ∑ x ∈ V, wert a b c d (eins8Grad E x) =
    sumwert V.card (klasse V E 1).card (klasse V E 2).card (klasse V E 3).card a b c d := by
  simp only [wert,sumwert,klasse,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul]

theorem klasse_le {u v : ℕ} (h : u ≤ v) :
    (klasse V E v).card ≤ (klasse V E u).card := by
  exact card_le_card (fun _ z => mem_filter.mpr ⟨(mem_filter.mp z).1,h.trans (mem_filter.mp z).2⟩)

theorem grad_grenzen (g : Eins8Graph V E) :
    let i := (klasse V E 1).card
    let j := (klasse V E 2).card
    let t := (klasse V E 3).card
    i+j+t ≤ 2*E.card ∧ 2*E.card ≤ i+j+t*(V.card-3) := by
  dsimp only
  rw [← grad_summe g]
  constructor
  · have eq := wert_summe V E 0 1 2 3
    simp [sumwert] at eq
    rw [← eq]
    apply sum_le_sum
    intro x _
    unfold wert
    split_ifs <;> omega
  · have eq := wert_summe V E 0 1 2 (V.card-1)
    simp [sumwert,Nat.sub_sub] at eq
    rw [← eq]
    apply sum_le_sum
    intro x hx
    obtain ⟨N,s,size,_⟩ := g.nachbarn x
    have := card_le_card s
    rw [card_erase_of_mem hx] at this
    unfold wert
    split_ifs <;> omega

def mindest (n i j t : ℕ) :=
  sumwert n i j t t (max t (j-1)) (max (max t (j-1)) (i-3)) (n-1)

theorem partner_grenze (g : Eins8Graph V E) (em : E.card = m) (n : 2 ≤ V.card)
    (lt : (klasse V E 3).card < V.card) :
    mindest V.card (klasse V E 1).card (klasse V E 2).card (klasse V E 3).card ≤
      2 * (gut V E m).card := by
  let i := (klasse V E 1).card
  let j := (klasse V E 2).card
  let t := (klasse V E 3).card
  have iv : i ≤ V.card := card_filter_le _ _
  have jv : j ≤ V.card := card_filter_le _ _
  have tv : t < V.card := lt
  unfold mindest
  rw [← wert_summe,← partner_summe n]
  apply sum_le_sum
  intro x hx
  change wert t (max t (j-1)) (max (max t (j-1)) (i-3)) (V.card-1)
    (eins8Grad E x) ≤ partner V E m x
  by_cases z : 3 ≤ eins8Grad E x
  · apply le_trans _ (hoch g em hx z)
    unfold wert
    split_ifs <;> omega
  have a : t ≤ partner V E m x := immer g em hx (by omega)
  by_cases u : eins8Grad E x = 2
  · have b : max (i-3) (j-1) ≤ partner V E m x := grad_zwei g em hx u
    simp only [wert,u,ite_true,ite_false,show ¬ 3 ≤ 2 by decide,show 1 ≤ 2 by decide,le_refl]
    omega
  by_cases v : eins8Grad E x = 1
  · have b : j-1 ≤ partner V E m x := grad_eins g em hx v
    simp [wert,v]
    omega
  have x0 : eins8Grad E x = 0 := by omega
  simpa [wert,x0] using a
end Kern.ZN.Z10
