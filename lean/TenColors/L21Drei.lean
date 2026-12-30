/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.L21Sieben

open Finset
namespace Kern.ZN.L21
open Neuner
noncomputable section
open scoped Classical
set_option maxHeartbeats 1300000
variable {f : Bild21} {E : Finset Stelle21} {a b c : Fin 3} {X Y S T : Stelle21} {i j : Punkt}

theorem Rahmen.grad_drei (r : Rahmen f E a b c) (y : Y.card = 5) (h : anz f Y a = 1)
    (g : anz f Y b = 7) (w : Schwach f a b Y X) (m : i ∈ X) :
    (nach f Y b i).card = 1 ∧ ∀ j ∈ Y, Neuner.grad f (insert i Y) b j = 3 := by
  have n := disjoint_right.mp w.dis m
  have v := r.b_zwei y h g w m
  have l := w.unten m
  have t := w.deck i m
  have lb (j) (z : j ∈ Y) : 2 + (nach f Y b i).card ≤ Neuner.grad f (insert i Y) b j := by
    have ne : j ≠ i := fun e => n (e ▸ z)
    have mem : j ∈ insert i Y := mem_insert_of_mem z
    have p := grad_ohne (f := f) (insert i Y) a ne
    rw [erase_insert n] at p
    have q := anz_ohne (f := f) Y a j
    have u := anz_ohne (f := f) (insert i Y) a j
    rw [plus_grad f a n] at u
    have low : 2 ≤ anz f ((insert i Y).erase j) a := by omega
    have eq : ((insert i Y).erase j).card = 5 := by
      rw [card_erase_of_mem mem,card_insert_of_notMem n,y]
    have up : anz f ((insert i Y).erase j) b ≤ 5 := by
      by_contra! e
      have := r.a_fuenf eq e
      omega
    have e := anz_ohne (f := f) (insert i Y) b j
    rw [plus_grad f b n] at e
    omega
  have p := grad_summe f (insert i Y) b
  rw [sum_insert n,plus_grad f b n] at p
  have q := anz_ohne (f := f) (insert i Y) b i
  rw [erase_insert n,plus_grad f b n] at q
  have sum := sum_le_sum lb
  rw [sum_const,smul_eq_mul,y] at sum
  refine ⟨by omega,?_⟩
  intro j z
  have s := sum_le_sum (s := Y.erase j) (f := fun _ => 2 + (nach f Y b i).card)
    (fun k u => lb k (mem_erase.mp u).2)
  rw [sum_const,smul_eq_mul,card_erase_of_mem z,y] at s
  rw [← add_sum_erase _ _ z] at p
  have := lb j z
  omega
