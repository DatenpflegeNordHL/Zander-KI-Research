/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.L21Schwach
import TenColors.L21Zert

open Finset
namespace Kern.ZN.L21
open Neuner
noncomputable section
open scoped Classical
set_option maxHeartbeats 1300000
variable {f : Bild21} {E : Finset Stelle21} {a b c : Fin 3} {X Y S T : Stelle21} {i j : Punkt}

theorem Rahmen.a_fuenf (r : Rahmen f E a b c) (y : Y.card = 5) (g : 6 ≤ anz f Y b) :
    anz f Y a ≤ 1 := by
  obtain ⟨X,w⟩ := r.schwach y g
  have l := anz_union_ge f b w.dis (fun _ m => w.unten m)
  rw [w.drei] at l
  have t := r.acht (X := Y ∪ X) (by rw [card_union_of_disjoint w.dis,w.drei,y])
  omega

theorem Rahmen.sieben (r : Rahmen f E a b c) (y : Y.card = 5) (g : 6 ≤ anz f Y b)
    (u : anz f Y b ≤ 7) : anz f Y a = 1 ∧ anz f Y b = 7 := by
  have := r.c_fuenf y g
  have := r.a_fuenf y g
  have z := r.deckung Y
  rw [y,show Nat.choose 5 2 = 10 by decide] at z
  omega

theorem Rahmen.b_zwei (r : Rahmen f E a b c) (y : Y.card = 5) (h : anz f Y a = 1)
    (g : anz f Y b = 7) (w : Schwach f a b Y X) (m : i ∈ X) :
    (nach f Y b i).card ≤ 2 := by
  have l := r.acht (X := Y ∪ X) (by rw [card_union_of_disjoint w.dis,w.drei,y])
  rw [anz_union f b w.dis,← add_sum_erase _ _ m] at l
  have d := sum_le_sum (s := X.erase i) (f := fun _ => anz f Y a)
    (fun j z => w.unten (mem_erase.mp z).2)
  rw [sum_const,smul_eq_mul,card_erase_of_mem m,w.drei,h] at d
  omega
