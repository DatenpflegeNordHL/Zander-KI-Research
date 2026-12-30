/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.L21Gemeinsam

open Finset
namespace Kern.ZN.L21
open Neuner
noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000
variable {f : Bild21} {E : Finset Stelle21} {a b c : Fin 3} {X Y S T : Stelle21} {i j : Punkt}

structure Rahmen (f : Bild21) (E : Finset Stelle21) (a b c : Fin 3) : Prop where
  feld : Feld f E
  maj : ∀ X : Stelle21, X.card = 9 → X ∉ E → Mehr f X a
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c

theorem Rahmen.drei (r : Rahmen f E a b c) (q : X.card = 2) :
    f X = some a ∨ f X = some b ∨ f X = some c := by
  obtain ⟨t,s⟩ := r.feld.klein X (by intro e;rw [e,card_empty] at q;omega) q.le
  have := r.ab
  have := r.ac
  have := r.bc
  rw [s]
  simp only [Option.some.injEq]
  omega

theorem Rahmen.deckung (r : Rahmen f E a b c) (X : Stelle21) :
    Nat.choose X.card 2 ≤ anz f X a + anz f X b + anz f X c := by
  rw [← card_powersetCard]
  unfold anz
  refine le_trans (card_le_card fun Q hQ => ?_)
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  simp only [mem_union,mem_filter,hQ,true_and]
  exact or_assoc.mpr (r.drei (mem_powersetCard.mp hQ).2)

theorem Rahmen.frei (r : Rahmen f E a b c) (x : X.card = 9) (w : X ∉ E) (g : 6 ≤ anz f X b) :
    ¬ GesperrtAlle f c X :=
  nicht_drei r.feld r.ab r.ac r.bc x w
    (Feld.sperrt (by omega) ((by decide : 6 ≤ 19).trans (r.maj X x w).1))
    (Feld.sperrt (by omega) g)

theorem Rahmen.klein9 (r : Rahmen f E a b c) (x : X.card = 9) (w : X ∉ E) (g : 6 ≤ anz f X b) :
    anz f X c ≤ 5 := by
  by_contra! h
  exact r.frei x w g (Feld.sperrt (by omega) h)

theorem Rahmen.klein8 (r : Rahmen f E a b c) (x : X.card ≤ 8) (g : 6 ≤ anz f X b) :
    anz f X c ≤ 5 := by
  obtain ⟨Y,s,y,w⟩ := erweitere r.feld x
  exact (anz_mono s _).trans (r.klein9 y w (g.trans (anz_mono s _)))

theorem Rahmen.klein7 (r : Rahmen f E a b c) (x : X.card = 7) (g : 6 ≤ anz f X b) :
    anz f X c ≤ 4 := by
  obtain ⟨Y,y,w,s,z⟩ := r.feld.zusatz x c
  have := r.klein9 y w (g.trans (anz_mono s _))
  omega

theorem Rahmen.gross7 (r : Rahmen f E a b c) (x : X.card = 7) : anz f X b ≤ 11 := by
  obtain ⟨Y,y,w,_,z⟩ := r.feld.zusatz x b
  have := (r.maj Y y w).2 b r.ab.symm
  omega

theorem Rahmen.sechs (r : Rahmen f E a b c) (x : X.card = 6) (p : 6 ≤ anz f X a)
    (q : 6 ≤ anz f X b) : f X = some c := by
  obtain ⟨i,u,v,w⟩ := r.feld.sechs X x a b r.ab
    (Feld.sperrt (by omega) p) (Feld.sperrt (by omega) q)
  have := r.ab
  have := r.ac
  have := r.bc
  rwa [show c = i by omega]

theorem sperrt_familie {G : Finset Stelle21} (gc : G.card = 6)
    (u : ∀ Q ∈ G, Q ⊆ X ∧ Q.card = 6 ∧ f Q = some c) (x : 7 ≤ X.card) :
    GesperrtAlle f c X := by
  refine ⟨G,gc,?_,?_⟩
  · intro Y m
    obtain ⟨t,s,w⟩ := u Y m
    exact ⟨w,fun h => by rw [h,card_empty] at s;omega,
      Finset.ssubset_iff_subset_ne.mpr ⟨t,fun h => by rw [h] at s;omega⟩⟩
  intro Y m Z n ne yz
  exact ne (eq_of_subset_of_card_le yz (by rw [(u _ m).2.1,(u _ n).2.1]))
