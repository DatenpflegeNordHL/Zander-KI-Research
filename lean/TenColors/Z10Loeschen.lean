/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.Z10Tab

open Finset
namespace Kern.ZN.Z10
variable {α : Type} [DecidableEq α] {V : Finset α} {E : Finset (Finset α)}
    {m b : ℕ}

theorem mehr (g : Eins8Graph V E) (em : E.card ≤ m) (vm : m ≤ V.card.choose 2)
    (h : ∀ F, Eins8Graph V F → F.card = m → b ≤ (gut V F m).card) :
    b ≤ (gut V E m).card := by
  have sub : E ⊆ V.powersetCard 2 := fun e he =>
    mem_powersetCard.mpr ⟨(g e he).2,(g e he).1⟩
  obtain ⟨F,u,s,z⟩ := exists_subsuperset_card_eq sub em (by rwa [card_powersetCard])
  have gf : Eins8Graph V F := fun _ h => (mem_powersetCard.mp (s h)).symm
  apply (h F gf z).trans (card_le_card ?_)
  intro U hu
  obtain ⟨r,q⟩ := mem_filter.mp hu
  have sm : treffer E U ⊆ treffer F U := fun _ hx =>
    mem_filter.mpr ⟨u (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  exact mem_filter.mpr ⟨r,(Nat.add_le_add_right (card_le_card sm) 3).trans q⟩

theorem von_neun (g : Eins8Graph V E) (e : E.card ≤ 5) (v : V.card = 9) :
    6 ≤ (gut V E 5).card := by
  refine mehr g e (by rw [v];decide) ?_
  intro F gf f
  have i : (klasse V F 1).card ≤ V.card := card_filter_le _ _
  have j := klasse_le (V := V) (E := F) (show 1 ≤ 2 by decide)
  have t := klasse_le (V := V) (E := F) (show 2 ≤ 3 by decide)
  obtain ⟨a,b⟩ := grad_grenzen gf
  rw [f] at a
  rw [v,f] at b
  have s := partner_grenze gf f (by omega) (by omega)
  rw [v] at s
  rcases t9 ⟨(klasse V F 1).card,by omega⟩ ⟨(klasse V F 2).card,by omega⟩ ⟨(klasse V F 3).card,by omega⟩ t j a b with ok|⟨x,y,z⟩
  · have := ok.trans s
    omega
  · change (klasse V F 1).card = 9 at x
    change (klasse V F 2).card = 1 at y
    change (klasse V F 3).card = 0 at z
    obtain ⟨u,hu,nu⟩ := exists_mem_notMem_of_card_lt_card
      (show (klasse V F 3).card < (klasse V F 2).card by omega)
    obtain ⟨uv,du⟩ := mem_filter.mp hu
    have d : eins8Grad F u < 3 := Nat.lt_of_not_ge (fun h => nu (mem_filter.mpr ⟨uv,h⟩))
    have l := grad_zwei gf f uv (by omega)
    have q : partner V F 5 u ≤ (gut V F 5).card := card_filter_le _ _
    omega

theorem von_sieben (g : Eins8Graph V E) (e : E.card ≤ 7) (v : V.card = 7) :
    11 ≤ (gut V E 7).card := by
  refine mehr g e (by rw [v];decide) ?_
  intro F gf f
  have i : (klasse V F 1).card ≤ V.card := card_filter_le _ _
  have j := klasse_le (V := V) (E := F) (show 1 ≤ 2 by decide)
  have t := klasse_le (V := V) (E := F) (show 2 ≤ 3 by decide)
  obtain ⟨a,b⟩ := grad_grenzen gf
  rw [f] at a
  rw [v,f] at b
  have s := partner_grenze gf f (by omega) (by omega)
  rw [v] at s
  have := (t7 ⟨(klasse V F 1).card,by omega⟩ ⟨(klasse V F 2).card,by omega⟩ ⟨(klasse V F 3).card,by omega⟩ t j a b).trans s
  omega

end Kern.ZN.Z10
