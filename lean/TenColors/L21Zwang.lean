/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.L21Karte

open Finset
namespace Kern.ZN.L21.Test
open Neuner
noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000
variable {f : Bild21} {E : Finset Stelle21} {a b c : Fin 3} {X Y S T : Stelle21}
  {e : Karte} {m t : ℕ}

theorem zahl6 (f : Bild21) (a : Fin 3) (e : Karte) (z : t < 84) :
    Neuner.zahl (ab f e) a (sechs t) = anz f ((menge t).map e) a :=
  auf_anz f a e (sechs_auf z)

theorem kreuz_le (r : Rahmen f E a b c) (e : Karte) (z : t < 84)
    (q : 6 ≤ Neuner.zahl (ab f e) b (sechs t))
    (p : 1 ≤ Neuner.zahl (ab f e) c (kreuz t)) :
    Neuner.zahl (ab f e) c (sechs t) ≤ 3 := by
  obtain ⟨i,u⟩ := card_pos.mp p
  obtain ⟨l,s,w⟩ := mem_filter.mp u
  have lt := mem_range.mp l
  obtain ⟨ne,d⟩ := kreuz_ok t z i lt s
  rw [zahl6 f _ _ z] at q ⊢
  let V := (menge t ∪ Neuner.paar i).map e
  have x : V.card = 7 := by unfold V;rw [card_map,d]
  have sub : (menge t).map e ⊆ V := map_subset_map.mpr subset_union_left
  have ps : (Neuner.paar i).map e ⊆ V := map_subset_map.mpr subset_union_right
  have z1 := r.klein7 x (q.trans (anz_mono sub _))
  have z2 := anz_strikt sub ps (fun h => ne (map_subset_map.mp h))
    (by rw [card_map,paar_card i lt]) (show f ((Neuner.paar i).map e) = some c from w)
  omega

theorem zwang_aus (r : Rahmen f E a b c) (e : Karte) (small : Neuner.zahl (ab f e) c voll ≤ 5)
    (z : t < 84) (q : 6 ≤ Neuner.zahl (ab f e) b (sechs t))
    (u : 6 ≤ Neuner.zahl (ab f e) a (sechs t) ∨ (Neuner.zahl (ab f e) b (sechs t) ≤ 6 ∧
        1 ≤ Neuner.zahl (ab f e) c (kreuz t)) ∨ Neuner.zahl (ab f e) b (sechs t) ≤
        4 + Neuner.zahl (ab f e) c (weniger (sechs t))) : ab f e (menge t) = some c := by
  have x : ((menge t).map e).card = 6 := by rw [card_map,menge_card _ z]
  have d := r.deckung ((menge t).map e)
  rw [x,show Nat.choose 6 2 = 15 from rfl,← zahl6 _ _ _ z,← zahl6 _ _ _ z,← zahl6 _ _ _ z] at d
  apply r.sechs x _ (by rwa [← zahl6 _ _ _ z])
  rw [← zahl6 _ _ _ z]
  rcases u with h|⟨h,p⟩|h
  · exact h
  · have := kreuz_le r e z q p
    omega
  have := innen_rest (ab f e) c (sechs t)
  omega

theorem ende_aus (r : Rahmen f E a b c) (e : Karte) (gut : univ.map e ∉ E)
    (gross : 6 ≤ anz f (univ.map e) b) (Z : Finset ℕ) (s : Z.card = 6)
    (u : ∀ t ∈ Z, t < 84 ∧ ab f e (menge t) = some c) : False := by
  have x : (univ.map e).card = 9 := by rw [card_map];simp
  apply r.frei x gut gross
  refine sperrt_familie (G := Z.image (fun i => (menge i).map e)) ?_ ?_ (by omega)
  · rw [card_image_of_injOn,s]
    intro i p j q eq
    exact menge_inj i (u i p).1 j (u j q).1 (map_injective e eq)
  · intro Q v
    obtain ⟨i,p,rfl⟩ := mem_image.mp v
    exact ⟨map_subset_map.mpr (subset_univ _),by rw [card_map,menge_card _ (u _ p).1],(u _ p).2⟩
