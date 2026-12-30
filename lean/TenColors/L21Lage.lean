/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.L21Zuwachs

open Finset
namespace Kern.ZN.L21
noncomputable section
open scoped Classical
variable {f : Bild21} {B : Finset Stelle21} {a b c : Fin 3} {X Y S T : Stelle21} {x : Punkt}

theorem zwei_farben (a : Fin 3) : ∃ b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  revert a
  decide

theorem paar (h : Feld f B) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (r : Rein f a Y) (y : Y.card = 5) (d : Disjoint Y S) (s : S.card = 2) :
    GesperrtAlle f b (Y ∪ S) ∨ GesperrtAlle f c (Y ∪ S) := by
  have g := grund h ab ac bc r y
  have t := addier (f := f) (a := a) (b := b) (c := c) d (Subset.refl _) 3
    (fun i m => zuwachs h ab ac bc r y (disjoint_right.mp d m))
  rw [s] at t
  have w : 5 ≤ (Y ∪ S).card := y.ge.trans (card_le_card subset_union_left)
  by_cases u : 6 ≤ (treffer f a b (Y ∪ S)).card
  · exact Or.inl (sperre_t w u)
  exact Or.inr (sperre_t (a := a) w (by omega))

theorem nicht_drei (h : Feld f B) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (x : X.card = 9) (w : X ∉ B) (p : GesperrtAlle f a X) (q : GesperrtAlle f b X) :
    ¬ GesperrtAlle f c X := by
  intro t
  obtain ⟨i,u⟩ := h.neun _ x w
  rcases (by omega : i = a ∨ i = b ∨ i = c) with rfl|rfl|rfl
  · exact u p
  · exact u q
  exact u t

theorem schiebe (h : Feld f B) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (r : Rein f a Y) (y : Y.card = 5) (s : S.card = 2)
    (e : Disjoint Y T) (t : T.card = 2) (m : x ∈ S) (n : x ∈ T)
    (g : GesperrtAlle f b (Y ∪ S)) : GesperrtAlle f b (Y ∪ T) := by
  apply (paar h ab ac bc r y e t).resolve_right
  intro z
  have k := card_union_add_card_inter S T
  have l := card_pos.mpr (show (S ∩ T).Nonempty from ⟨x,mem_inter.mpr ⟨m,n⟩⟩)
  have n8 : (Y ∪ (S ∪ T)).card ≤ 8 := (card_union_le _ _).trans (by omega)
  obtain ⟨D,u,v,p⟩ := erweitere h n8
  exact nicht_drei h ab ac bc v p
    (mono (subset_union_left.trans u) (rein_sperrt r (by omega)))
    (mono ((union_subset_union_right (subset_union_left : S ⊆ S ∪ T)).trans u) g)
    (mono ((union_subset_union_right (subset_union_right : T ⊆ S ∪ T)).trans u) z)

structure Lage (f : Bild21) (B : Finset Stelle21) (Y : Stelle21) (a b c : Fin 3) : Prop where
  feld : Feld f B
  rein : Rein f a Y
  fuenf : Y.card = 5
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  frei : ∀ X : Stelle21, Y ⊆ X → X.card = 9 → X ∉ B → ¬ GesperrtAlle f c X

theorem orientiere (h : Feld f B) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (r : Rein f a Y) (y : Y.card = 5) (d : Disjoint Y S) (s : S.card = 2)
    (g : GesperrtAlle f b (Y ∪ S)) : Lage f B Y a b c := by
  refine ⟨h,r,y,ab,ac,bc,fun X u v w => ?_⟩
  apply nicht_drei h ab ac bc v w (mono u (rein_sperrt r (by omega)))
  obtain ⟨i,m⟩ := card_pos.mp (by omega : 0 < S.card)
  obtain ⟨T,ts,t⟩ := exists_subset_card_eq
    (show 2 ≤ (X \ Y).card by rw [card_sdiff_of_subset u,v,y];decide)
  have e : Disjoint Y T := disjoint_left.mpr fun j p q => (mem_sdiff.mp (ts q)).2 p
  apply mono (union_subset u (ts.trans sdiff_subset))
  by_cases it : i ∈ T
  · exact schiebe h ab ac bc r y s e t m it g
  obtain ⟨j,n⟩ := card_pos.mp (by omega : 0 < T.card)
  have ij : i ≠ j := fun z => it (z ▸ n)
  have p : Disjoint Y {i,j} := disjoint_insert_right.mpr ⟨disjoint_right.mp d m,
    disjoint_singleton_right.mpr (disjoint_right.mp e n)⟩
  have q : ({i,j} : Stelle21).card = 2 := card_pair_eq_two_iff.mpr ij
  have step := schiebe h ab ac bc r y s p q m (mem_insert_self _ _) g
  exact schiebe h ab ac bc r y q e t (mem_insert_of_mem (mem_singleton_self j)) n step

theorem lage (h : Feld f B) (r : Rein f a Y) (y : Y.card = 5) : ∃ b c, Lage f B Y a b c := by
  obtain ⟨b,c,ab,ac,bc⟩ := zwei_farben a
  obtain ⟨S,ss,s⟩ := exists_subset_card_eq (show 2 ≤ Yᶜ.card by rw [card_compl,y];decide)
  have d : Disjoint Y S := disjoint_right.mpr fun _ m => mem_compl.mp (ss m)
  rcases paar h ab ac bc r y d s with g|g
  · exact ⟨b,c,orientiere h ab ac bc r y d s g⟩
  exact ⟨c,b,orientiere h ac ab bc.symm r y d s g⟩

theorem Lage.klein (l : Lage f B Y a b c) (u : Y ⊆ X) (x : X.card ≤ 8) :
    ¬ GesperrtAlle f c X := by
  obtain ⟨Z,s,z,n⟩ := erweitere l.feld x
  exact fun g => l.frei _ (u.trans s) z n (mono s g)

end
end Kern.ZN.L21
