/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.Z10Loeschen
import TenColors.Acht3

open Finset
namespace Kern.ZN.Z10
variable {k d : ℕ} {c : Finset (Fin d) → Fin k} {a b : Fin k} {X Y : Finset (Fin d)}
    {A : Finset (Finset (Fin d))} {r : ℕ}

abbrev Sperre (c : Finset (Fin d) → Fin k) (X : Finset (Fin d)) (a : Fin k) : Prop :=
  Sechs c a fun y => Offen y ∧ y ⊂ X

def farbe (c : Finset (Fin d) → Fin k) (A : Finset (Finset (Fin d))) (a : Fin k) :=
  A.filter fun U => c U = a

theorem sperre_mono (s : X ⊆ Y) (h : Sperre c X a) : Sperre c Y a :=
  h.mono (fun _ q => ⟨q.1,q.2.trans_subset s⟩)

theorem rang (s : A ⊆ X.powersetCard r) (pos : 0 < r) (lt : r < X.card)
    (many : 6 ≤ A.card) (all : ∀ U ∈ A, c U = a) : Sperre c X a := by
  refine sechs_ebene (r := r) many ?_ (fun _ u => (mem_powersetCard.mp (s u)).2)
  intro U u
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp (s u)
  have := X.card_le_univ
  rw [Fintype.card_fin] at this
  exact ⟨all U u,offen_iff.mpr (by omega),echt sub (by omega)⟩

theorem wenig (ns : ¬ Sperre c X a) (pos : 0 < r) (lt : r < X.card)
    (s : A ⊆ X.powersetCard r) : (farbe c A a).card ≤ 5 := by
  by_contra! h
  exact ns (rang ((filter_subset _ A).trans s) pos lt h (fun _ u => (mem_filter.mp u).2))

theorem auswahl (ns : ¬ Sperre c X a) (pos : 0 < r) (lt : r < X.card)
    (s : A ⊆ X.powersetCard r) (many : 6 ≤ A.card) : ∃ U ∈ A, c U ≠ a := by
  by_contra! h
  exact ns (rang s pos lt many h)

theorem nur_zwei (ns : ¬ Sperre c X a) (nt : ¬ Sperre c X b) (pos : 0 < r)
    (lt : r < X.card) (s : A ⊆ X.powersetCard r)
    (all : ∀ U ∈ A, c U = a ∨ c U = b) : A.card ≤ 10 := by
  have sub : A ⊆ farbe c A a ∪ farbe c A b := by
    intro U u
    exact mem_union.mpr ((all U u).imp
      (fun h => mem_filter.mpr ⟨u,h⟩) (fun h => mem_filter.mpr ⟨u,h⟩))
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (wenig ns pos lt s) (wenig nt pos lt s)))

theorem graph (s : A ⊆ X.powersetCard 2) : Eins8Graph X A :=
  fun _ m => (mem_powersetCard.mp (s m)).symm

theorem gut_rang {m : ℕ} {E : Finset (Finset (Fin d))} (n : X.card = r+2) :
    gut X E m ⊆ X.powersetCard r := by
  unfold gut
  rw [n,Nat.add_sub_cancel]
  exact filter_subset _ _

theorem bedingung {m : ℕ} {E : Finset (Finset (Fin d))} (u : Y ∈ gut X E m) :
    (treffer E Y).card + 3 ≤ m := (mem_filter.mp u).2

theorem sieben_fuenf {z : Fin k} (sz : Y.card = 7)
    (nB : ¬ Sperre c Y b) (nC : ¬ Sperre c Y z)
    (pair : ∀ U ⊆ Y, U.card = 2 → c U = a ∨ c U = b ∨ c U = z)
    (few : (farbe c (Y.powersetCard 2) z).card ≤ 2)
    (five : ∀ U ⊆ Y, U.card = 5 → Sperre c U a → c U = b ∨ c U = z) : False := by
  let E := (Y.powersetCard 2).filter fun U => c U ≠ a
  have e : E.card ≤ 7 := by
    have sub : E ⊆ farbe c (Y.powersetCard 2) b ∪ farbe c (Y.powersetCard 2) z := by
      intro U u
      obtain ⟨r,h⟩ := mem_filter.mp u
      obtain ⟨s,v⟩ := mem_powersetCard.mp r
      exact mem_union.mpr (((pair U s v).resolve_left h).imp
        (fun l => mem_filter.mpr ⟨r,l⟩) (fun l => mem_filter.mpr ⟨r,l⟩))
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add
      (wenig nB (by decide : 0 < 2) (by omega) (Subset.refl _)) few))
  have g : Eins8Graph Y E := graph (filter_subset _ _)
  have lower := von_sieben g e sz
  suffices (gut Y E 7).card ≤ 10 by omega
  apply nur_zwei nB nC (by decide : 0 < 5) (by omega) (gut_rang sz)
  intro U u
  obtain ⟨s,v⟩ := mem_powersetCard.mp (gut_rang (r := 5) sz u)
  apply five U s v
  let F := (U.powersetCard 2) \ treffer E U
  have q : 6 ≤ F.card := by
    have bnd := bedingung u
    have h := card_sdiff_add_card_inter (U.powersetCard 2) (treffer E U)
    have h' := card_le_card (show U.powersetCard 2 ∩ treffer E U ⊆ treffer E U from inter_subset_right)
    rw [card_powersetCard,v,show Nat.choose 5 2 = 10 by decide] at h
    unfold F
    omega
  refine rang sdiff_subset (by decide : 0 < 2) (by omega) q ?_
  intro W w
  obtain ⟨t,r⟩ := mem_powersetCard.mp (mem_sdiff.mp w).1
  by_contra ne
  exact (mem_sdiff.mp w).2 (mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨t.trans s,r⟩,ne⟩,t⟩)
end Kern.ZN.Z10
