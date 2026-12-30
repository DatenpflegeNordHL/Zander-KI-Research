/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLStufeEins
import ExplicitBound.PreisSchraeg
import TenColors.Qfaelle

open Finset Kern
namespace ZL
open scoped Classical

variable {B d n k : ℕ} {c : Finset (Fin d) → Fin k} {P L : Finset (Fin k)}
  {S T : Finset (Fin d)} {t : Fin k}

def tot (c : Finset (Fin d) → Fin k) (L : Finset (Fin k)) (S : Finset (Fin d)) :=
  L \ ((univ.filter fun X => S ⊆ X).image c)

theorem mem_tot : t ∈ tot c L S ↔ t ∈ L ∧ ∀ X, S ⊆ X → c X ≠ t := by
  simp [tot]

theorem tot_mono (st : S ⊆ T) : tot c L S ⊆ tot c L T := by
  intro b hb
  obtain ⟨hl, nein⟩ := mem_tot.mp hb
  exact mem_tot.mpr ⟨hl, fun X h => nein X (st.trans h)⟩

structure Minimal (B : ℕ) (c : Finset (Fin d) → Fin k) (P L : Finset (Fin k)) : Prop where
  ganz : Geschlossen c P L ∅
  gross : 4 * P.card + B ≤ d + 2 * L.card
  klein : ∀ {n j : ℕ} {a : Finset (Fin n) → Fin j} {R A : Finset (Fin j)}, n < d →
    Geschlossen a R A ∅ → n + 2 * A.card < 4 * R.card + B

theorem ausMinimal (B : ℕ) (nein : ∀ {d k} {c : Finset (Fin d) → Fin k}
    {P L : Finset (Fin k)}, Minimal B c P L → False) :
    ∀ k, 1 ≤ k → Abstand.R 5 k ≤ Abstand.R 6 k ∧ Abstand.R 6 k ≤ 4 * k + B := by
  apply ausZwang
  intro k _ c
  by_contra frei
  let falsch (n : ℕ) := ∃ (j : ℕ) (a : Finset (Fin n) → Fin j) (R A : Finset (Fin j)),
    Geschlossen a R A ∅ ∧ 4 * R.card + B ≤ n + 2 * A.card
  have ex : ∃ n, falsch n := ⟨4*k+B, k, c, univ, ∅, Auf.wuerfel frei, by simp⟩
  obtain ⟨j, a, R, A, g, h⟩ := Nat.find_spec ex
  exact nein (c := a) (P := R) (L := A) ⟨g, h, fun lt st => lt_of_not_ge fun bad =>
    Nat.find_min ex lt ⟨_, _, _, _, st, bad⟩⟩

namespace Minimal
variable (m : Minimal B c P L)
include m

theorem bildverlust {e : Finset (Fin n) ↪o Finset (Fin d)} (lt : n < d)
    {G D : Finset (Fin k)} (fr : G ⊆ preisFrueh c L (e ∅)) (alt : D ⊆ L)
    (weg : ∀ X, c (e X) ∉ D) : n + 2 * (D.card + G.card) < d := by
  have sub : D ⊆ (L ∪ G) \ (∅ : Finset (Fin k)) := by
    rw [sdiff_empty]
    exact alt.trans subset_union_left
  obtain ⟨g, p, a⟩ := m.ganz.bildpreis (Subset.refl _) fr sub weg
  have klein := m.klein lt g
  have gross := m.gross
  omega

theorem verlust (ne : S.Nonempty) :
    2 * ((tot c L S).card + (preisFrueh c L S).card) < S.card := by
  have pos := card_pos.mpr ne
  have le : S.card ≤ d := by simpa using card_le_univ S
  obtain ⟨f, emb, oben⟩ := CutPrice.upperCopy S
  let e : Finset (Fin (d-S.card)) ↪o Finset (Fin d) :=
    { toFun := f
      inj' := fun {x y} h => Subset.antisymm ((emb x y).mp (Eq.subset h))
        ((emb y x).mp (Eq.subset h.symm))
      map_rel_iff' := emb _ _ }
  have fr : preisFrueh c L S ⊆ preisFrueh c L (e ∅) :=
    sdiff_subset_sdiff (image_mono _ (powerset_mono.mpr (oben ∅))) (Subset.refl _)
  have h := m.bildverlust (e := e) (D := tot c L S) (by omega) fr sdiff_subset
    (fun X hx => (mem_tot.mp hx).2 (e X) (oben X) rfl)
  omega

theorem gesaettigt (ne : S.Nonempty)
    (h : (tot c L S).card = (S.card - 1) / 2) : c S ∈ L := by
  by_contra nein
  have mem : c S ∈ preisFrueh c L S :=
    mem_sdiff.mpr ⟨mem_image_of_mem c (mem_powerset.mpr (Subset.refl _)), nein⟩
  have := card_pos.mpr (show (preisFrueh c L S).Nonempty from ⟨_, mem⟩)
  have := m.verlust ne
  omega

theorem paar (size : S.card = 2) : c S ∈ L := by
  have ne := card_pos.mp (by omega : 0 < S.card)
  have := m.verlust ne
  exact m.gesaettigt ne (by omega)

theorem breite (hl : t ∈ L) (lebt : t ∉ tot c L S)
    (F : Finset (Finset (Fin d))) (hf : ∀ X ∈ F, c X = t ∧ X ⊆ S)
    (anti : ∀ X ∈ F, ∀ Y ∈ F, X ⊆ Y → X = Y) : F.card ≤ 5 := by
  by_contra h
  obtain ⟨U, sub, card⟩ := exists_subset_card_eq (show 6 ≤ F.card by omega)
  apply lebt
  refine mem_tot.mpr ⟨hl, ?_⟩
  intro D sd eq
  apply m.ganz.unten D trivial (eq.symm ▸ hl)
  rw [eq]
  refine ⟨U, card, ?_, ?_⟩
  · intro X hx
    obtain ⟨Y, hy, ne⟩ := exists_mem_ne (s := U) (by omega) X
    exact ⟨(hf _ (sub hx)).1, trivial, (hf _ (sub hx)).2.trans sd,
      fun dx => ne (anti Y (sub hy) X (sub hx) ((hf _ (sub hy)).2.trans (sd.trans dx)))⟩
  · intro X hx Y hy ne xy
    exact ne (anti X (sub hx) Y (sub hy) xy)

theorem sperre (hl : t ∈ L) (F : Finset (Finset (Fin d))) (six : 6 ≤ F.card)
    (hf : ∀ X ∈ F, c X = t ∧ X ⊆ S)
    (anti : ∀ X ∈ F, ∀ Y ∈ F, X ⊆ Y → X = Y) : t ∈ tot c L S := by
  by_contra lebt
  exact (by omega : ¬ F.card ≤ 5) (m.breite hl lebt F hf anti)

end Minimal
end ZL
