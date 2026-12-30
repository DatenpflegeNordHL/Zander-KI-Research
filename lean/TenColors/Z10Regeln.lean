/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.Z10Intervalle

open Finset
namespace Kern.ZN.Z10
variable {k : ℕ} {c : Finset (Fin 32) → Fin k} {P L H D : Finset (Fin k)}
    {X Y R : Finset (Fin 32)} {a b : Fin k}

structure Start (c : Finset (Fin 32) → Fin k) (P L H : Finset (Fin k)) : Prop where
  st : System c P L H
  cp : P.card = 10
  cl : L.card = 3
  ch : H.card = 4

theorem Start.ein (h : Start c P L H) (x : Fin 32) : c {x} ∈ L :=
  alle_einer h.st h.cp h.cl h.ch _ (card_singleton _)

theorem Start.vier (h : Start c P L H) (v : X.card = 4) (m : a ∈ L) (sp : Sperre c X a) :
    c X ∈ L ∧ c X ≠ a := by
  apply Z10.vier h.st _ (by decide) v m sp
  rw [h.cp,h.cl,h.ch]
  exact ⟨fun _ => (p93 _).dual,fun _ => (p93 _).dual⟩

theorem Start.sechs (h : Start c P L H) (v : X.card = 6) (m : a ∈ L) (l : b ∈ L)
    (ne : a ≠ b) (sp : Sperre c X a) (sq : Sperre c X b) :
    c X ∈ L ∧ c X ≠ a ∧ c X ≠ b := by
  apply Z10.sechs h.st _ (by decide) v m l ne sp sq
  rw [h.cp,h.cl,h.ch]
  exact ⟨fun _ => (p82 _).dual,fun _ => (p82 _).dual⟩

theorem Start.neun (h : Start c P L H) (v : X.card = 9) :
    ∃ t ∈ L, ¬ Weg c H X t :=
  weg_rest (n := 23) h.st (by omega) (by omega) h.st.teilL
    (by rw [h.cp,h.cl,h.ch];exact anker74voll)

structure Paar (c : Finset (Fin 32) → Fin k) (P L H : Finset (Fin k))
    (R : Finset (Fin 32)) (a : Fin k) (q : ℕ) : Prop extends Start c P L H where
  r : R.card = q
  kl : 1 ≤ q ∧ q ≤ 3
  neu : c R ∉ L
  ma : a ∈ L

namespace Paar
variable {q : ℕ} (h : Paar c P L H R a q)
include h
theorem off : Offen R := offen_iff.mpr (by rw [h.r];have := h.kl;omega)

theorem vier_farben : (insert (c R) L).card = 4 := by
  rw [card_insert_of_notMem h.neu,h.cl]

theorem rest (s : R ⊆ X) (v : X.card ≤ 13) :
    ∃ t ∈ insert (c R) L, ¬ Weg c H X t := by
  have := card_le_card s
  rw [h.r] at this
  have := h.kl
  exact weg_rest (n := 19) h.st (by omega) (by omega)
    (insert_subset (h.st.farben R h.off) h.st.teilL)
    (by rw [h.cp,h.ch,h.vier_farben];exact anker64)

theorem folge (s : R ⊆ X) (sub : D ⊆ insert (c R) L) (weg : ∀ t ∈ D, Weg c H X t)
    (v : (X.card = 6 ∧ D.card = 1) ∨ (X.card = 8 ∧ D.card = 2) ∨
      (X.card = 10 ∧ D.card = 3)) : c X ∈ insert (c R) L := by
  apply weg_stufe (n := 32-X.card) h.st (offen_iff.mpr (by omega)) (by omega) _ sub weg
  · rw [h.cp,h.ch,h.vier_farben]
    rcases v with ⟨u,t⟩|⟨u,t⟩|⟨u,t⟩ <;> rw [u,t]
    · exact p94
    · exact fun j => (p83 j).dual
    · exact fun j => (p72 j).dual
  intro t m
  exact (mem_insert.mp m).elim (fun e => .inr ⟨R,h.off,e.symm,s⟩) Or.inl

theorem sechs (s : R ⊆ X) (v : X.card = 6) (x : Weg c H X a) :
    c X ∈ (insert (c R) L).erase a := by
  have o : Offen X := offen_iff.mpr (by omega)
  exact mem_erase.mpr ⟨x.2 X o Subset.rfl,h.folge s
    (singleton_subset_iff.mpr (mem_insert_of_mem h.ma))
    (fun t m => by rw [mem_singleton.mp m];exact x) (.inl ⟨v,card_singleton _⟩)⟩

theorem acht (s : R ⊆ X) (v : X.card = 8) (x : Weg c H X a)
    (m : b ∈ (insert (c R) L).erase a) (z : Weg c H X b) :
    c X ∈ (insert (c R) L).erase a ∧ c X ≠ b := by
  have o : Offen X := offen_iff.mpr (by omega)
  obtain ⟨ne,l⟩ := mem_erase.mp m
  refine ⟨mem_erase.mpr ⟨x.2 X o Subset.rfl,h.folge s
    (insert_subset l (singleton_subset_iff.mpr (mem_insert_of_mem h.ma))) ?_
    (.inr (.inl ⟨v,card_pair ne⟩))⟩,z.2 X o Subset.rfl⟩
  intro t m
  rcases mem_insert.mp m with rfl|e
  · exact z
  rw [mem_singleton.mp e]
  exact x

theorem zehn (s : R ⊆ X) (v : X.card = 10) (m : b ∈ insert (c R) L) (ne : c X ≠ b) :
    ∃ t ∈ (insert (c R) L).erase b, ¬ Weg c H X t := by
  by_contra! all
  have u := h.folge s (erase_subset _ _) all
    (.inr (.inr ⟨v,by rw [card_erase_of_mem m,h.vier_farben]⟩))
  exact (all _ (mem_erase.mpr ⟨ne,u⟩)).2 X (offen_iff.mpr (by omega)) Subset.rfl rfl
end Paar
end Kern.ZN.Z10
