/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.Z10Regeln

open Finset
namespace Kern.ZN.Z10
variable {k : ℕ} {c : Finset (Fin 32) → Fin k} {P L H D : Finset (Fin k)}
    {X Y R : Finset (Fin 32)} {a b : Fin k} {A : Finset (Finset (Fin 32))}

abbrev Namen (c : Finset (Fin 32) → Fin k) (R : Finset (Fin 32)) (L : Finset (Fin k))
    (a : Fin k) := (insert (c R) L).erase a

def Zwei (c : Finset (Fin 32) → Fin k) (H D : Finset (Fin k)) (X : Finset (Fin 32)) :=
  ∃ b ∈ D, ∃ t ∈ D, b ≠ t ∧ ¬ Weg c H X b ∧ ¬ Weg c H X t

namespace Paar
variable {q : ℕ} (h : Paar c P L H R a q)
include h
theorem drei : (Namen c R L a).card = 3 := by
  rw [Namen,card_erase_of_mem (mem_insert_of_mem h.ma),h.vier_farben]

theorem auswahl (s : R ⊆ X) (v : X.card ≤ 13) (F : A ⊆ fach R X 10)
    (many : 6 ≤ A.card) (x : ∀ U ∈ A, Weg c H U a) :
    ∃ U ∈ A, Zwei c H (Namen c R L a) U := by
  obtain ⟨b,mb,nb⟩ := h.rest s v
  obtain ⟨U,u⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨_,us,uv⟩ := im.mp (F u)
  have ex : ∃ U ∈ A, c U ≠ b := by
    by_contra! all
    have e : farbe c A b = A := filter_true_of_mem (fun _ f => all _ f)
    have lt : 10 < X.card := by
      by_contra! le
      have z : A ⊆ {X} := fun V m => mem_singleton.mpr
        (eq_of_subset_of_card_le (im.mp (F m)).2.1 (by rw [(im.mp (F m)).2.2];exact le))
      have := card_le_card z
      rw [card_singleton] at this
      omega
    have l := fach_le h.st h.off mb nb (by rw [h.r];have := h.kl;omega) lt F
    rw [e] at l
    omega
  obtain ⟨Y,y,ne⟩ := ex
  obtain ⟨r,t,n⟩ := im.mp (F y)
  obtain ⟨j,mj,nj⟩ := h.zehn r n mb ne
  have nby : ¬ Weg c H Y b := fun w => nb (w.mono t)
  exact ⟨Y,y,b,mem_erase.mpr ⟨fun z => nby (z.symm ▸ x _ y),mb⟩,
    j,mem_erase.mpr ⟨fun z => nj (z.symm ▸ x _ y),(mem_erase.mp mj).2⟩,
    (mem_erase.mp mj).1.symm,nby,nj⟩

omit h in
theorem gute (h : Paar c P L H R a 2) (s : R ⊆ X) (v : X.card = 10) (two : Zwei c H (Namen c R L a) X)
    (x : ∀ U ∈ fach R X 8, Weg c H U a) :
    ∃ G ⊆ fach R X 8, 18 ≤ G.card ∧
      ∀ U ∈ G, ∀ t ∈ Namen c R L a, ¬ Weg c H U t := by
  obtain ⟨b,mb,j,mj,bj,nb,nj⟩ := two
  let F := fach R X 8
  let T := farbe c F b ∪ farbe c F j
  have f : F.card = 28 := by
    rw [show F = fach R X 8 by rfl,fach_zahl s (by rw [h.r];decide),h.r,v]
    decide
  have l : T.card ≤ 10 := (card_union_le _ _).trans (Nat.add_le_add
    (fach_le h.st h.off (mem_erase.mp mb).2 nb (by rw [h.r];decide : R.card < 8)
      (by omega) (Subset.refl _))
    (fach_le h.st h.off (mem_erase.mp mj).2 nj (by rw [h.r];decide : R.card < 8)
      (by omega) (Subset.refl _)))
  refine ⟨F \ T,sdiff_subset,by have := abzug F T;omega,?_⟩
  intro U m t mt z
  obtain ⟨u,n⟩ := mem_sdiff.mp m
  obtain ⟨r,q,y⟩ := im.mp u
  obtain ⟨cu,ne⟩ := h.acht r y (x _ u) mt z
  have bt : b ≠ t := fun e => nb ((e.symm ▸ z : Weg c H U b).mono q)
  have jt : j ≠ t := fun e => nj ((e.symm ▸ z : Weg c H U j).mono q)
  have eq : ({b,j,t} : Finset (Fin k)) = Namen c R L a :=
    eq_of_subset_of_card_le (insert_subset mb (insert_subset mj (singleton_subset_iff.mpr mt)))
      (by rw [h.drei,card_insert_of_notMem (by simp [bj,bt]),card_pair jt])
  change c U ∈ Namen c R L a at cu
  rw [← eq,mem_insert,mem_insert,mem_singleton] at cu
  exact n (mem_union.mpr ((cu.imp_right (fun k => k.resolve_right ne)).imp
    (fun z => mem_filter.mpr ⟨u,z⟩) (fun z => mem_filter.mpr ⟨u,z⟩)))
end Paar
end Kern.ZN.Z10
