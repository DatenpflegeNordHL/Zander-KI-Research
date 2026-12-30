/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLHoch
import ExplicitBound.ZLClique

open Finset
namespace ZL
variable {d k B D H : ℕ} {X Y U V W : Finset (Fin d)} {c : Finset (Fin d) → Fin k}
  {a b r : Fin k} {x y z : Fin d} {E : Finset (Finset (Fin d))} {K : Finset (Fin k)}

structure Kontakt (c : Finset (Fin d) → Fin k) (U : Finset (Fin d)) (x : Fin d)
    (a : Fin k) (W : Finset (Fin d)) : Prop where
  mitte : x ∈ U
  aussen : x ∉ W
  sub : W ⊆ U
  farbe : ∀ y ∈ W, c {x,y} = a

theorem Kontakt.teil (h : Kontakt c U x a W) (vw : V ⊆ W) : Kontakt c U x a V :=
  ⟨h.mitte,fun e => h.aussen (vw e),vw.trans h.sub, fun y hy => h.farbe y (vw hy)⟩

theorem Kontakt.stern (h : Kontakt c U x a W) : Sterne c {a} (fun _ => x) W := by
  refine ⟨?_,fun _ _ => h.aussen,?_⟩
  · intro y hy z hz _
    exact (mem_singleton.mp hy).trans (mem_singleton.mp hz).symm
  · intro b hb
    rw [mem_singleton.mp hb]
    exact h.farbe

theorem Kontakt.gebiet (h : Kontakt c U x a W) : ({a} : Finset (Fin k)).image (fun _ => x) ∪ W ⊆ U := by
  rw [image_singleton]
  exact union_subset (singleton_subset_iff.mpr h.mitte) h.sub

theorem aussen_paar (sub : E ⊆ U.powersetCard 2) (e : ({x,y} : Finset (Fin d)) ∈ E) :
    x ≠ y ∧ x ∈ U ∧ y ∈ U := by
  obtain ⟨xy,sz⟩ := mem_powersetCard.mp (sub e)
  exact ⟨fun h => by simp [h] at sz,xy (mem_insert_self _ _),xy (mem_insert_of_mem (mem_singleton_self _))⟩

theorem kontakt_blatt (sub : E ⊆ U.powersetCard 2) (hx : x ∈ U) (a : Fin k) (W : Finset (Fin d)) :
    Kontakt c U x a (blatt c E x a W) :=
  ⟨hx,fun e => (aussen_paar sub (mem_blatt.mp e).2.1).1 rfl,
   fun _ h => (aussen_paar sub (mem_blatt.mp h).2.1).2.2,fun _ h => (mem_blatt.mp h).2.2⟩

theorem Dach.blaetter (h : Dach D H c U) (pos : 0 < D) (sz : K.card = D)
    (ex : ∀ a ∈ K, ∃ x, Kontakt c U x a W) : W.card ≤ H := by
  by_cases ne : W.Nonempty
  · obtain ⟨y,hy⟩ := ne
    let : Nonempty (Fin d) := ⟨y⟩
    choose! f hf using ex
    apply h K f W sz
    · refine ⟨?_,fun a ha => (hf a ha).aussen,fun a ha => (hf a ha).farbe⟩
      intro a ha b hb eq
      have u := (hf a ha).farbe _ hy
      rw [eq] at u
      exact u.symm.trans ((hf b hb).farbe _ hy)
    · apply union_subset
      · exact image_subset_iff.mpr fun a ha => (hf a ha).mitte
      · by_cases kh : K.Nonempty
        · obtain ⟨a,ha⟩ := kh
          exact (hf a ha).sub
        · rw [not_nonempty_iff_eq_empty.mp kh,card_empty] at sz
          exact False.elim (by omega)
  · simp [not_nonempty_iff_eq_empty.mp ne]

theorem Dach.paar (h : Dach 2 H c U) (a1 : Kontakt c U x a W) (a2 : Kontakt c U y b W)
    (ab : a ≠ b) : W.card ≤ H := by
  apply h.blaetter (K := {a,b}) (by decide) (by simp [ab])
  intro i hi
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl
  · exact ⟨x,a1⟩
  · exact ⟨y,a2⟩

theorem Dach.tripel (h : Dach 3 H c U) (a1 : Kontakt c U x a W) (a2 : Kontakt c U y b W)
    (a3 : Kontakt c U z r W) (ab : a ≠ b) (ra : r ≠ a) (rb : r ≠ b) : W.card ≤ H := by
  apply h.blaetter (K := {r,a,b}) (by decide) (by simp [ab,ra,rb])
  intro i hi
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl
  · exact ⟨z,a3⟩
  · exact ⟨x,a1⟩
  · exact ⟨y,a2⟩

end ZL
