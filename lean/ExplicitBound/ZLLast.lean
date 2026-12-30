/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLKontakt

open Finset
namespace ZL.Kuerz
variable {d k b I D H : ℕ} {X Y U : Finset (Fin d)} {c : Finset (Fin d) → Fin k}
  {a : Fin k} {x y : Fin d} {E : Finset (Finset (Fin d))} {z : Fin d × Fin k}

theorem kontakt (sub : E ⊆ U.powersetCard 2) (xu : X ⊆ U) (hz : z ∈ hoch c E X b)
    {A : Finset (Fin d)} (h : ∀ y ∈ A, z ∈ aktiv c E X b y) : Kontakt c U z.1 z.2 A := by
  apply (kontakt_blatt sub (xu (mem_hoch.mp hz).1) z.2 A).teil
  exact fun y hy => mem_blatt.mpr ⟨hy,(mem_aktiv.mp (h y hy)).2⟩

theorem anders_rot (sub : E ⊆ fremd c {a} U) (h : z ∈ aktiv c E X b y) : a ≠ z.2 := by
  obtain ⟨_,ee,eq⟩ := mem_aktiv.mp h
  exact fun e => (mem_filter.mp (sub ee)).2 (mem_singleton.mpr (eq.trans e.symm))

theorem last_zwei (dach : Dach 3 H c U) (red : Kontakt c U x a Y)
    (sub : E ⊆ fremd c {a} U) (xu : X ⊆ U) (h : Gegen X Y E)
    (aus : Deckel c E X D) (ein : ∀ y ∈ Y, Eingang Prod.snd (aktiv c E X b y) I)
    (schwelle : Y.card * H ≤ b^2) :
    (D+b) * last c E X b ≤ Y.card * I * D := by
  have uu : E ⊆ U.powersetCard 2 := sub.trans (filter_subset _ _)
  rw [last_eq h]
  apply zwei (V := hoch c E X b) (fun _ _ => filter_subset _ _) ein _ _ schwelle
  · intro s hs t ht ne
    let A := Y.filter fun y => s ∈ aktiv c E X b y ∧ t ∈ aktiv c E X b y
    by_cases q : A.Nonempty
    · obtain ⟨y,hy⟩ := q
      have hh := (mem_filter.mp hy).2
      exact dach.tripel
        (kontakt (A := A) uu xu hs fun _ p => (mem_filter.mp p).2.1)
        (kontakt uu xu ht fun _ p => (mem_filter.mp p).2.2)
        (red.teil (filter_subset _ _)) ne (anders_rot sub hh.1) (anders_rot sub hh.2)
    · change A.card ≤ H
      simp [not_nonempty_iff_eq_empty.mp q]
  · intro z hz
    change (Y.filter fun y => z ∈ aktiv c E X b y).card ≤ D
    rw [durch h hz]
    exact aus _ (mem_hoch.mp hz).1 _

theorem last_drei (dach : Dach 3 H c U)
    (sub : E ⊆ U.powersetCard 2) (xu : X ⊆ U) (h : Gegen X Y E)
    (ein : Deckel c E Y I) (schwelle : Y.card^2 * H ≤ b^3) :
    last c E X b ≤ 2 * Y.card * I := by
  rw [last_eq h]
  have eg (y) (hy : y ∈ Y) : Eingang Prod.snd (aktiv c E X b y) I :=
    fun a => (eingang _ _).trans (ein y hy a)
  apply drei (V := hoch c E X b) (fun _ _ => filter_subset _ _) eg _ schwelle
  intro s hs t ht u hu st us ut
  apply dach.tripel (x := s.1) (y := t.1) (z := u.1) _ _ _ st us ut
  · exact kontakt sub xu hs fun _ p => (mem_filter.mp p).2.1
  · exact kontakt sub xu ht fun _ p => (mem_filter.mp p).2.2.1
  · exact kontakt sub xu hu fun _ p => (mem_filter.mp p).2.2.2

theorem last_einfach (dach : Dach 3 H c U) (red : Kontakt c U x a Y)
    (sub : E ⊆ fremd c {a} U) (xu : X ⊆ U) (h : Gegen X Y E)
    (ein : Deckel c E Y I) (schwelle : Y.card * H ≤ b^2) :
    last c E X b ≤ Y.card * I := by
  have aus : Deckel c E X (Y.card+1) := by
    intro z hz s
    rw [h.grad_eq hz]
    exact (card_le_card blatt_sub).trans (Nat.le_succ _)
  have eg (y) (hy : y ∈ Y) : Eingang Prod.snd (aktiv c E X b y) I :=
    fun a => (eingang _ _).trans (ein y hy a)
  have le := last_zwei dach red sub xu h aus eg schwelle
  rw [mul_comm (Y.card+1+b)] at le
  apply le_of_mul_le_mul_right _ (Nat.succ_pos Y.card)
  exact (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans le

end ZL.Kuerz
