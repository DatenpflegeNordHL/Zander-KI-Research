/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLKantenGrad

open Finset
namespace ZL.Kuerz
variable {d k b I D H : ℕ} {X Y : Finset (Fin d)} {c : Finset (Fin d) → Fin k}
  {a : Fin k} {x y : Fin d} {E : Finset (Finset (Fin d))} {z : Fin d × Fin k}

def hoch (c : Finset (Fin d) → Fin k) (E : Finset (Finset (Fin d))) (X : Finset (Fin d)) (b : ℕ) :=
  (X ×ˢ (univ : Finset (Fin k))).filter fun z => b < grad c E z.1 z.2

def aktiv (c : Finset (Fin d) → Fin k) (E : Finset (Finset (Fin d))) (X : Finset (Fin d))
    (b : ℕ) (y : Fin d) :=
  (hoch c E X b).filter fun z => {z.1,y} ∈ fach c E z.2

def last (c : Finset (Fin d) → Fin k) (E : Finset (Finset (Fin d))) (X : Finset (Fin d))
    (b : ℕ) :=
  ∑ z ∈ X ×ˢ (univ : Finset (Fin k)), (grad c E z.1 z.2 - b)

theorem mem_hoch : z ∈ hoch c E X b ↔ z.1 ∈ X ∧ b < grad c E z.1 z.2 := by
  simp [hoch]

theorem mem_aktiv : z ∈ aktiv c E X b y ↔ z ∈ hoch c E X b ∧
    {z.1,y} ∈ E ∧ c {z.1,y} = z.2 := by
  simp [aktiv,fach]

theorem durch (h : Gegen X Y E) (hz : z ∈ hoch c E X b) :
    (Y.filter fun y => z ∈ aktiv c E X b y).card = grad c E z.1 z.2 := by
  rw [h.grad_eq (mem_hoch.mp hz).1]
  simp [aktiv,hz,blatt]

theorem last_eq (h : Gegen X Y E) (c : Finset (Fin d) → Fin k) (b : ℕ) :
    last c E X b = (∑ y ∈ Y, (aktiv c E X b y).card) - b*(hoch c E X b).card := by
  have eq := spalten Y (hoch c E X b) (aktiv c E X b) (fun _ _ => filter_subset _ _)
  rw [eq,sum_congr rfl (fun z hz => durch h hz)]
  have l : last c E X b = ∑ z ∈ hoch c E X b, (grad c E z.1 z.2 - b) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro z hz hn
    exact Nat.sub_eq_zero_of_le (not_lt.mp fun lt => hn (mem_filter.mpr ⟨hz,lt⟩))
  have p : last c E X b + b*(hoch c E X b).card =
      ∑ z ∈ hoch c E X b, grad c E z.1 z.2 := by
    rw [l, mul_comm, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    exact sum_congr rfl fun z hz => Nat.sub_add_cancel (mem_hoch.mp hz).2.le
  omega

theorem eingang (y : Fin d) (a : Fin k) :
    ((aktiv c E X b y).filter (fun z => z.2 = a)).card ≤ grad c E y a := by
  apply le_trans _ (blatt_le c E y a X)
  apply card_le_card_of_injOn Prod.fst
  · intro z hz
    obtain ⟨hi,ha⟩ := mem_filter.mp hz
    obtain ⟨hh,he,eq⟩ := mem_aktiv.mp hi
    apply mem_blatt.mpr
    rw [pair_comm]
    exact ⟨(mem_hoch.mp hh).1,he,eq.trans ha⟩
  · exact fun _ h _ g e => Prod.ext e ((mem_filter.mp h).2.trans (mem_filter.mp g).2.symm)

def KeinDoppel (c : Finset (Fin d) → Fin k) (E : Finset (Finset (Fin d))) (b : ℕ) : Prop :=
  ∀ x y, {x,y} ∈ E → ∀ a, c {x,y} = a → b < grad c E x a → grad c E y a ≤ b

theorem einfach (h : KeinDoppel c E b) (y : Fin d) : Eingang Prod.snd (aktiv c E X b y) b := by
  intro a
  by_cases ne : ((aktiv c E X b y).filter fun z => z.2 = a).Nonempty
  · obtain ⟨z,hz⟩ := ne
    obtain ⟨hi,ha⟩ := mem_filter.mp hz
    obtain ⟨hh,he,eq⟩ := mem_aktiv.mp hi
    subst a
    exact (eingang _ _).trans (h z.1 y he _ eq (mem_hoch.mp hh).2)
  · rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
    exact Nat.zero_le _

end ZL.Kuerz
