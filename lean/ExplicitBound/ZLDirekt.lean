/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLSperren
import ExplicitBound.ZLDirektTest
import ExplicitBound.ZLAbdeckung

open Finset
namespace ZL.Acht
variable {d k B : ℕ} {c : Finset (Fin d) → Fin k} {L P : Finset (Fin k)}
  {g U : G} {w v : ℕ} {m : X → ℕ}

def Stark (g : G) : Prop :=
  ∀ (m : X → ℕ) (u v : ℕ), (∀ x, m x ≤ 1) → Pflicht g m →
    Grenze m 3 u → Grenze m 4 v → 25 ≤ u+v

theorem direktStark (h : direkt g U) : Stark g := by
  intro m u v _ pf wu wv
  have y6 (y) (hy : y ∈ U) : y.card = 6 := (h.2 y hy).1
  have vier : gut 4 U := by
    constructor
    · intro y hy
      have := card_sdiff_add_card_inter y rand
      have := card_le_card (inter_subset_right (s₁ := y) (s₂ := rand))
      have : rand.card = 2 := by decide
      have := y6 _ hy
      omega
    · intro y hy z hz yz
      exact eq_of_subset_of_card_le yz ((y6 _ hz).le.trans (y6 _ hy).ge)
  have drei : gut 3 U := ⟨fun y hy => (by decide : 3 ≤ 4).trans (vier.1 y hy),vier.2⟩
  have low : 13 ≤ anzahl m U := by
    apply h.1.trans
    have le (y) (hy : y ∈ U) : 1 ≤ m y := by
      simpa [anzahl] using pf y ∅ 1 (Or.inl (h.2 _ hy))
    simpa [anzahl] using sum_le_sum le
  have := wu.2 U drei
  have := wv.2 U vier
  omega

theorem rest (g : G) (hg : g ∈ rep6) : g ∈ klein ∨ Stark g := by
  obtain ⟨A,h⟩ := partner direktTestOk hg
  unfold direktTest at h
  split at h
  · exact Or.inl (of_decide_eq_true h)
  · exact Or.inr (direktStark (of_decide_eq_true h))

theorem lokal (m : Minimal B c P L) (kleine : ∀ g ∈ klein, Stark g) : Lokal c L := by
  intro K u T s k2 t col
  obtain ⟨f,a,b,g,h,hg,sub,farbe⟩ := formen (u := u) k2 t col
  have st : Stark g := (rest g hg).elim (kleine g) id
  let z := marke c L K f
  obtain ⟨A,aa,wa⟩ := groesste z 3
  obtain ⟨Q,qq,wq⟩ := groesste z 4
  have low := st z _ _ (by intro x; unfold z marke; split <;> decide)
    (pflicht m h s t sub farbe) wa wq
  obtain ⟨A',a1,a2,a3⟩ := h.zeuge s t aa L
  obtain ⟨Q',q1,q2,q3⟩ := h.zeuge s t qq L
  refine ⟨A',Q',a1,q1,a2,q2,?_⟩
  rw [a3,q3]
  unfold z at low
  omega

end ZL.Acht
