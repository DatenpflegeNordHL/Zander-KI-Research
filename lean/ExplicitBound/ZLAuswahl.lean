/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import FixedGap.Replace

open Finset Reduction Stack Abstand
namespace ZL

def stichprobe (H : ℕ) := 5040 * 48 * 7 * H + 6
def teiler (H : ℕ) := 16 * H * 2 ^ stichprobe H
def dimension (M : ℕ) := 2 * stichprobe (2 ^ M) + M +
  20 * M * (teiler (2 ^ M) + 1) ^ 2 ^ M + 1

def Selten (H J B : ℕ) : Prop :=
  ∀ r, B ≤ r → ∀ k (c : Cube r → Fin k),
    Sparsam c → ∀ E : Cube r, 2 ≤ E.card → E.card ≤ 7 →
      4 * H * (univ.filter fun σ => ¬ Gut c J (bild σ E)).card ≤ r.factorial

theorem schlecht (H : ℕ) (hH : 0 < H) : Selten H (teiler H) (2 * stichprobe H) := by
  unfold Selten teiler stichprobe
  set t := 5040 * 48 * 7 * H + 6 with ht
  intro r hr k c sp E h2 h7
  have g := binomGross hH h2 h7
  rw [← ht] at g
  have m := schlechtRoh c sp (J := 16 * H * 2 ^ t) h2 (by omega) hr (by omega) rfl
  set C := t.choose E.card
  have C2 : C ≤ 2 ^ t := Nat.choose_le_two_pow _ _
  set b := (univ.filter fun σ => ¬ Gut c (16 * H * 2 ^ t) (bild σ E)).card
  set R := r.factorial
  set Z := 2 ^ t
  have C0 : 0 < C := lt_of_lt_of_le (by positivity) g
  have Z0 : 0 < Z := by positivity
  refine Nat.le_of_mul_le_mul_left (c := 4 * Z * C) ?_ (by positivity)
  calc 4 * Z * C * (4 * H * b) = 16 * H * Z * (b * C) := by ring
    _ ≤ 16 * H * Z * (6 * t * R) + C * (C * (2 * R)) := m
    _ = 2 * (48 * H * t) * (Z * R) + 2 * C * (C * R) := by ring
    _ ≤ 2 * C * (Z * R) + 2 * C * (Z * R) := by gcongr
    _ = 4 * Z * C * R := by ring

theorem auswahlVon (M : ℕ) (hM : 0 < M) (J B : ℕ) (hB : Selten (2 ^ M) J B) :
    ∀ r, B + M + 20 * M * (J + 1) ^ 2 ^ M + 1 ≤ r →
      ∀ k (c : Cube r → Fin k), Sparsam c → Auswahl c M := by
  classical
  set V := (J + 1) ^ 2 ^ M with hV
  intro r hr k c sp
  have r0 : 0 < r := by omega
  have hB := hB r (by omega) k c sp
  let a : Fin M ↪ Fin r := Fin.castLEEmb (by omega)
  have ex (x : Cube r) : ∃ y, Gut c J x → y ∈ x ∧ r ≤ J * ersatzZahl c (x.erase y) (c x) := by
    by_cases h : Gut c J x
    · obtain ⟨p, h⟩ := h
      exact ⟨p, fun _ => h⟩
    · exact ⟨⟨0, r0⟩, fun g => (h g).elim⟩
  choose wahl hw using ex
  let I := univ.filter fun E : Cube M => 2 ≤ E.card ∧ E.card ≤ 7
  have cS : (univ : Finset (Equiv.Perm (Fin r))).card = r.factorial := by
    simp [Fintype.card_perm]
  obtain ⟨σ, _, h1, h2⟩ := Envelope.sample (univ : Finset (Equiv.Perm (Fin r))) I univ
    (fun E => univ.filter fun σ => ¬ Gut c J (bild σ (E.map a)))
    (fun p => univ.filter fun σ => Knapp c J wahl (σ ∘ a) p)
    (by rw [cS]; positivity)
    (by
      rw [cS]
      refine Nat.le_of_mul_le_mul_left (c := 2 ^ M) ?_ (by positivity)
      calc _ = ∑ E ∈ I, 4 * 2 ^ M *
              (univ.filter fun σ => ¬ Gut c J (bild σ (E.map a))).card := by
            rw [← mul_sum]; ring
        _ ≤ I.card * r.factorial := by
            rw [← smul_eq_mul]
            refine sum_le_card_nsmul _ _ _ fun E hE => ?_
            have := (mem_filter.mp hE).2
            exact hB _ (by simpa using this.1) (by simpa using this.2)
        _ ≤ 2 ^ M * r.factorial :=
            Nat.mul_le_mul_right _ ((card_le_univ _).trans (by simp)))
    (by
      rw [cS]
      refine Nat.le_of_mul_le_mul_left (c := r - M) ?_ (by omega)
      calc _ = 4 * ∑ p : Fin M, (r - M) *
              (univ.filter fun σ : Equiv.Perm (Fin r) => Knapp c J wahl (σ ∘ a) p).card := by
            rw [← mul_sum]; ring
        _ ≤ 4 * (M * (r.factorial * (V * 5))) := by
            refine Nat.mul_le_mul_left _ ((sum_le_card_nsmul _ _ _ fun p _ =>
              knappSelten c J r0 wahl a p).trans (by simp [hV]))
        _ = 20 * M * V * r.factorial := by ring
        _ ≤ (r - M) * r.factorial := Nat.mul_le_mul_right _ (by omega))
  refine fertig hM c J wahl hw (a.trans σ.toEmbedding) (fun E e2 e7 => ?_) fun p h => ?_
  · by_contra g
    refine h1 E (mem_filter.mpr ⟨mem_univ _, e2, e7⟩) (mem_filter.mpr ⟨mem_univ _, ?_⟩)
    rwa [bild, map_map]
  · exact h2 p (mem_univ _) (mem_filter.mpr ⟨mem_univ _, h⟩)

theorem auswahl (M : ℕ) (hM : 0 < M) : ∀ r, dimension M ≤ r →
    ∀ k (c : Cube r → Fin k), Sparsam c → Auswahl c M :=
  auswahlVon M hM _ _ (schlecht (2 ^ M) (by positivity))

end ZL
