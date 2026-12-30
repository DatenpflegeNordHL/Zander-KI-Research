/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.L21Zustand

open Finset
namespace Kern.ZN.L21.Test
open Neuner
open Zehner (mit bit mind mind_wahr pop pop_wahr mit_eq bit_eq wenn_eq)
noncomputable section
set_option maxHeartbeats 1600000

variable {g : Farbung} {k m n p a c : ℕ} {A B C : Fin 3}

theorem weniger_le (j : Hat g C c) {u : ℕ} {S : Finset ℕ}
    (d : ∀ i ∈ S, (c ^^^ (c &&& u)).testBit i = true) : S.card ≤ zahl g C (weniger u) := by
  refine le_zahl fun i t => ?_
  obtain ⟨ci,ui⟩ := xor_bit (d _ t)
  obtain ⟨lt,e⟩ := j _ ci
  exact ⟨lt,bit_xor (voll_bit _ lt) ui,e⟩

theorem zw (r : Regeln k g A B C) (h : Hat g B m) (v : Alle g B m) (i : Hat g A a) (j : Hat g C c)
    {t : ℕ} (st : t < 84) (ok : belegt m a c t = true) : g (menge t) = some C := by
  simp only [belegt,mit_eq,wenn_eq,Nat.land_eq,Nat.and_comm (sechs t) m,
    Bool.cond_false_right,Bool.and_eq_true] at ok
  obtain ⟨q,o⟩ := ok
  apply r.zwang _ st (h.mind q)
  cases v1 : mind 6 (a &&& sechs t) with
  | true => exact Or.inl (i.mind v1)
  | false =>
    rw [v1,Bool.cond_false] at o
    cases v2 : mind 7 (m &&& sechs t) with
    | true =>
      rw [v2,Bool.cond_true] at o
      have lim : pop 5 (c ^^^ (c &&& sechs t)) ≤ zahl g C (weniger (sechs t)) := by
        obtain ⟨S,eq,s⟩ := pop_wahr 5 (c ^^^ (c &&& sechs t))
        exact eq ▸ weniger_le j s
      cases v3 : mind (Nat.add 5 (pop 5 (Nat.xor c (c &&& sechs t)))) (m &&& sechs t) with
      | true => rw [v3] at o;contradiction
      | false =>
        have w := v.ober v3
        rw [Nat.add_eq,Nat.xor_eq] at w
        exact Or.inr (Or.inr (by omega))
    | false =>
      rw [v2,Bool.cond_false] at o
      have sm := v.ober v2
      cases v3 : mind 1 (c &&& kreuz t) with
      | true => exact Or.inr (Or.inl ⟨by omega,j.mind v3⟩)
      | false =>
        rw [v3,Bool.cond_false] at o
        obtain ⟨S,eq,s⟩ := mind_wahr o
        have := weniger_le j s
        exact Or.inr (Or.inr (by omega))

theorem reihe_wahr (r : Regeln k g A B C) (h : Hat g B m) (v : Alle g B m)
    (i : Hat g A a) (j : Hat g C c) {l : ℕ} :
    ∀ {y w}, reihe m a c l y w = true → ∃ Z : Finset ℕ, Z.card = l ∧
        ∀ t ∈ Z, w ≤ t ∧ t < 84 ∧ g (menge t) = some C := by
  induction l with
  | zero => intro y w _;exact ⟨∅,rfl,by simp⟩
  | succ l ih =>
    intro y w ok
    change mit (Nat.mod y 128) (fun t =>
      @Bool.rec (fun _ => Bool) false (@Bool.rec (fun _ => Bool) false
        (@Bool.rec (fun _ => Bool) false (mit (Nat.div y 128) fun z => reihe m a c l z (Nat.succ t))
        (belegt m a c t)) (Nat.blt t 84)) (Nat.ble w t)) = true at ok
    simp only [mit_eq,wenn_eq,Bool.cond_false_right,Bool.and_eq_true] at ok
    obtain ⟨p,q,z,o⟩ := ok
    obtain ⟨S,sc,u⟩ := ih o
    have low : w ≤ Nat.mod y 128 := Nat.le_of_ble_eq_true p
    have hi : Nat.mod y 128 < 84 := by simpa [Nat.blt_eq] using q
    refine ⟨insert (Nat.mod y 128) S,?_,?_⟩
    · rw [card_insert_of_notMem fun t => ?_,sc]
      have := (u _ t).1
      omega
    intro t ht
    rcases mem_insert.mp ht with rfl|s
    · exact ⟨low,hi,zw r h v i j hi z⟩
    obtain ⟨l1,l2,l3⟩ := u _ s
    exact ⟨by omega,l2,l3⟩

theorem sieben_aus (r : Regeln k g A B C) (h : Hat g B m) (j : Hat g C c) {t : ℕ}
    (ok : siebenC m c t = true) : False := by
  simp only [siebenC,mit_eq,wenn_eq,Bool.cond_false_right,Bool.and_eq_true] at ok
  obtain ⟨st,q,z⟩ := ok
  have t1 : t < 36 := by simpa [Nat.blt_eq] using st
  have := r.neben _ t1 (h.mind q)
  have := j.mind z
  omega
