/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.L21Tab
import TenColors.L21Kopf

open Finset
namespace Kern.ZN.L21.Test
open Neuner
open Zehner (mit bit mind mind_wahr mit_eq bit_eq wenn_eq)
noncomputable section
set_option maxHeartbeats 1600000

def Nein (g : Farbung) (B : Fin 3) (n : ℕ) : Prop :=
  ∀ e < 36, g (paar e) = some B → n.testBit e = false

def Alle (g : Farbung) (B : Fin 3) (m : ℕ) : Prop :=
  ∀ e < 36, g (paar e) = some B → m.testBit e = true

structure Regeln (k : ℕ) (g : Farbung) (A B C : Fin 3) : Prop where
  farben : ∀ e < 36, g (paar e) = some A ∨ g (paar e) = some B ∨ g (paar e) = some C
  maximal : ∀ (σ : Equiv.Perm (Fin 9)) (p : ℕ), Hat (wirk σ (Equiv.refl _) g) B p →
    ∃ z, Hat g B z ∧ p ≤ z
  anzahl : zahl g B voll = k
  oben : k = 11 → zahl g A voll ≤ 20
  klein : k = 11 → ∀ t < 126, 6 ≤ zahl g B (fuenf t) → 8 ≤ zahl g B (fuenf t)
  gross : ∀ t < 36, zahl g B (siebenE t) ≤ 11
  neben : ∀ t < 36, 6 ≤ zahl g B (siebenE t) → zahl g C (siebenE t) ≤ 4
  zwang : ∀ t < 84, 6 ≤ zahl g B (sechs t) →
    (6 ≤ zahl g A (sechs t) ∨ (zahl g B (sechs t) ≤ 6 ∧ 1 ≤ zahl g C (kreuz t)) ∨
      zahl g B (sechs t) ≤ 4 + zahl g C (weniger (sechs t))) → g (menge t) = some C
  ende : ∀ Z : Finset ℕ, Z.card = 6 → (∀ t ∈ Z, t < 84 ∧ g (menge t) = some C) → False

def BAus (k m n : ℕ) : Prop :=
  ∀ {g A B C}, Regeln k g A B C → Hat g B m → Nein g B n → False

def CAus (k m a c : ℕ) : Prop :=
  ∀ {g A B C}, Regeln k g A B C → Hat g B m → Alle g B m → Hat g A a → Hat g C c → False

variable {g : Farbung} {k m n p a c : ℕ} {A B C : Fin 3}

theorem alle_aus (r : Regeln k g A B C) (h : Hat g B m) (u : mind k m = true) : Alle g B m := by
  obtain ⟨S,sc,s⟩ := mind_wahr u
  have t : S = (range 36).filter (fun e => voll.testBit e = true ∧ g (paar e) = some B) := by
    refine eq_of_subset_of_card_le (fun e he => ?_) (show zahl g B voll ≤ S.card by rw [r.anzahl,sc])
    obtain ⟨lt,b⟩ := h e (s e he)
    exact mem_filter.mpr ⟨mem_range.mpr lt,voll_bit e lt,b⟩
  intro e lt b
  exact s e (by rw [t];exact mem_filter.mpr ⟨mem_range.mpr lt,voll_bit e lt,b⟩)

theorem Nein.alle (h : Nein g B n) : Alle g B (weniger n) :=
  fun e lt b => bit_xor (voll_bit e lt) (h e lt b)

theorem Alle.ober (h : Alle g B m) {u v : ℕ} (a : mind v (m &&& u) = false) :
    zahl g B u < v := by
  by_contra! no
  have t : mind v (m &&& u) = true := by
    refine mind_viel (fun e he => ?_) no
    obtain ⟨l,b,q⟩ := mem_filter.mp he
    rw [Nat.testBit_and,h e (mem_range.mp l) q,b];rfl
  rw [t] at a
  contradiction

theorem Alle.le (h : Alle g B m) (z : Hat g B p) : p ≤ m :=
  Nat.le_of_testBit fun e t => h e (z e t).1 (z e t).2

theorem klein_unter (r : Regeln k g A B C) (v : Nein g B n)
    (u : mind k (weniger n) = false) : False := by
  have t := mind_viel (x := weniger n) (fun e he => by
    obtain ⟨l,_,q⟩ := mem_filter.mp he
    exact v.alle e (mem_range.mp l) q) r.anzahl.ge
  simp [u] at t

theorem hat_voll {j : ℕ} (h : Hat g A a) (u : mind j a = true) : j ≤ zahl g A voll := by
  obtain ⟨S,rfl,s⟩ := mind_wahr u
  refine le_zahl fun e t => ?_
  obtain ⟨lt,q⟩ := h e (s e t)
  exact ⟨lt,voll_bit e lt,q⟩

theorem besser_aus (r : Regeln k g A B C) (h : Hat g B m) (v : Nein g B n) {q : ℕ}
    (lt : p < 2^36) (ok : besser k m n p q = true) : False := by
  simp only [besser,wenn_eq,Bool.cond_false_right,Bool.and_eq_true] at ok
  obtain ⟨u,i,t⟩ := ok
  obtain ⟨σ,l⟩ := umb_wahr u
  have hh : Hat (wirk σ (Equiv.refl _) g) B p := by
    intro e z
    have le : e < 36 := by
      by_contra! le
      have := Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right (by decide) le))
      rw [this] at z
      contradiction
    have d := passt_wahr (p := (p,0)) i e le
    simp only [farbe,wenn_eq,bit_eq,z,bild_eq l le] at d
    exact ⟨le, wirk_paar le |>.mpr (h _ d).2⟩
  obtain ⟨z,s,pz⟩ := r.maximal σ p hh
  cases t1 : Nat.blt (weniger n) p with
  | true =>
    have w : weniger n < p := by simpa [Nat.blt_eq] using t1
    exact (not_lt_of_ge (pz.trans (v.alle.le s))) w
  | false =>
    rw [t1,Bool.cond_false,Bool.and_eq_true] at t
    have w : m < p := by simpa [Nat.blt_eq] using t.2
    exact (not_lt_of_ge (pz.trans ((alle_aus r h t.1).le s))) w

theorem fuenf_aus (r : Regeln k g A B C) (h : Hat g B m) (v : Nein g B n) {t : ℕ}
    (ok : fuenfB k m n t = true) : False := by
  simp only [fuenfB,wenn_eq,mit_eq,Bool.cond_false_right,Bool.and_eq_true] at ok
  obtain ⟨ek,st,hm,s⟩ := ok
  have t1 : t < 126 := by simpa [Nat.blt_eq] using st
  have gr := r.klein (Nat.eq_of_beq_eq_true ek) _ t1 (h.mind hm)
  have w : Alle g B (bif mind k m then m else weniger n) := by
    cases t2 : mind k m with
    | true => exact alle_aus r h t2
    | false => exact v.alle
  apply (not_lt_of_ge gr)
  refine w.ober ?_
  cases t3 : mind 8 (Nat.land (bif mind k m then m else weniger n) (fuenf t)) <;>
    simp_all only [Bool.cond_true,Bool.false_eq_true]

theorem bGabel (e : ℕ) (he : e < 36) (p1 : BAus k (m ||| 2^e) n) (p2 : BAus k m (n ||| 2^e)) :
    BAus k m n := by
  intro g A B C r h v
  by_cases z : g (paar e) = some B
  · exact p1 r (h.zu he z) v
  apply p2 r h
  intro j l y
  have ne : e ≠ j := by rintro rfl;exact z y
  simp [Nat.testBit_or,v j l y,ne]

theorem cGabel (e : ℕ) (he : e < 36) (p1 : CAus k m a (c ||| 2^e)) (p2 : CAus k m (a ||| 2^e) c)
    (ne : bit m e = false := by decide +kernel) : CAus k m a c := by
  intro g A B C r h v i j
  rcases r.farben e he with x|x|x
  · exact p2 r h v (i.zu he x) j
  · rw [bit_eq,v e he x] at ne;contradiction
  exact p1 r h v i (j.zu he x)

theorem wechsel (u : mind k m = true) (p1 : CAus k m 0 0) : BAus k m n := by
  intro g A B C r h _
  exact p1 r h (alle_aus r h u) (by intro i hi;simp at hi) (by intro i hi;simp at hi)
