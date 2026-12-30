/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.L21Blatt

open Finset
namespace Kern.ZN.L21.Test
open Neuner
open Zehner (mit bit mind mit_eq bit_eq wenn_eq)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
variable {k m n a c x d : ℕ}

theorem cNull (k m d a c : ℕ) : cLauf k m d 0 a c = 0 := by cases d <;> rfl
theorem cSchritt_eq (k m d x a c : ℕ) :
    cLauf k m (d+1) x a c = cSchritt k m (cLauf k m d) x a c := rfl
theorem cWahr : ∀ {x a c}, cLauf k m d x a c ≠ 0 → CAus k m a c := by
  induction d with
  | zero => intro x a c h; exact (h rfl).elim
  | succ d ih =>
    intro x a c h
    rw [cSchritt_eq] at h
    simp only [cSchritt,wenn_eq,mit_eq] at h
    set t := Nat.mod x 8
    set y := Nat.div x 8
    cases t2 : Nat.beq t 2 with
    | true =>
      rw [t2,Bool.cond_true] at h
      cases z : reihe m a c 6 y 0 with
      | false => rw [z] at h;exact (h rfl).elim
      | true =>
        intro g A B C r b v i j
        obtain ⟨S,sc,u⟩ := reihe_wahr r b v i j z
        exact r.ende S sc fun e s => (u _ s).2
    | false =>
    rw [t2,Bool.cond_false] at h
    cases t1 : Nat.beq t 1 with
    | true =>
      rw [t1,Bool.cond_true] at h
      set e := Nat.mod y 64
      cases lt : Nat.blt e 36 with
      | false => rw [lt] at h;exact (h rfl).elim
      | true =>
        rw [lt,Bool.cond_true] at h
        cases u : bit m e with
        | true => rw [u] at h;exact (h rfl).elim
        | false =>
          rw [u,Bool.cond_false] at h
          refine cGabel e (by simpa [Nat.blt_eq] using lt) (ih (x := Nat.div y 64) ?_) (ih h) u
          intro z
          apply h
          simp only [Nat.lor_eq,Nat.pow_eq,z,cNull]
    | false =>
    rw [t1,Bool.cond_false] at h
    cases t3 : Nat.beq t 3 with
    | true =>
      rw [t3,Bool.cond_true] at h
      cases eq : Nat.beq k 11 with
      | false => rw [eq] at h;exact (h rfl).elim
      | true =>
        rw [eq,Bool.cond_true] at h
        cases q : mind 21 a with
        | false => rw [q] at h;exact (h rfl).elim
        | true =>
          intro g A B C r _ _ i _
          exact (not_lt_of_ge (r.oben (Nat.eq_of_beq_eq_true eq))) (hat_voll i q)
    | false =>
    rw [t3,Bool.cond_false] at h
    cases t4 : Nat.beq t 4 with
    | false => rw [t4] at h;exact (h rfl).elim
    | true =>
      rw [t4,Bool.cond_true] at h
      cases z : siebenC m c (Nat.mod y 64) with
      | false => rw [z] at h;exact (h rfl).elim
      | true => intro g A B C r b _ _ j;exact sieben_aus r b j z

theorem cGut (h : cTest k m a c x = true) : CAus k m a c :=
  cWahr (d := 30) (x := x) (Nat.ne_of_gt (by simpa [cTest,Nat.blt_eq] using h))

theorem bNull (k d m n : ℕ) : bLauf k d 0 m n = 0 := by cases d <;> rfl
theorem bSchritt_eq (k d x m n : ℕ) :
    bLauf k (d+1) x m n = bSchritt k (bLauf k d) x m n := rfl

theorem bWahr : ∀ {x m n}, bLauf k d x m n ≠ 0 → BAus k m n := by
  induction d with
  | zero => intro x m n h; exact (h rfl).elim
  | succ d ih =>
    intro x m n h
    rw [bSchritt_eq] at h
    simp only [bSchritt,wenn_eq,mit_eq] at h
    set t := Nat.mod x 8
    set y := Nat.div x 8
    cases t1 : Nat.beq t 1 with
    | true =>
      rw [t1,Bool.cond_true] at h
      set e := Nat.mod y 64
      cases lt : Nat.blt e 36 with
      | false => rw [lt] at h;exact (h rfl).elim
      | true =>
        rw [lt,Bool.cond_true] at h
        refine bGabel e (by simpa [Nat.blt_eq] using lt) (ih (x := Nat.div y 64) ?_) (ih h)
        intro z
        apply h
        simp only [Nat.lor_eq,Nat.pow_eq,z,bNull]
    | false =>
    rw [t1,Bool.cond_false] at h
    cases t2 : Nat.beq t 2 with
    | true =>
      rw [t2,Bool.cond_true] at h
      cases u : mind k (weniger n) with
      | true => rw [u] at h;exact (h rfl).elim
      | false => intro g A B C r _ v;exact klein_unter r v u
    | false =>
    rw [t2,Bool.cond_false] at h
    cases t3 : Nat.beq t 3 with
    | true =>
      rw [t3,Bool.cond_true] at h
      cases u : besser k m n (Nat.mod y 0x1000000000)
          (Nat.mod (Nat.div y 0x1000000000) 0x1000000000) with
      | false => rw [u] at h;exact (h rfl).elim
      | true =>
        intro g A B C r b v
        exact besser_aus r b v (Nat.mod_lt _ (by decide)) u
    | false =>
    rw [t3,Bool.cond_false] at h
    cases t4 : Nat.beq t 4 with
    | true =>
      rw [t4,Bool.cond_true] at h
      cases u : mind k m with
      | false => rw [u] at h;exact (h rfl).elim
      | true => rw [u,Bool.cond_true] at h; exact wechsel u (cWahr h)
    | false =>
    rw [t4,Bool.cond_false] at h
    cases t5 : Nat.beq t 5 with
    | true =>
      rw [t5,Bool.cond_true] at h
      set e := Nat.mod y 64
      cases lt : Nat.blt e 36 with
      | false => rw [lt] at h;exact (h rfl).elim
      | true =>
        rw [lt,Bool.cond_true] at h
        cases u : mind 12 (Nat.land m (siebenE e)) with
        | false => rw [u] at h;exact (h rfl).elim
        | true =>
          intro g A B C r b _
          exact (not_lt_of_ge (r.gross e (by simpa [Nat.blt_eq] using lt))) (b.mind u)
    | false =>
    rw [t5,Bool.cond_false] at h
    cases t6 : Nat.beq t 6 with
    | false => rw [t6] at h;exact (h rfl).elim
    | true =>
      rw [t6,Bool.cond_true] at h
      cases z : fuenfB k m n (Nat.mod y 128) with
      | false => rw [z] at h;exact (h rfl).elim
      | true => intro g A B C r b v;exact fuenf_aus r b v z

theorem bGut (h : bTest k m n x = true) : BAus k m n :=
  bWahr (d := 40) (x := x) (Nat.ne_of_gt (by simpa [bTest,Nat.blt_eq] using h))
