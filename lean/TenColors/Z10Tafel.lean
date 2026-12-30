/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import Mathlib.Data.Finset.Card

namespace Kern.ZN.Z10.Tafel
variable {α : Type} [DecidableEq α]

def voll (xs : List α) : ℕ := (1 <<< (1 <<< xs.length)) - 1

def spalte : List α → α → ℕ
  | [], _ => 0
  | x :: xs, y =>
    let k := 1 <<< xs.length
    if y = x then ((1 <<< k) - 1) <<< k
    else
      let t := spalte xs y % (1 <<< k)
      t ||| (t <<< k)

theorem belegung (xs : List α) (f : α → Bool) :
    ∃ i < 2 ^ xs.length, ∀ e ∈ xs, (spalte xs e).testBit i = f e := by
  induction xs with
  | nil => exact ⟨0, by simp, fun _ m => by cases m⟩
  | cons x xs ih =>
    obtain ⟨i,hi,st⟩ := ih
    rw [List.length_cons, Nat.pow_succ]
    cases h : f x
    · refine ⟨i,by omega,?_⟩
      intro e m
      by_cases u : e = x
      · subst e
        simp [spalte,Nat.one_shiftLeft,Nat.testBit_shiftLeft, not_le.mpr hi,h]
      · have z := st e ((List.mem_cons.mp m).resolve_left u)
        simp [spalte,Nat.one_shiftLeft,u,Nat.testBit_or,Nat.testBit_shiftLeft,
          Nat.testBit_mod_two_pow,not_le.mpr hi,hi,z]
    · refine ⟨i + 2 ^ xs.length,by omega,?_⟩
      intro e m
      by_cases u : e = x
      · subst e
        simp [spalte,Nat.one_shiftLeft,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,h,hi]
      · have z := st e ((List.mem_cons.mp m).resolve_left u)
        simp [spalte,Nat.one_shiftLeft,u,Nat.testBit_or,Nat.testBit_shiftLeft,
          Nat.testBit_mod_two_pow,hi,z]

def schwelle (xs : List α) : List α → ℕ → ℕ
  | _, 0 => voll xs
  | [], _+1 => 0
  | e::es, k+1 => (spalte xs e &&& schwelle xs es k) ||| schwelle xs es (k+1)

theorem viele {xs : List α} {i : ℕ} (hi : i < 2 ^ xs.length) {f : α → Bool}
    (st : ∀ e ∈ xs, (spalte xs e).testBit i = f e) (es : List α)
    (sub : ∀ e ∈ es, e ∈ xs) (n : ℕ) (h : n ≤ (es.filter f).length) :
    (schwelle xs es n).testBit i = true := by
  induction es generalizing n with
  | nil =>
    have : n = 0 := by simpa using h
    simp [this,schwelle,voll,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,hi]
  | cons e es ih =>
    cases n with
    | zero => simp [schwelle,voll,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,hi]
    | succ k =>
      rw [schwelle,Nat.testBit_or,Nat.testBit_and,st _ (sub _ List.mem_cons_self)]
      have s : ∀ z ∈ es, z ∈ xs := fun _ m => sub _ (List.mem_cons_of_mem _ m)
      cases w : f e
      · rw [List.filter_cons_of_neg (by simp [w])] at h
        simp [ih s _ h]
      · rw [List.filter_cons_of_pos w,List.length_cons] at h
        simp [ih s k (by omega)]

def muster (xs : List α) : List α → ℕ
  | [] => voll xs
  | e::es => spalte xs e &&& muster xs es

abbrev Zeuge (α : Type) := List α × ℕ

def vereint (xs : List α) : List (Zeuge α) → ℕ
  | [] => 0
  | w::ws => muster xs w.1 ||| vereint xs ws

theorem enthalten (xs es : List α) (i : ℕ) (h : (muster xs es).testBit i = true) :
    ∀ e ∈ es, (spalte xs e).testBit i = true := by
  induction es with
  | nil => intro e m; cases m
  | cons e es ih =>
    rw [muster,Nat.testBit_and,Bool.and_eq_true] at h
    intro z mz
    rcases List.mem_cons.mp mz with rfl|m
    · exact h.1
    · exact ih h.2 _ m

theorem zeuge (xs : List α) (ws : List (Zeuge α)) (i : ℕ)
    (h : (vereint xs ws).testBit i = true) :
    ∃ w ∈ ws, (muster xs w.1).testBit i = true := by
  induction ws with
  | nil => simp [vereint] at h
  | cons w ws ih =>
    rw [vereint,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with m|m
    · exact ⟨w,List.mem_cons_self,m⟩
    · obtain ⟨y,a,b⟩ := ih m
      exact ⟨y,List.mem_cons_of_mem _ a,b⟩

theorem deckt {xs : List α} {ws : List (Zeuge α)} {n : ℕ}
    (check : schwelle xs xs n &&& vereint xs ws = schwelle xs xs n)
    (sub : ∀ w ∈ ws, ∀ e ∈ w.1, e ∈ xs)
    (f : α → Bool) (h : n ≤ (xs.filter f).length) :
    ∃ w ∈ ws, ∀ e ∈ w.1, f e = true := by
  obtain ⟨i,hi,st⟩ := belegung xs f
  have t := viele hi st xs (fun _ m => m) n h
  have b := congrArg (fun z : ℕ => z.testBit i) check
  rw [Nat.testBit_and,t,Bool.true_and] at b
  obtain ⟨w,m,v⟩ := zeuge _ _ i b
  exact ⟨w,m,fun e u => (st e (sub w m e u)).symm.trans (enthalten _ _ _ v e u)⟩

end Kern.ZN.Z10.Tafel
