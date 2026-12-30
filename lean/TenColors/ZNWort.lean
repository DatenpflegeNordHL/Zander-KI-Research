/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNBlock

open Finset
namespace Kern.ZN.Wort

structure Rule where
  tag : ℕ
  p : ℕ
  q : ℕ
  pre : List (ℕ × ℕ)
  fees : List (ℕ × ℕ)

abbrev Word := ℕ → ℕ
structure Spec where
  n : ℕ
  d : ℕ
  t : ℕ
  lower : List ℕ
  upper : List ℕ
  R : List ℕ

def limit (s : Spec) (j : ℕ) := if j = 0 then s.t else 1

def valid (s : Spec) (e : Rule) : Bool :=
  decide (e.q ≤ s.d) &&
  (e.pre.all fun a => decide (a.1 ∈ s.R ∧ (a.1 ≤ e.p ∨ e.q ≤ a.1))) &&
  decide ((e.p = 0 ∧ e.tag ∈ s.lower) ∨ ((e.p,e.tag) ∈ e.pre ∧ limit s e.tag = 1)) &&
  decide ((e.q = s.d ∧ e.tag ∈ s.upper) ∨ ((e.q,e.tag) ∈ e.pre ∧ limit s e.tag = 1)) &&
  (e.fees.all fun a => decide (a.1 ∈ s.R ∧ e.p < a.1 ∧ a.1 < e.q))

def fits (e : Rule) (x : Word) : Bool := e.pre.all fun a => x a.1 == a.2

def amount (s : Spec) (b : Bool) (x : Word) (e : Rule) (a : ℕ × ℕ) : ℕ :=
  if b then if x a.1 == e.tag then a.2 * binom (e.q-e.p) (a.1-e.p) else 0
  else a.2 * (5 * limit s e.tag)

def charge (s : Spec) (b : Bool) (x : Word) (e : Rule) : ℕ :=
  if fits e x then (e.fees.map (amount s b x e)).sum else 0

def costs (s : Spec) (b : Bool) (x : Word) (E : List Rule) :=
  (E.map (charge s b x)).sum

def win (s : Spec) (E : List Rule) (x : Word) :=
  decide (costs s false x E < costs s true x E)

def test (s : Spec) (E : List Rule) : List ℕ → Word → Bool
  | [], x => win s E x
  | r :: rs, x => (List.range s.n).all fun j => test s E rs (fun i => if i = r then j else x i)

end Kern.ZN.Wort
