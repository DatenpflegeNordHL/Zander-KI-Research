/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLKlein

namespace ZL.Acht
theorem teile {α β} {ok : α → β → Bool} {v : List α} {w : List β} (i : ℕ)
    (a : synchron ok (v.take i) (w.take i))
    (b : synchron ok (v.drop i) (w.drop i)) : synchron ok v w := by
  induction i generalizing v w with
  | zero => simpa
  | succ i ih =>
    cases v <;> cases w <;> simp only [List.take_succ_cons,List.drop_succ_cons,
      List.take_nil,List.drop_nil,synchron,Bool.and_eq_true] at *
    all_goals first | exact ⟨a.1, ih a.2 b⟩ | trivial
end ZL.Acht
