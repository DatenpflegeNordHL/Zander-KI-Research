/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import FixedGap.Proof
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.IntervalCases

/-! The main theorem stated with the poset `D j` and notions from Mathlib, and the
comparison with `Abstand.Raute`, the form used in the proof. -/

namespace Gutachten

/-- Elements of Dⱼ: bottom, j middle elements, top. -/
inductive D (j : ℕ) where
  | bot : D j
  | mid : Fin j → D j
  | top : D j
  deriving DecidableEq, Fintype

namespace D
variable {j : ℕ}

instance : PartialOrder (D j) where
  le a b := a = bot ∨ b = top ∨ a = b
  le_refl a := .inr (.inr rfl)
  le_trans a b c := by
    rintro (rfl | rfl | rfl) (h | h | h) <;> simp_all
  le_antisymm a b := by
    rintro (rfl | rfl | rfl) (h | h | h) <;> simp_all

theorem le_def {a b : D j} : a ≤ b ↔ a = bot ∨ b = top ∨ a = b := Iff.rfl

/-! Sanity checks: bot is least, top is greatest, the middle is an antichain, and there are
j + 2 elements. -/

theorem bot_least : IsLeast (Set.univ : Set (D j)) bot := ⟨trivial, fun _ _ => .inl rfl⟩
theorem top_greatest : IsGreatest (Set.univ : Set (D j)) top :=
  ⟨trivial, fun _ _ => .inr (.inl rfl)⟩
theorem mid_le {a b : Fin j} : mid a ≤ mid b ↔ a = b := by simp [le_def]
theorem bot_lt_mid (a : Fin j) : (bot : D j) < mid a :=
  lt_of_le_of_ne (.inl rfl) (by simp)
theorem mid_lt_top (a : Fin j) : (mid a : D j) < top :=
  lt_of_le_of_ne (.inr (.inl rfl)) (by simp)
theorem card : Fintype.card (D j) = j + 2 := by
  let e : D j ≃ Option (Option (Fin j)) :=
    { toFun := fun | bot => none | top => some none | mid a => some (some a)
      invFun := fun | none => bot | some none => top | some (some a) => mid a
      left_inv := by rintro (_ | _ | _) <;> rfl
      right_inv := by rintro (_ | _ | _) <;> rfl }
  simp [Fintype.card_congr e]
end D

-- The order on subsets is the one from Mathlib.
example (n : ℕ) (a b : Finset (Fin n)) : a ≤ b ↔ ∀ x, x ∈ a → x ∈ b := Iff.rfl
example (n : ℕ) (a b : Reduction.Cube n) : a ⊆ b ↔ ∀ x, x ∈ a → x ∈ b := Iff.rfl
example (n : ℕ) (a b : Reduction.Cube n) :
    a ⊂ b ↔ (∀ x, x ∈ a → x ∈ b) ∧ ¬ ∀ x, x ∈ b → x ∈ a := Iff.rfl

/-- Monochromatic induced copy: an order embedding with constant color. -/
def Kopie (j : ℕ) {n k : ℕ} (c : Finset (Fin n) → Fin k) : Prop :=
  ∃ f : D j ↪o Finset (Fin n), ∃ t : Fin k, ∀ x, c (f x) = t

/-- Every k-coloring of all elements of Bₙ contains a monochromatic copy of Dⱼ. -/
def Erzwingt (j n k : ℕ) : Prop := ∀ c : Finset (Fin n) → Fin k, Kopie j c

/-- r is the Ramsey number Rₖ(Dⱼ): a least element, so in particular the set is nonempty. -/
def IstRamsey (j k r : ℕ) : Prop := IsLeast {n | Erzwingt j n k} r

/-- Both notions of a copy agree for all j ≥ 1. -/
theorem kopie_iff_raute {j n k : ℕ} (hj : 1 ≤ j) (c : Finset (Fin n) → Fin k) :
    Kopie j c ↔ Abstand.Raute j c := by
  constructor
  · rintro ⟨f, t, h⟩
    refine ⟨f .bot, f .top, fun i => f (.mid i), by rw [h, h], fun i => by rw [h, h],
      fun i => ⟨f.lt_iff_lt.mpr (D.bot_lt_mid i), f.lt_iff_lt.mpr (D.mid_lt_top i)⟩,
      fun a b ab sub => ab (D.mid_le.mp (f.le_iff_le.mp sub))⟩
  · rintro ⟨l, u, p, e, q, s, a⟩
    have lu : l ⊂ u := (s ⟨0, hj⟩).1.trans (s ⟨0, hj⟩).2
    let g : D j → Finset (Fin n) := fun | .bot => l | .mid i => p i | .top => u
    refine ⟨OrderEmbedding.ofMapLEIff g ?_, c l, ?_⟩
    · rintro (_ | x | _) (_ | y | _)
      · exact iff_of_true (le_refl l) (le_refl _)
      · exact iff_of_true (s y).1.subset (.inl rfl)
      · exact iff_of_true lu.subset (.inl rfl)
      · exact iff_of_false (s x).1.2 (by simp [D.le_def])
      · rw [D.mid_le]
        exact ⟨fun h => by_contra fun ne => a x y ne h, fun h => h ▸ le_refl (p x)⟩
      · exact iff_of_true (s x).2.subset (.inr (.inl rfl))
      · exact iff_of_false lu.2 (by simp [D.le_def])
      · exact iff_of_false (s y).2.2 (by simp [D.le_def])
      · exact iff_of_true (le_refl u) (le_refl _)
    · rintro (_ | x | _)
      · rfl
      · exact q x
      · exact e.symm

theorem menge_eq {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    {n | Erzwingt j n k} = {n | ∀ c : Reduction.Cube n → Fin k, Abstand.Raute j c} :=
  Set.ext fun _ => forall_congr' fun c => kopie_iff_raute hj c

/-- Sanity check: the property passes to every larger dimension. -/
theorem erzwingt_mono {j n m k : ℕ} (h : n ≤ m) (e : Erzwingt j n k) : Erzwingt j m k := by
  intro c
  let g : Finset (Fin n) ↪o Finset (Fin m) := Finset.mapEmbedding (Fin.castLEEmb h)
  obtain ⟨f, t, ht⟩ := e (c ∘ g)
  exact ⟨f.trans g, t, ht⟩

/-- Hence the Ramsey number is a threshold. -/
theorem schwelle {j k r : ℕ} (h : IstRamsey j k r) (n : ℕ) : Erzwingt j n k ↔ r ≤ n :=
  ⟨fun e => h.2 e, fun le => erzwingt_mono le h.1⟩

theorem raute_fuenf_aus_sechs {n k : ℕ} (h : Erzwingt 6 n k) : Erzwingt 5 n k := fun c =>
  (kopie_iff_raute (by decide) c).mpr
    (Abstand.raute_mono (by decide) ((kopie_iff_raute (by decide) c).mp (h c)))

theorem nichtleer_sechs (k : ℕ) : {n | Erzwingt 6 n k}.Nonempty := by
  obtain ⟨B, h⟩ := Abstand.erzwungen
  exact ⟨4 * k + B, fun c => (kopie_iff_raute (by decide) c).mpr (h k _ le_rfl c)⟩

theorem nichtleer_fuenf (k : ℕ) : {n | Erzwingt 5 n k}.Nonempty :=
  (nichtleer_sechs k).mono fun _ => raute_fuenf_aus_sechs

/-- For j = 5, 6 and every k, `Abstand.R` is the Ramsey number. -/
theorem ramsey_fuenf (k : ℕ) : IstRamsey 5 k (Abstand.R 5 k) := by
  have ne := nichtleer_fuenf k
  unfold IstRamsey Abstand.R
  rw [← menge_eq (by decide)]
  exact ⟨Nat.sInf_mem ne, fun _ => Nat.sInf_le⟩

theorem ramsey_sechs (k : ℕ) : IstRamsey 6 k (Abstand.R 6 k) := by
  have ne := nichtleer_sechs k
  unfold IstRamsey Abstand.R
  rw [← menge_eq (by decide)]
  exact ⟨Nat.sInf_mem ne, fun _ => Nat.sInf_le⟩

/-- **Main theorem.** The numbers a and b are Rₖ(D₅) and Rₖ(D₆), the least dimensions in which
every coloring contains a monochromatic induced copy. -/
theorem hauptsatz : ∃ B : ℕ, ∀ k : ℕ, 1 ≤ k → ∃ a b : ℕ,
    IsLeast {n | ∀ c : Finset (Fin n) → Fin k,
      ∃ f : D 5 ↪o Finset (Fin n), ∃ t, ∀ x, c (f x) = t} a ∧
    IsLeast {n | ∀ c : Finset (Fin n) → Fin k,
      ∃ f : D 6 ↪o Finset (Fin n), ∃ t, ∀ x, c (f x) = t} b ∧
    4 * k ≤ a ∧ a ≤ b ∧ b ≤ 4 * k + B := by
  obtain ⟨B, h⟩ := Abstand.festerAbstand
  exact ⟨B, fun k hk => ⟨_, _, ramsey_fuenf k, ramsey_sechs k, h k hk⟩⟩

/-- **Limit.** The sequence of Ramsey numbers is unique, and divided by k it tends to 4. -/
theorem grenzwert {j : ℕ} (hj : j = 5 ∨ j = 6) :
    ∃! r : ℕ → ℕ, (∀ k, IstRamsey j k (r k)) ∧
      Filter.Tendsto (fun k => (r k : ℝ) / k) Filter.atTop (nhds 4) := by
  rcases hj with rfl | rfl
  · exact ⟨Abstand.R 5, ⟨ramsey_fuenf, Abstand.grenzwert_fuenf⟩,
      fun r hr => funext fun k => (hr.1 k).unique (ramsey_fuenf k)⟩
  · exact ⟨Abstand.R 6, ⟨ramsey_sechs, Abstand.grenzwert_sechs⟩,
      fun r hr => funext fun k => (hr.1 k).unique (ramsey_sechs k)⟩

/-- Below 4k there is a coloring without a monochromatic copy. -/
theorem gegenfaerbung {k n : ℕ} (hk : 1 ≤ k) (hn : n < 4 * k) :
    ∃ c : Finset (Fin n) → Fin k, ¬ Kopie 5 c := by
  obtain ⟨B, h⟩ := Abstand.festerAbstand
  by_contra! no
  exact absurd ((ramsey_fuenf k).2 no) (by have := (h k hk).1; omega)

/-- Sanity check for k = 1 with Sperner's theorem from Mathlib: D₅ does not embed below
dimension 4. -/
theorem zu_klein {n : ℕ} (hn : n < 4) (f : D 5 ↪o Finset (Fin n)) : False := by
  let g : Fin 5 ↪ Finset (Fin n) :=
    ⟨fun i => f (.mid i), fun a b h => D.mid.inj (f.injective h)⟩
  have anti : IsAntichain (fun a b : Finset (Fin n) => a ⊆ b) ((Finset.univ.map g : Finset (Finset (Fin n))) : Set _) := by
    intro x hx y hy xy sub
    simp only [Finset.coe_map, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact xy (congrArg g (D.mid_le.mp (f.le_iff_le.mp sub)))
  have := anti.sperner
  rw [Finset.card_map, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at this
  interval_cases n <;> revert this <;> decide

theorem vier_sechs : Erzwingt 6 4 1 := fun c =>
  (kopie_iff_raute (by decide) c).mpr
    ⟨∅, Finset.univ, ![{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}],
      Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _, by decide, by decide⟩

theorem eins_fuenf : IstRamsey 5 1 4 :=
  ⟨raute_fuenf_aus_sechs vier_sechs, fun n h => by
    by_contra lt
    obtain ⟨f, -⟩ := h fun _ => 0
    exact zu_klein (not_le.mp lt) f⟩

theorem eins_sechs : IstRamsey 6 1 4 :=
  ⟨vier_sechs, fun _ h => eins_fuenf.2 (raute_fuenf_aus_sechs h)⟩

theorem eins_R : Abstand.R 5 1 = 4 ∧ Abstand.R 6 1 = 4 :=
  ⟨(ramsey_fuenf 1).unique eins_fuenf, (ramsey_sechs 1).unique eins_sechs⟩

end Gutachten
