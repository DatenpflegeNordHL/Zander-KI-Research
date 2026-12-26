/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import LargeK.Levels

/-! The anonymous marks belong to pairwise different old colors. A color without a mark still has a
witness on X or below. -/
open Finset Reduction
namespace Gross.Halb
variable {n k : ℕ} {c : Cube n → Fin k} {X W : Cube n} {b : Fin k} {t : ℕ}
    {A : Finset (Fin k)} {l : List Marke}

inductive Buch (c : Cube n → Fin k) (X W : Cube n) (t : ℕ) :
    Finset (Fin k) → List Marke → Prop where
  | leer {A : Finset (Fin k)} (null : ∀ b ∈ A, Basis c X W b 0) : Buch c X W t A []
  | dazu {A : Finset (Fin k)} {l : List Marke} {b : Fin k} {s e : ℕ} (frisch : b ∉ A) (vor : s < t)
      (unten : Basis c X W b s) (oben : Sperre c X W b e)
      (rest : Buch c X W t A l) : Buch c X W t (insert b A) ((s,e) :: l)

theorem Buch.weiter (h : Buch c X W t A l) : Buch c X W (t+1) A l := by
  induction h with
  | leer null => exact .leer null
  | dazu frisch vor unten oben _ ih => exact .dazu frisch (by omega) unten oben ih

/-- At a cut all marks that are due may be removed at once. Every remaining color has a proper witness,
and every old color that still occurs stays in the ledger. -/
theorem Buch.bilanz (h : Buch c X W t A l) (dis : Disjoint X W)
    (pos : 0 < t) (klein : t ≤ 12) {T : Cube n} (sub : T ⊆ W) (ct : T.card = t) :
    ∃ B ⊆ A, 5 * B.card + ertrag t l = 5 * A.card ∧
      (∀ b ∈ B, ∃ Z, Z ⊂ X ∪ T ∧ c Z = b) ∧
      ∀ Y, X ∪ T ⊆ Y → c Y ∈ A → c Y ∈ B := by
  induction h with
  | @leer A null =>
    refine ⟨A, Subset.rfl, by simp [ertrag], ?_, fun _ _ h => h⟩
    exact fun b hb => (null b hb).zeuge dis sub (by omega)
  | @dazu A l b s e frisch vor unten oben _ ih =>
    obtain ⟨B, ba, zahl, zeuge, alle⟩ := ih
    rw [ertrag, card_insert_of_notMem frisch]
    by_cases he : e ≤ t
    · refine ⟨B, ba.trans (subset_insert _ _), ?_, zeuge, ?_⟩
      · rw [ite_eq_left he]
        omega
      · intro Y hY col
        exact alle Y hY ((mem_insert.mp col).resolve_left (oben T sub (by omega) (by omega) Y hY))
    · refine ⟨insert b B, insert_subset_insert b ba, ?_, ?_, ?_⟩
      · rw [ite_eq_right he, card_insert_of_notMem (fun hb => frisch (ba hb))]
        omega
      · intro a ha
        rcases mem_insert.mp ha with rfl | ha
        · exact unten.zeuge dis sub (by omega)
        · exact zeuge a ha
      · intro Y hY col
        exact mem_insert.mpr ((mem_insert.mp col).imp_right (alle Y hY))

/-- If the current color is already marked, exactly the corresponding branch of `erneut` applies.
Otherwise it can be taken from the unmarked rest. -/
theorem Buch.suche (h : Buch c X W t A l) (free : ¬ Diamond c) (dis : Disjoint X W)
    (klein : t ≤ 12) {T : Cube n} (sub : T ⊆ W) (ct : T.card = t)
    (hit : Rang c X W b t) (hb : b ∈ A)
    (f : List Marke → Bool) (ok : erneut t f l = true) :
    (Basis c X W b 0 ∧ Buch c X W t (A.erase b) l) ∨
    ∃ l', Buch c X W (t+1) A l' ∧ f l' = true := by
  induction h generalizing f with
  | leer null =>
    exact .inl ⟨null b hb, .leer fun a ha => null a (mem_erase.mp ha).2⟩
  | @dazu A l a s e frisch vor unten oben rest ih =>
    rw [erneut, Bool.and_eq_true, Bool.or_eq_true] at ok
    by_cases eq : a = b
    · subst a
      have ne : ¬ e ≤ t := fun le => oben T sub (by omega) (by omega) _ Subset.rfl (hit T sub ct)
      have nxt := ok.1.resolve_left (fun le => ne (of_decide_eq_true le))
      exact .inr ⟨_, .dazu frisch (by omega) unten
        (oben.kombiniere (sperren free dis unten vor hit)) rest.weiter, nxt⟩
    · have hba := (mem_insert.mp hb).resolve_left (Ne.symm eq)
      rcases ih hba _ ok.2 with ⟨base, r⟩ | ⟨l', r, passed⟩
      · rw [erase_insert_of_ne eq]
        exact .inl ⟨base, .dazu (fun ha => frisch (mem_erase.mp ha).2) vor unten oben r⟩
      · exact .inr ⟨_, .dazu frisch (by omega) unten oben r, passed⟩

/-- The two possibilities for old colors cover the continuation. -/
theorem Buch.alt (h : Buch c X W t A l) (free : ¬ Diamond c) (dis : Disjoint X W)
    (pos : 0 < t) (klein : t ≤ 12) {T : Cube n} (sub : T ⊆ W) (ct : T.card = t)
    (hit : Rang c X W b t) (hb : b ∈ A) (f : List Marke → Bool)
    (erst : f ((0,frist 0 t) :: l) = true) (noch : erneut t f l = true) :
    ∃ l', Buch c X W (t+1) A l' ∧ f l' = true := by
  rcases h.suche free dis klein sub ct hit hb f noch with ⟨h0, r⟩ | done
  · have h' := Buch.dazu (notMem_erase b A) (show 0 < t+1 by omega)
      h0 (sperren free dis h0 pos hit) r.weiter
    rw [insert_erase hb] at h'
    exact ⟨_, h', erst⟩
  · exact done

end Gross.Halb
