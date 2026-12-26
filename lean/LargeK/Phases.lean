/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import LargeK.Steps
import LargeK.Reserve

/-! The two phases of the proof. -/

open Finset Reduction Stack
namespace Gross
variable {n k : ℕ} {c : Cube n → Fin k} {R W X : Cube n} {F A : Finset (Fin k)}

/-- First phase. No point of the reserve R is used. The induction is on the number of remaining points
outside R. -/
theorem erstePhase {B H : ℕ} (step : SchrittHalb) (pick : AuswahlAb 2048 (8192 + 2*B) H)
    (low : ∀ X F A, Stand c X F A → preis5 c X F A + 2 * X.card ≤ 2*n → A.card ≤ 2*B)
    (free : ¬ Diamond c) (s : Stand c X F A) (paid : preis5 c X F A + 2 * X.card ≤ 2*n)
    (keep : R ⊆ Xᶜ) :
    ∃ Z P D, Stand c Z P D ∧ preis4 c Z P D + 2 * Z.card ≤ 2*n ∧
      D.card ≤ 2*B ∧ R ⊆ Zᶜ ∧ (Zᶜ \ R).card ≤ H := by
  generalize he : (Xᶜ \ R).card = t
  induction t using Nat.strong_induction_on generalizing X F A with
  | ind t ih =>
    have old := low X F A s paid
    by_cases small : t ≤ H
    · refine ⟨X, F, A, s, ?_, old, keep, by omega⟩
      unfold preis5 at paid
      unfold preis4
      omega
    have dis : Disjoint X (Xᶜ \ R) :=
      disjoint_right.mpr fun _ hy => mem_compl.mp (mem_sdiff.mp hy).1
    obtain ⟨Z, P, D, xz, zv, s', bill⟩ :=
      weiterHalb step pick free s old dis (by omega)
    have keep' : R ⊆ Zᶜ := by
      intro y hy
      refine mem_compl.mpr fun hz => ?_
      rcases mem_union.mp (zv hz) with hx | h
      · exact mem_compl.mp (keep hy) hx
      · exact (mem_sdiff.mp h).2 hy
    have dec : Zᶜ \ R ⊂ Xᶜ \ R := by
      constructor
      · intro y hy
        obtain ⟨hz, out⟩ := mem_sdiff.mp hy
        exact mem_sdiff.mpr ⟨compl_subset_compl.mpr xz.1 hz, out⟩
      · intro rev
        obtain ⟨y, hz, hx⟩ := (ssubset_iff_of_subset xz.1).mp xz
        have h := (mem_union.mp (zv hz)).resolve_left hx
        exact mem_compl.mp (mem_sdiff.mp (rev h)).1 hz
    exact ih _ ((card_lt_card dec).trans_eq he) s' (bill.trans paid) keep' rfl

/-- Second phase. For every step that may still come we set aside 360 auxiliary points and 241
additional old colors. -/
theorem zweitePhase {M L : ℕ} (step : SchrittZwei) (pick : AuswahlAb 120 (360 + M) L)
    (free : ¬ Diamond c) (wr : W ⊆ R) (last : Ende c R W)
    (s : Stand c X F A) (paid : preis4 c X F A + 2 * X.card ≤ 2*n)
    (keep : R \ W ⊆ Xᶜ) (t : ℕ) (out : (Xᶜ \ R).card ≤ t)
    (stock : L + 360*t ≤ (W \ X).card) (budget : A.card + 241*t ≤ M) :
    False := by
  induction t generalizing X F A with
  | zero =>
    apply last X F A s paid _ keep
    intro x hx
    by_contra hn
    have ne : (Xᶜ \ R).Nonempty := ⟨x, mem_sdiff.mpr ⟨hx, hn⟩⟩
    exact (not_lt.mpr out) (card_pos.mpr ne)
  | succ t ih =>
    by_cases xr : Xᶜ ⊆ R
    · exact last X F A s paid xr keep
    obtain ⟨h, hx, hr⟩ := not_subset.mp xr
    have hv : h ∉ W \ X := fun hw => hr (wr (mem_sdiff.mp hw).1)
    have dis : Disjoint X (W \ X) := disjoint_right.mpr fun _ hy => (mem_sdiff.mp hy).2
    obtain ⟨U, uv, cu, Z, P, D, xz, zu, s', new, bill⟩ :=
      weiterZwei step pick free s (by omega) h (mem_compl.mp hx) hv dis (by omega)
    have hz : h ∈ Z := xz (mem_insert_self _ _)
    have xsub := (subset_insert h X).trans xz
    have dec : Zᶜ \ R ⊂ Xᶜ \ R := by
      constructor
      · intro y hy
        obtain ⟨hyz, hyr⟩ := mem_sdiff.mp hy
        exact mem_sdiff.mpr ⟨compl_subset_compl.mpr xsub hyz, hyr⟩
      · intro rev
        exact mem_compl.mp (mem_sdiff.mp (rev (mem_sdiff.mpr ⟨hx, hr⟩))).1 hz
    have unused (y : Fin n) (ny : y ≠ h) (nx : y ∉ X) (nu : y ∉ U) : y ∉ Z := by
      intro hy
      exact nx ((mem_insert.mp ((mem_union.mp (zu hy)).resolve_right nu)).resolve_left ny)
    have keep' : R \ W ⊆ Zᶜ := by
      intro y hy
      obtain ⟨hyr, nyw⟩ := mem_sdiff.mp hy
      exact mem_compl.mpr (unused y (fun e => hr (e ▸ hyr)) (mem_compl.mp (keep hy))
        (fun hu => nyw (mem_sdiff.mp (uv hu)).1))
    have left : (W \ X) \ U ⊆ W \ Z := by
      intro y hy
      obtain ⟨hv', nu⟩ := mem_sdiff.mp hy
      obtain ⟨hyw, nx⟩ := mem_sdiff.mp hv'
      exact mem_sdiff.mpr ⟨hyw, unused y (fun e => hv (e ▸ hv')) nx nu⟩
    have rest := card_le_card left
    have total := card_sdiff_add_card_eq_card uv
    have less := card_lt_card dec
    exact ih s' (bill.trans paid) keep' (by omega) (by omega) (by omega)

end Gross
