/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLRangAlle
import ExplicitBound.ZLPreisFolge
import ExplicitBound.ZLFenster

open Finset
open scoped BigOperators
namespace ZL
variable {d k B : ℕ} {c : Finset (Fin d) → Fin k} {P L R : Finset (Fin k)}
  {X W : Finset (Fin d)} {b : Fin k}

def trefferwert_neu (c : Finset (Fin d) → Fin k) (b : Fin k) (X : Finset (Fin d)) : ℚ :=
  if c X = b then RangNeu.gew X.card else 0

def zaehlt_neu (c : Finset (Fin d) → Fin k) (R : Finset (Fin k)) (X : Finset (Fin d)) : ℚ :=
  if c X ∈ R then RangNeu.gew X.card else 0

theorem treffer_le_neu (c : Finset (Fin d) → Fin k) (b : Fin k) (X : Finset (Fin d)) :
    trefferwert_neu c b X ≤ punkt c b X := by
  unfold trefferwert_neu punkt
  split
  · exact RangNeu.klein _
  · exact le_rfl

theorem gang_treffer_neu (W : Finset (Fin d)) (c : Finset (Fin d) → Fin k) (R : Finset (Fin k)) :
    gang W (zaehlt_neu c R) = ∑ b ∈ R, gang W (trefferwert_neu c b) := by
  have eq (X : Finset (Fin d)) : zaehlt_neu c R X = ∑ b ∈ R, trefferwert_neu c b X := by
    simp [zaehlt_neu, trefferwert_neu]
  unfold gang
  rw [sum_comm (s := R)]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [eq]
  rw [expect_sum_comm]

theorem gang_zerlegt_neu (W : Finset (Fin d)) (c : Finset (Fin d) → Fin k) (P L : Finset (Fin k))
    (sub : L ⊆ P) : gang W (zaehlt_neu c P) = gang W (zaehlt_neu c (P \ L)) + gang W (zaehlt_neu c L) := by
  rw [gang_treffer_neu, gang_treffer_neu, gang_treffer_neu, sum_sdiff sub]

theorem gang_deckt_neu (deck : ∀ X ⊆ W, c X ∈ P) :
    (W.card:ℚ) - 12502/1000 ≤ gang W (zaehlt_neu c P) := by
  have eq : gang W (zaehlt_neu c P) = ∑ i ∈ range (W.card+1), RangNeu.gew i := by
    refine sum_congr rfl fun i hi => ?_
    have le : i ≤ W.card := by have := mem_range.mp hi; omega
    rw [← expect_const (powersetCard_nonempty.mpr le) (RangNeu.gew i)]
    refine expect_congr rfl fun X hx => ?_
    obtain ⟨sub,eq⟩ := mem_powersetCard.mp hx
    rw [zaehlt_neu, ite_eq_left (deck _ sub), eq]
  rw [eq]
  have z := RangNeu.gesamt (W.card+1)
  push_cast at z
  linarith

namespace Minimal
variable (m : Minimal B c P L)
include m

theorem anker_neu (W : Finset (Fin d)) (hl : b ∈ L) :
    gang W (trefferwert_neu c b) ≤ 21/20 := by
  apply gang_letzter _ _ (by norm_num)
  intro X _ hit
  have h : c X = b := by by_contra e; simp [trefferwert_neu,e] at hit
  have lebt : b ∉ tot c L X := fun e => (mem_tot.mp e).2 X (Subset.refl _) h
  apply RangNeu.folge
  · intro i ii _
    exact expect_eq_zero fun T ht => by
      unfold trefferwert_neu
      rw [(mem_powersetCard.mp ht).2, RangNeu.frueh ii, ite_self]
  · rw [powersetCard_self, expect_singleton, trefferwert_neu, ite_eq_left h]
  · intro i hi
    have eq (T : Finset (Fin d)) (ht : T ∈ X.powersetCard i) :
        trefferwert_neu c b T = RangNeu.gew i * punkt c b T := by
      unfold trefferwert_neu punkt
      rw [(mem_powersetCard.mp ht).2]
      split <;> simp
    rw [expect_congr rfl eq, ← mul_expect]
    apply mul_le_mul_of_nonneg_left _ (RangNeu.pos i)
    apply le_min
    · exact expect_le (powersetCard_nonempty.mpr hi.le) fun T _ => by unfold punkt; split <;> norm_num
    unfold punkt
    rw [expect_eq_sum_div_card, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, card_powersetCard]
    apply div_le_div_of_nonneg_right _ (by positivity)
    norm_cast
    apply m.breite hl lebt
    · exact fun _ ht => ⟨(mem_filter.mp ht).2, (mem_powersetCard.mp (mem_filter.mp ht).1).1⟩
    · intro U hu T ht ut
      have := (mem_powersetCard.mp (mem_filter.mp ht).1).2
      have := (mem_powersetCard.mp (mem_filter.mp hu).1).2
      exact eq_of_subset_of_card_le ut (by omega)

theorem freie_neu (W : Finset (Fin d)) (R : Finset (Fin k)) :
    gang W (zaehlt_neu c R) ≤ 5 * R.card := by
  rw [gang_treffer_neu, mul_comm, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro b _
  apply le_trans _ (m.fenster W b)
  exact sum_le_sum fun _ _ => expect_le_expect fun T _ => treffer_le_neu c b T

theorem alte_neu (W : Finset (Fin d)) (sub : R ⊆ L) :
    gang W (zaehlt_neu c R) ≤ 21/20 * R.card := by
  rw [gang_treffer_neu, mul_comm, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun _ h => m.anker_neu W (sub h)

end Minimal
end ZL
