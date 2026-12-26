/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.System
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-! The graph obstruction on seventeen points, without reference to the number
of colours.  `graph17` is the counting argument for an arbitrary predicate "blue"; `Auf.graph17`
derives its hypotheses from a local system in the dual order. -/

open Finset
namespace Kern
variable {d k : ℕ}

/-- The sets of size `r` in `Z` that are not blue. -/
def Unblau (B : Finset (Fin d) → Prop) [DecidablePred B] (Z : Finset (Fin d)) (r : ℕ) :
    Finset (Finset (Fin d)) := (powersetCard r Z).filter (¬ B ·)

theorem mem_unblau {B : Finset (Fin d) → Prop} [DecidablePred B] {Z x : Finset (Fin d)} {r : ℕ} :
    x ∈ Unblau B Z r ↔ (x ⊆ Z ∧ x.card = r) ∧ ¬ B x := by
  simp [Unblau, mem_powersetCard]

section
variable {B : Finset (Fin d) → Prop} [DecidablePred B] {Z : Finset (Fin d)}

private theorem kante_sub {W x : Finset (Fin d)} (WZ : W ⊆ Z) :
    x ∈ (Unblau B Z 2).filter (· ⊆ W) ↔ (x ⊆ W ∧ x.card = 2) ∧ ¬ B x := by
  rw [mem_filter, mem_unblau]
  exact ⟨fun h => ⟨⟨h.2, h.1.1.2⟩, h.1.2⟩, fun h => ⟨⟨⟨h.1.1.trans WZ, h.1.2⟩, h.2⟩, h.1.1⟩⟩

/-- Local inequality on one five-set: `e` edges, `m` incidences with nonblue triples. -/
private theorem lokal {W : Finset (Fin d)} (WZ : W ⊆ Z) (cW : W.card = 5)
    (vier : ∀ S ⊆ Z, S.card = 4 → ∃ Q ⊆ S, Q.card = 2 ∧ ¬ B Q)
    (blau : B W → ∀ F : Finset (Finset (Fin d)), (∀ x ∈ F, B x ∧ x ≠ ∅ ∧ x ⊂ W) →
      IsAntichain (· ⊆ ·) (F : Set (Finset (Fin d))) → F.card ≤ 5) :
    let e := ((Unblau B Z 2).filter (· ⊆ W)).card
    let m := ∑ T ∈ (Unblau B Z 3).filter (· ⊆ W), ((Unblau B Z 2).filter (· ⊆ T)).card
    e * e + 25 ≤ 5 * e + 5 * m + 10 * (if B W then 0 else e) := by
  intro e m
  have he : (Unblau B Z 2).filter (· ⊆ W) = (powersetCard 2 W).filter (¬ B ·) := by
    ext x; rw [kante_sub WZ, mem_filter, mem_powersetCard]
  have hb := card_filter_add_card_filter_not (s := powersetCard 2 W) B
  have e10 : ((powersetCard 2 W).filter B).card + e = 10 := by
    rw [card_powersetCard, cW] at hb
    simp only [e, he]
    exact hb
  by_cases bW : B W
  · simp only [bW, ite_true]
    have fuenf := blau bW
    have anti (r : ℕ) (F : Finset (Finset (Fin d))) (hF : ∀ x ∈ F, x.card = r) :
        IsAntichain (· ⊆ ·) (F : Set (Finset (Fin d))) := fun x hx y hy ne s =>
      ne (eq_of_subset_of_card_le s (by rw [hF x hx, hF y hy]))
    have eig (r : ℕ) (r0 : 0 < r) (r5 : r < 5) (x) (hx : x ∈ (powersetCard r W).filter B) :
        B x ∧ x ≠ ∅ ∧ x ⊂ W := by
      obtain ⟨p, b⟩ := mem_filter.mp hx
      obtain ⟨s, cx⟩ := mem_powersetCard.mp p
      refine ⟨b, fun e => ?_, Finset.ssubset_iff_subset_ne.mpr ⟨s, fun e => ?_⟩⟩
      · rw [e, card_empty] at cx; omega
      · rw [e] at cx; omega
    have rang (r : ℕ) (x) (hx : x ∈ (powersetCard r W).filter B) : x.card = r :=
      (mem_powersetCard.mp (mem_filter.mp hx).1).2
    have b2 : ((powersetCard 2 W).filter B).card ≤ 5 :=
      fuenf _ (eig 2 (by omega) (by omega)) (anti 2 _ (rang 2))
    have b3 : ((powersetCard 3 W).filter B).card ≤ 5 :=
      fuenf _ (eig 3 (by omega) (by omega)) (anti 3 _ (rang 3))
    -- blue triples all of whose pairs are edges
    let V := ((powersetCard 3 W).filter B).filter fun T => ∀ Q ⊆ T, Q.card = 2 → ¬ B Q
    have mix : ((powersetCard 2 W).filter B ∪ V).card ≤ 5 := by
      refine fuenf _ (fun x hx => ?_) (fun x hx y hy ne s => ?_)
      · rcases mem_union.mp hx with a | a
        · exact eig 2 (by omega) (by omega) x a
        · exact eig 3 (by omega) (by omega) x (mem_filter.mp a).1
      · rcases mem_union.mp (mem_coe.mp hx) with a | a <;>
          rcases mem_union.mp (mem_coe.mp hy) with b | b
        · exact ne (eq_of_subset_of_card_le s (by rw [rang 2 x a, rang 2 y b]))
        · exact (mem_filter.mp b).2 x s (rang 2 x a) (mem_filter.mp a).2
        · have := card_le_card s
          rw [rang 2 y b, rang 3 x (mem_filter.mp a).1] at this
          omega
        · exact ne (eq_of_subset_of_card_le s
            (by rw [rang 3 x (mem_filter.mp a).1, rang 3 y (mem_filter.mp b).1]))
    have dis : Disjoint ((powersetCard 2 W).filter B) V := disjoint_left.mpr fun x a b => by
      have := rang 2 x a
      have := rang 3 x (mem_filter.mp b).1
      omega
    rw [card_union_of_disjoint dis] at mix
    -- all incidences of edges and triples
    let f := fun T : Finset (Fin d) => ((Unblau B Z 2).filter (· ⊆ T)).card
    have alle : ∑ T ∈ powersetCard 3 W, f T = 3 * e := by
      have := count_swap (powersetCard 3 W) ((Unblau B Z 2).filter (· ⊆ W)) (fun T Q => Q ⊆ T)
      have drei : ∀ Q ∈ (Unblau B Z 2).filter (· ⊆ W),
          ((powersetCard 3 W).filter (Q ⊆ ·)).card = 3 := fun Q hQ => by
        obtain ⟨⟨QW, cQ⟩, _⟩ := (kante_sub WZ).mp hQ
        change (band Q W 3).card = 3
        rw [card_band QW (by omega), cW, cQ]; rfl
      rw [Nat.mul_comm, ← sum_const_nat drei, ← this]
      refine sum_congr rfl fun T hT => congrArg card ?_
      have TW := (mem_powersetCard.mp hT).1
      ext Q
      simp only [mem_filter]
      exact ⟨fun h => ⟨⟨h.1, h.2.trans TW⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    have teilung := sum_filter_add_sum_filter_not (powersetCard 3 W) B f
    have hm : ∑ T ∈ (powersetCard 3 W).filter (¬ B ·), f T = m := by
      refine sum_congr ?_ fun _ _ => rfl
      ext T
      simp only [mem_filter, mem_unblau, mem_powersetCard]
      exact ⟨fun h => ⟨⟨⟨h.1.1.trans WZ, h.1.2⟩, h.2⟩, h.1.1⟩, fun h => ⟨⟨h.2, h.1.1.2⟩, h.1.2⟩⟩
    have oben : ∑ T ∈ (powersetCard 3 W).filter B, f T ≤
        ∑ T ∈ (powersetCard 3 W).filter B,
          (2 + if ∀ Q ⊆ T, Q.card = 2 → ¬ B Q then 1 else 0) := by
      refine sum_le_sum fun T hT => ?_
      obtain ⟨TW, cT⟩ := mem_powersetCard.mp (mem_filter.mp hT).1
      have ft : (Unblau B Z 2).filter (· ⊆ T) = (powersetCard 2 T).filter (¬ B ·) := by
        ext x; rw [kante_sub (TW.trans WZ), mem_filter, mem_powersetCard]
      have p3 : (powersetCard 2 T).card = 3 := by rw [card_powersetCard, cT]; rfl
      have hf : f T = ((powersetCard 2 T).filter (¬ B ·)).card := congrArg card ft
      split_ifs with all
      · rw [hf]; exact (card_filter_le _ _).trans p3.le
      · push Not at all
        obtain ⟨Q, QT, cQ, bQ⟩ := all
        have : ((powersetCard 2 T).filter (¬ B ·)).card < (powersetCard 2 T).card :=
          card_lt_card (filter_ssubset.mpr ⟨Q, mem_powersetCard.mpr ⟨QT, cQ⟩, by simpa using bQ⟩)
        omega
    rw [sum_add_distrib, sum_const, smul_eq_mul, ← card_filter] at oben
    change _ ≤ _ + V.card at oben
    have summe : ∑ T ∈ (powersetCard 3 W).filter B, f T + m = 3 * e := by
      rw [← hm, ← alle]; exact teilung
    have : 2 * e ≤ m + 5 := by omega
    have e5 : 5 ≤ e := by omega
    have e10' : e ≤ 10 := by omega
    interval_cases e <;> omega
  · simp only [bW, ite_false]
    -- two different edges
    have : 2 ≤ e := by
      obtain ⟨S, SW, cS⟩ := exists_subset_card_eq (show 4 ≤ W.card by omega)
      obtain ⟨Q, QS, cQ, nQ⟩ := vier S (SW.trans WZ) cS
      obtain ⟨a, aQ⟩ := card_pos.mp (show 0 < Q.card by omega)
      have aW := SW (QS aQ)
      obtain ⟨R, RS, cR, nR⟩ := vier (W.erase a) ((erase_subset _ _).trans WZ)
        (by rw [card_erase_of_mem aW, cW])
      have ne : Q ≠ R := fun e => notMem_erase a W (RS (e ▸ aQ))
      rw [← card_pair ne]
      refine card_le_card (insert_subset ?_ (singleton_subset_iff.mpr ?_))
      · exact (kante_sub WZ).mpr ⟨⟨QS.trans SW, cQ⟩, nQ⟩
      · exact (kante_sub WZ).mpr ⟨⟨RS.trans (erase_subset _ _), cR⟩, nR⟩
    have : e ≤ 10 := by omega
    have : e * e + 25 ≤ 15 * e := by interval_cases e <;> omega
    omega

/-- Number of five-sets of `Z` above two pairs. -/
private theorem paare (cZ : Z.card = 17) {Q R : Finset (Fin d)} (QZ : Q ⊆ Z) (RZ : R ⊆ Z)
    (cQ : Q.card = 2) (cR : R.card = 2) :
    ((powersetCard 5 Z).filter fun W => Q ⊆ W ∧ R ⊆ W).card =
      13 + 78 * (Q ∩ R).card + if Q = R then 286 else 0 := by
  have eq : (powersetCard 5 Z).filter (fun W => Q ⊆ W ∧ R ⊆ W) = band (Q ∪ R) Z 5 := by
    simp only [band, union_subset_iff]
  have un := card_union_add_card_inter Q R
  rw [eq, card_band (union_subset QZ RZ) (by omega), cZ]
  have le : (Q ∩ R).card ≤ 2 := cQ ▸ card_le_card inter_subset_left
  by_cases e : Q = R
  · subst e
    rw [union_self, inter_self, cQ, ite_eq_left rfl]; rfl
  · have lt : (Q ∩ R).card < 2 := by
      refine lt_of_le_of_ne le fun h => e ?_
      have a := eq_of_subset_of_card_le (inter_subset_left : Q ∩ R ⊆ Q) (by omega)
      have b := eq_of_subset_of_card_le (inter_subset_right : Q ∩ R ⊆ R) (by omega)
      exact a.symm.trans b
    rw [ite_eq_right e]
    rcases (by omega : (Q ∩ R).card = 0 ∨ (Q ∩ R).card = 1) with h | h
    · rw [h, show (Q ∪ R).card = 4 by omega]; rfl
    · rw [h, show (Q ∪ R).card = 3 by omega]; rfl

/-- **Graph obstruction.**  `B` is "blue" and the pairs of `Z` that are not blue are the edges.
Every four-set contains an edge, every edge lies in at most five nonblue triples and in at most
five nonblue five-sets, and the blue sets strictly inside a blue five-set have width at most
five.  On seventeen points this is impossible. -/
theorem graph17 (cZ : Z.card = 17)
    (vier : ∀ S ⊆ Z, S.card = 4 → ∃ Q ⊆ S, Q.card = 2 ∧ ¬ B Q)
    (drei : ∀ Q ⊆ Z, Q.card = 2 → ¬ B Q → ((Unblau B Z 3).filter (Q ⊆ ·)).card ≤ 5)
    (fuenf : ∀ Q ⊆ Z, Q.card = 2 → ¬ B Q → ((Unblau B Z 5).filter (Q ⊆ ·)).card ≤ 5)
    (blau : ∀ W ⊆ Z, W.card = 5 → B W → ∀ F : Finset (Finset (Fin d)),
      (∀ x ∈ F, B x ∧ x ≠ ∅ ∧ x ⊂ W) → IsAntichain (· ⊆ ·) (F : Set (Finset (Fin d))) →
        F.card ≤ 5) : False := by
  set E := Unblau B Z 2 with hE
  set K := powersetCard 5 Z with hK
  have cK : K.card = 6188 := by rw [hK, card_powersetCard, cZ]; rfl
  have kE {Q} (h : Q ∈ E) : Q ⊆ Z ∧ Q.card = 2 ∧ ¬ B Q :=
    ⟨(mem_unblau.mp h).1.1, (mem_unblau.mp h).1.2, (mem_unblau.mp h).2⟩
  let e := fun W : Finset (Fin d) => (E.filter (· ⊆ W)).card
  let m := fun W : Finset (Fin d) => ∑ T ∈ (Unblau B Z 3).filter (· ⊆ W), e T
  have punkt := sum_le_sum fun W (hW : W ∈ K) =>
    lokal (mem_powersetCard.mp hW).1 (mem_powersetCard.mp hW).2 vier
      (blau W (mem_powersetCard.mp hW).1 (mem_powersetCard.mp hW).2)
  change ∑ W ∈ K, (e W * e W + 25) ≤
    ∑ W ∈ K, (5 * e W + 5 * m W + 10 * (if B W then 0 else e W)) at punkt
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, cK] at punkt
  have s1 : ∑ W ∈ K, e W = 455 * E.card := by
    rw [Nat.mul_comm, ← sum_const_nat (m := 455) (s := E) (f := fun Q => (K.filter (Q ⊆ ·)).card)]
    · exact count_swap K E fun W Q => Q ⊆ W
    · intro Q hQ
      obtain ⟨a, b, _⟩ := kE hQ
      change (band Q Z 5).card = _
      rw [card_band a (by omega), cZ, b]; rfl
  have s2 : ∑ W ∈ K, m W ≤ 455 * E.card := by
    have t : ∑ W ∈ K, m W = ∑ T ∈ Unblau B Z 3, 91 * e T := by
      simp only [m, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun T hT => ?_
      obtain ⟨⟨a, b⟩, _⟩ := mem_unblau.mp hT
      rw [← sum_filter, sum_const, smul_eq_mul]
      change (band T Z 5).card * _ = _
      rw [card_band a (by omega), cZ, b]; rfl
    have u : ∑ T ∈ Unblau B Z 3, e T ≤ E.card * 5 := by
      have := count_swap (Unblau B Z 3) E fun T Q => Q ⊆ T
      change ∑ T ∈ Unblau B Z 3, e T = _ at this
      rw [this]
      exact sum_le_card_nsmul _ _ _ fun Q hQ => drei Q (kE hQ).1 (kE hQ).2.1 (kE hQ).2.2
    rw [t, ← mul_sum]
    omega
  have s3 : ∑ W ∈ K, (if B W then 0 else e W) ≤ 5 * E.card := by
    have t : ∑ W ∈ K, (if B W then 0 else e W) = ∑ W ∈ Unblau B Z 5, e W := by
      rw [Unblau, sum_filter]
      exact sum_congr rfl fun W _ => by by_cases h : B W <;> simp [h]
    have := count_swap (Unblau B Z 5) E fun T Q => Q ⊆ T
    change ∑ T ∈ Unblau B Z 5, e T = _ at this
    rw [t, this, Nat.mul_comm]
    exact sum_le_card_nsmul _ _ _ fun Q hQ => fuenf Q (kE hQ).1 (kE hQ).2.1 (kE hQ).2.2
  let g := fun v : Fin d => (E.filter (v ∈ ·)).card
  have grad : ∑ v ∈ Z, g v = 2 * E.card := by
    have := count_swap Z E fun v Q => v ∈ Q
    change ∑ v ∈ Z, g v = _ at this
    rw [this, Nat.mul_comm]
    refine sum_const_nat fun Q hQ => ?_
    rw [filter_mem_eq_inter, inter_eq_right.mpr (kE hQ).1, (kE hQ).2.1]
  have quad (A : Finset (Finset (Fin d))) (q : Finset (Fin d) → Prop) [DecidablePred q] :
      (A.filter q).card * (A.filter q).card =
        ((A ×ˢ A).filter fun p => q p.1 ∧ q p.2).card := by
    rw [← card_product, filter_product]
  have schnitt : ∑ p ∈ E ×ˢ E, (p.1 ∩ p.2).card = ∑ v ∈ Z, g v * g v := by
    have := count_swap Z (E ×ˢ E) fun v p => v ∈ p.1 ∧ v ∈ p.2
    rw [sum_congr rfl fun v _ => quad E (v ∈ ·), this]
    refine sum_congr rfl fun p hp => congrArg card ?_
    have a := (kE (mem_product.mp hp).1).1
    ext v
    simp only [mem_inter, mem_filter]
    exact ⟨fun h => ⟨a h.1, h⟩, fun h => h.2⟩
  have diag : ∑ p ∈ E ×ˢ E, (if p.1 = p.2 then 286 else 0) = 286 * E.card := by
    rw [sum_product, Nat.mul_comm]
    refine sum_const_nat fun Q hQ => ?_
    simp [hQ]
  have s4 : ∑ W ∈ K, e W * e W =
      13 * (E.card * E.card) + 78 * ∑ v ∈ Z, g v * g v + 286 * E.card := by
    have := count_swap K (E ×ˢ E) fun W p => p.1 ⊆ W ∧ p.2 ⊆ W
    rw [sum_congr rfl fun W _ => quad E (· ⊆ W), this,
      sum_congr rfl fun p hp => paare cZ (kE (mem_product.mp hp).1).1 (kE (mem_product.mp hp).2).1
        (kE (mem_product.mp hp).1).2.1 (kE (mem_product.mp hp).2).2.1,
      sum_add_distrib, sum_add_distrib, diag, ← mul_sum, schnitt, sum_const, card_product,
      smul_eq_mul, Nat.mul_comm _ 13]
  have cauchy : (2 * E.card) ^ 2 ≤ 17 * ∑ v ∈ Z, g v * g v := by
    have := sq_sum_le_card_mul_sum_sq (s := Z) (f := g)
    rw [grad, cZ] at this
    simpa only [sq, Nat.cast_id] using this
  rw [s4, s1] at punkt
  generalize ∑ v ∈ Z, g v * g v = D at *
  generalize E.card = s at *
  zify at punkt cauchy s2 s3
  nlinarith [sq_nonneg ((s : ℤ) - 69)]

end

/-- **Graph obstruction for a system**, read in the dual order: a dual set is `x ⊆ Z` with colour
`c xᶜ`.  `β` is blue.  The dual bottom is a blue hit or `β` is an upper anchor.  Every dual
four-set in `Z` contains a nonblue pair.  The colour of such a pair is a lower anchor or it occurs
on some dual superset of `Z`.  Every dual triple or five-set above such a pair is blue or has the
colour of the pair.  The number of colours plays no role. -/
theorem Auf.graph17 {D : Finset (Fin d) → Prop} {c : Finset (Fin d) → Fin k}
    {P L H : Finset (Fin k)} (h : Auf D c P L H) {Z : Finset (Fin d)} (cZ : Z.card = 17)
    (dom : ∀ x ⊆ Z, x ≠ ∅ → x.card ≤ 5 → D xᶜ) (β : Fin k)
    (boden : β ∈ H ∨ D univ ∧ c univ = β)
    (vier : ∀ S ⊆ Z, S.card = 4 → ∃ Q ⊆ S, Q.card = 2 ∧ c Qᶜ ≠ β)
    (ende : ∀ Q ⊆ Z, Q.card = 2 → c Qᶜ ≠ β →
      c Qᶜ ∈ L ∨ ∃ R, D R ∧ Z ⊆ Rᶜ ∧ c R = c Qᶜ)
    (zwei : ∀ Q T, Q ⊆ T → T ⊆ Z → Q.card = 2 → T.card = 3 ∨ T.card = 5 → c Qᶜ ≠ β →
      c Tᶜ = β ∨ c Tᶜ = c Qᶜ) : False := by
  have ne0 {x : Finset (Fin d)} {r : ℕ} (e : x.card = r) (r0 : 0 < r) : x ≠ ∅ := fun h => by
    rw [h, card_empty] at e; omega
  -- six dual sets give six sets of the original order
  have um {t : Fin k} {F : Finset (Finset (Fin d))} {R : Finset (Fin d) → Prop} (big : 5 < F.card)
      (hF : ∀ x ∈ F, c xᶜ = t ∧ R xᶜ) (anti : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin d)))) :
      Sechs c t R := by
    obtain ⟨G, GF, cG⟩ := exists_subset_card_eq (show 6 ≤ F.card from big)
    have s : Sechs (Kern.dual c) t fun x => R xᶜ :=
      ⟨G, cG, fun x hx => hF x (GF hx), anti.subset (coe_subset.mpr GF)⟩
    exact s.dual.mono fun x hx => by simpa using hx
  have grenze (r : ℕ) (hr : r = 3 ∨ r = 5) (Q) (QZ : Q ⊆ Z) (cQ : Q.card = 2) (nQ : c Qᶜ ≠ β) :
      ((Unblau (fun x => c xᶜ = β) Z r).filter (Q ⊆ ·)).card ≤ 5 := by
    by_contra! big
    have inf (x) (hx : x ∈ (Unblau (fun x => c xᶜ = β) Z r).filter (Q ⊆ ·)) :
        c xᶜ = c Qᶜ ∧ D xᶜ ∧ xᶜ ⊂ Qᶜ ∧ x ⊆ Z ∧ x.card = r := by
      obtain ⟨a, Qx⟩ := mem_filter.mp hx
      obtain ⟨⟨xZ, cx⟩, nx⟩ := mem_unblau.mp a
      refine ⟨(zwei Q x Qx xZ cQ (by omega) nQ).resolve_left nx,
        dom x xZ (ne0 cx (by omega)) (by omega), compl_ssubset_compl.mpr ?_, xZ, cx⟩
      exact Finset.ssubset_iff_subset_ne.mpr ⟨Qx, fun e => by rw [e] at cQ; omega⟩
    have anti : IsAntichain (· ⊆ ·) (((Unblau (fun x => c xᶜ = β) Z r).filter (Q ⊆ ·) :
        Finset (Finset (Fin d))) : Set (Finset (Fin d))) := fun x hx y hy ne s =>
      ne (eq_of_subset_of_card_le s (by rw [(inf x hx).2.2.2.2, (inf y hy).2.2.2.2]))
    have DQ := dom Q QZ (ne0 cQ (by omega)) (by omega)
    rcases ende Q QZ cQ nQ with l | ⟨R, DR, ZR, cR⟩
    · exact h.unten _ DQ l (um big (fun x hx => ⟨(inf x hx).1, (inf x hx).2.1, (inf x hx).2.2.1⟩) anti)
    · refine h.frei R _ DR DQ cR ?_
      rw [cR]
      refine um big (fun x hx => ⟨(inf x hx).1, (inf x hx).2.1, ?_, (inf x hx).2.2.1⟩) anti
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun e => ?_⟩
      · rw [← compl_compl R]; exact compl_subset_compl.mpr ((inf x hx).2.2.2.1.trans ZR)
      · have := card_le_card ZR
        rw [e, compl_compl, cZ, (inf x hx).2.2.2.2] at this
        omega
  refine Kern.graph17 (B := fun x => c xᶜ = β) cZ vier (grenze 3 (by omega)) (grenze 5 (by omega)) ?_
  intro W WZ cW bW F hF anti
  by_contra! big
  have DW := dom W WZ (ne0 cW (by omega)) (by omega)
  have inf (x) (hx : x ∈ F) : c xᶜ = β ∧ D xᶜ ∧ Wᶜ ⊂ xᶜ ∧ xᶜ ⊂ univ := by
    obtain ⟨a, b, s⟩ := hF x hx
    refine ⟨a, dom x (s.subset.trans WZ) b (cW ▸ card_le_card s.subset), compl_ssubset_compl.mpr s,
      ssubset_univ_iff.mpr fun e => b ?_⟩
    rw [← compl_compl x, e, compl_univ]
  rcases boden with m | ⟨Du, cu⟩
  · refine h.oben _ DW (bW ▸ m) ?_
    rw [bW]
    exact um big (fun x hx => ⟨(inf x hx).1, (inf x hx).2.1, (inf x hx).2.2.1⟩) anti
  · refine h.frei _ _ DW Du (bW.trans cu.symm) ?_
    rw [bW]
    exact um big (fun x hx => ⟨(inf x hx).1, (inf x hx).2.1, (inf x hx).2.2⟩) anti

end Kern
