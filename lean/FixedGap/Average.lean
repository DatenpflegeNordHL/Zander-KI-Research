/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import FixedGap.Extremal
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Section 3 of the article: few colors on average on one level.
The random order becomes a sum over all permutations, and conditioning becomes reordering
(`umordnen`). -/

open Finset Reduction Stack
namespace Abstand
open scoped Classical
variable {r k : ℕ}

theorem mem_pos {l : ℕ} {x : Fin r} : x ∈ pos r l ↔ x.val < l := by simp [pos]

theorem card_pos_eq {l : ℕ} (h : l ≤ r) : (pos r l).card = l := by
  rw [pos, Fin.card_filter_val_lt]
  exact min_eq_right h

theorem card_bild (σ : Equiv.Perm (Fin r)) (E : Cube r) : (bild σ E).card = E.card :=
  card_map _

theorem bild_mul (σ τ : Equiv.Perm (Fin r)) (E : Cube r) :
    bild (σ * τ) E = bild σ (bild τ E) := by
  simp only [bild, map_map]
  rfl

theorem bild_mono (σ : Equiv.Perm (Fin r)) {E F : Cube r} (h : E ⊆ F) : bild σ E ⊆ bild σ F :=
  map_subset_map.mpr h

theorem pos_mono {l m : ℕ} (h : l ≤ m) : pos r l ⊆ pos r m := fun _ hx =>
  mem_pos.mpr ((mem_pos.mp hx).trans_le h)

/-- A permutation fixing all positions from l on preserves every initial segment of length m ≥ l. -/
theorem bild_fest {l m : ℕ} (lm : l ≤ m) (τ : Equiv.Perm (Fin r))
    (fest : ∀ x : Fin r, l ≤ x.val → τ x = x) : bild τ (pos r m) = pos r m := by
  refine eq_of_subset_of_card_le ?_ (card_bild _ _).ge
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
  rw [mem_pos] at hx ⊢
  by_contra h
  have e : τ (τ x) = τ x := fest (τ x) (lm.trans (not_lt.mp h))
  have e : τ x = x := τ.injective e
  exact h (by simpa [e] using hx)

/-- For E ⊆ [l], a permutation that maps [i] to E and changes nothing from l on. -/
theorem waehle {i l : ℕ} (il : i ≤ l) (lr : l ≤ r) {E : Cube r} (sub : E ⊆ pos r l)
    (card : E.card = i) : ∃ τ : Equiv.Perm (Fin r),
      (∀ x : Fin r, l ≤ x.val → τ x = x) ∧ bild τ (pos r i) = E := by
  let e : ↥(pos r i) ≃ ↥E := equivOfCardEq (by rw [card, card_pos_eq (il.trans lr)])
  let f : Fin r → Fin r := fun x => if h : x ∈ pos r i then (e ⟨x, h⟩).val else x
  have fin (x) (h : x ∈ pos r i) : f x = (e ⟨x, h⟩).val := dite_eq_left h
  have fout (x) (h : x ∉ pos r i) : f x = x := dite_eq_right h
  have inE (x) (h : x ∈ pos r i) : f x ∈ E := by rw [fin x h]; exact (e _).property
  have inj : Set.InjOn f (pos r i ∪ (pos r l)ᶜ : Cube r) := by
    intro x hx y hy xy
    have out (z) (hz : z ∈ (pos r i ∪ (pos r l)ᶜ : Cube r)) (h : z ∉ pos r i) : z ∉ E := by
      intro hE
      rcases mem_union.mp hz with h' | h'
      · exact h h'
      · exact mem_compl.mp h' (sub hE)
    by_cases a : x ∈ pos r i <;> by_cases b : y ∈ pos r i
    · rw [fin x a, fin y b] at xy
      simpa using e.injective (Subtype.ext xy)
    · exact absurd (by rw [← fout y b, ← xy]; exact inE x a) (out y hy b)
    · exact absurd (by rw [← fout x a, xy]; exact inE y b) (out x hx a)
    · rwa [fout x a, fout y b] at xy
  obtain ⟨g, hg⟩ := exists_equiv_extend_of_card_eq (t := (univ : Finset (Fin r)))
    (by simp) (subset_univ ((pos r i ∪ (pos r l)ᶜ).image f)) inj
  let τ : Equiv.Perm (Fin r) := g.trans (Equiv.subtypeUnivEquiv (by simp))
  have ht (x) (h : x ∈ (pos r i ∪ (pos r l)ᶜ : Cube r)) : τ x = f x := hg x h
  refine ⟨τ, fun x hx => ?_, ?_⟩
  · have a : x ∉ pos r l := by simpa [mem_pos] using hx
    rw [ht x (mem_union_right _ (mem_compl.mpr a)), fout x (fun h => a (pos_mono il h))]
  · refine eq_of_subset_of_card_le ?_ (by rw [card_bild, card, card_pos_eq (il.trans lr)])
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
    change τ x ∈ E
    rw [ht x (mem_union_left _ hx)]
    exact inE x hx

/-- The color b occurs on or above X. -/
def Lebt (c : Cube r → Fin k) (b : Fin k) (X : Cube r) : Prop := ∃ y, X ⊆ y ∧ c y = b

/-- Number of i-subsets of X with color b. -/
noncomputable def treffer (c : Cube r → Fin k) (i : ℕ) (b : Fin k) (X : Cube r) : ℕ :=
  ((X.powersetCard i).filter fun x => c x = b).card

theorem treffer_bild (c : Cube r → Fin k) (i : ℕ) (b : Fin k) (σ : Equiv.Perm (Fin r))
    (X : Cube r) : treffer c i b (bild σ X) =
      ∑ E ∈ X.powersetCard i, if c (bild σ E) = b then 1 else 0 := by
  rw [treffer, bild, powersetCard_map, filter_map, card_map, card_filter]
  rfl

/-- Double counting: the hits in the first l points, summed over the orders with P, are
C(l, i) times the number of orders with P in which the first i points have color b. -/
theorem zaehlen (c : Cube r → Fin k) (b : Fin k) {i l : ℕ} (il : i ≤ l) (lr : l ≤ r)
    (P : Equiv.Perm (Fin r) → Prop) [DecidablePred P]
    (inv : ∀ σ τ, (∀ x : Fin r, l ≤ x.val → τ x = x) → (P (σ * τ) ↔ P σ)) :
    ∑ σ, (if P σ then treffer c i b (bild σ (pos r l)) else 0) =
      l.choose i * ∑ σ, if P σ ∧ c (bild σ (pos r i)) = b then 1 else 0 := by
  have ex (E : Cube r) : ∃ τ : Equiv.Perm (Fin r), E ∈ (pos r l).powersetCard i →
      (∀ x : Fin r, l ≤ x.val → τ x = x) ∧ bild τ (pos r i) = E := by
    by_cases h : E ∈ (pos r l).powersetCard i
    · obtain ⟨τ, hτ⟩ := waehle il lr (mem_powersetCard.mp h).1 (mem_powersetCard.mp h).2
      exact ⟨τ, fun _ => hτ⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose τ hτ using ex
  have key := umordnen ((pos r l).powersetCard i) τ
    (fun σ => if P σ ∧ c (bild σ (pos r i)) = b then 1 else 0)
  rw [card_powersetCard, card_pos_eq lr, smul_eq_mul] at key
  rw [← key]
  refine sum_congr rfl fun σ _ => ?_
  rw [treffer_bild]
  by_cases p : P σ
  · rw [ite_eq_left p]
    refine sum_congr rfl fun E hE => ?_
    rw [bild_mul, (hτ E hE).2]
    simp [(inv σ (τ E) (hτ E hE).1).mpr p]
  · rw [ite_eq_right p]
    refine (sum_eq_zero fun E hE => ?_).symm
    exact ite_eq_right fun h => p ((inv σ (τ E) (hτ E hE).1).mp h.1)

/-- An anchor that is still alive has at most five hits of equal rank. -/
theorem hoechstens_fuenf {c : Cube r → Fin k} {b : Fin k} (nf : ¬ ForkAt c b) {X : Cube r}
    (h : Lebt c b X) (i : ℕ) : treffer c i b X ≤ 5 := by
  by_contra n
  obtain ⟨y, hy, e⟩ := h
  have s : Sechs c X b := ⟨i, by unfold treffer at n; omega⟩
  exact nf (gabel (s.mono hy) e)

/-- Number of orders in which the first i points have color b and b still occurs on or above
the first l points. -/
noncomputable def hz (c : Cube r → Fin k) (i : ℕ) (b : Fin k) (l : ℕ) : ℕ :=
  ∑ σ : Equiv.Perm (Fin r),
    if Lebt c b (bild σ (pos r l)) ∧ c (bild σ (pos r i)) = b then 1 else 0

/-- Number of orders in which b does not occur on or above the first l points. -/
noncomputable def tot (c : Cube r → Fin k) (b : Fin k) (l : ℕ) : ℕ :=
  ∑ σ : Equiv.Perm (Fin r), if ¬ Lebt c b (bild σ (pos r l)) then 1 else 0

theorem Lebt.anti {c : Cube r → Fin k} {b : Fin k} {X Y : Cube r} (s : X ⊆ Y)
    (h : Lebt c b Y) : Lebt c b X := by
  obtain ⟨y, hy, e⟩ := h
  exact ⟨y, s.trans hy, e⟩

/-- One step of the chain: every lost hit is paid for by anchors that disappear. -/
theorem schritt {c : Cube r → Fin k} {b : Fin k} (nf : ¬ ForkAt c b) {i l : ℕ} (il : i ≤ l)
    (lr : l ≤ r) : l.choose i * hz c i b l + 5 * tot c b l ≤
      l.choose i * hz c i b (l+1) + 5 * tot c b (l+1) := by
  let P : Equiv.Perm (Fin r) → Prop := fun σ =>
    Lebt c b (bild σ (pos r l)) ∧ ¬ Lebt c b (bild σ (pos r (l+1)))
  have an (σ : Equiv.Perm (Fin r)) := Lebt.anti (c := c) (b := b)
    (bild_mono σ (pos_mono (r := r) (Nat.le_succ l)))
  have z := zaehlen c b il lr P (by
    intro σ τ fest
    simp only [P, bild_mul, bild_fest le_rfl τ fest, bild_fest (Nat.le_succ l) τ fest])
  have a : hz c i b l = hz c i b (l+1) +
      ∑ σ, if P σ ∧ c (bild σ (pos r i)) = b then 1 else 0 := by
    unfold hz
    rw [← sum_add_distrib]
    refine sum_congr rfl fun σ _ => ?_
    have := an σ
    by_cases h1 : Lebt c b (bild σ (pos r l)) <;>
      by_cases h2 : Lebt c b (bild σ (pos r (l+1))) <;>
      by_cases h3 : c (bild σ (pos r i)) = b <;> simp_all [P]
  have t : tot c b (l+1) = tot c b l + ∑ σ, if P σ then 1 else 0 := by
    unfold tot
    rw [← sum_add_distrib]
    refine sum_congr rfl fun σ _ => ?_
    have := an σ
    by_cases h1 : Lebt c b (bild σ (pos r l)) <;>
      by_cases h2 : Lebt c b (bild σ (pos r (l+1))) <;> simp_all [P]
  have u : ∑ σ, (if P σ then treffer c i b (bild σ (pos r l)) else 0) ≤
      5 * ∑ σ, if P σ then 1 else 0 := by
    rw [mul_sum]
    refine sum_le_sum fun σ _ => ?_
    by_cases p : P σ
    · simpa [p] using hoechstens_fuenf nf p.1 i
    · simp [p]
  rw [z] at u
  rw [a, t]
  linarith

/-- Anchors other than the color of the full set. -/
noncomputable def anker (c : Cube r → Fin k) : Finset (Fin k) :=
  (used c).filter fun b => ¬ ForkAt c b ∧ b ≠ c univ

theorem u_schritt {i l : ℕ} (lo : 2 ≤ i) (hi : i ≤ l) :
    (1 : ℚ) / l.choose i + ((l+1 : ℕ) : ℚ) / ((i-1 : ℚ) * (l+1).choose i) =
      (l : ℚ) / ((i-1 : ℚ) * l.choose i) := by
  have p := Nat.choose_pos hi
  have p' := Nat.choose_pos (by omega : i ≤ l+1)
  have il : (0 : ℚ) < (i:ℚ) - 1 := by
    have : (1 : ℚ) < i := by exact_mod_cast (show 1 < i by omega)
    linarith
  have rel : (l.choose i : ℚ) * (l+1) = ((l+1).choose i : ℚ) * ((l:ℚ)+1-i) := by
    have h := congrArg (fun x : ℕ => (x : ℚ)) (Nat.choose_mul_succ_eq l i)
    simpa only [Nat.cast_mul, Nat.cast_sub (by omega : i ≤ l+1), Nat.cast_add, Nat.cast_one]
      using h
  have q : (0 : ℚ) < l.choose i := by exact_mod_cast p
  have q' : (0 : ℚ) < (l+1).choose i := by exact_mod_cast p'
  have e : ((l:ℚ)+1) / (l+1).choose i = ((l:ℚ)+1-i) / l.choose i := by
    rw [div_eq_div_iff q'.ne' q.ne']; linarith
  push_cast
  rw [mul_comm ((i:ℚ)-1) ((l+1).choose i : ℚ), ← div_div, e]
  field_simp
  ring

/-- Summation by parts, as a backward induction from r to t. -/
theorem abel {i r : ℕ} (lo : 2 ≤ i) (F : ℚ) (hF : 0 ≤ F) (H G : ℕ → ℚ) (H0 : H r = 0)
    (Gle : ∀ l, i ≤ l → l ≤ r → G l ≤ F * l / 2)
    (st : ∀ l, i ≤ l → l < r → H l ≤ H (l+1) + 5 * (G (l+1) - G l) / l.choose i)
    (n t : ℕ) (it : i ≤ t) (tn : t + n = r) :
    H t ≤ 5 * ((F * t / 2 - G t) * (1 / t.choose i) +
      F / 2 * ((t : ℚ) / ((i-1 : ℚ) * t.choose i))) := by
  have il : (0 : ℚ) < (i:ℚ) - 1 := by
    have : (1 : ℚ) < i := by exact_mod_cast (show 1 < i by omega)
    linarith
  induction n generalizing t with
  | zero =>
    obtain rfl : t = r := by omega
    have := sub_nonneg.mpr (Gle t it le_rfl)
    rw [H0]
    positivity
  | succ n ih =>
    have h := ih (t+1) (by omega) (by omega)
    have s := st t it (by omega)
    have g := sub_nonneg.mpr (Gle (t+1) (by omega) (by omega))
    have p : (0 : ℚ) < t.choose i := by exact_mod_cast Nat.choose_pos it
    have m : (1 : ℚ) / (t+1).choose i ≤ 1 / t.choose i :=
      one_div_le_one_div_of_le p (by exact_mod_cast Nat.choose_le_choose i (Nat.le_succ t))
    have w := mul_le_mul_of_nonneg_left m g
    rw [← u_schritt lo it]
    rw [mul_div_assoc, div_eq_mul_one_div (G (t+1) - G t)] at s
    push_cast at *
    nlinarith

theorem mittel {r k : ℕ} {c : Cube r → Fin k} (E : Extremal c) : Sparsam c := by
  intro i t lo it tr
  let F : ℕ := r.factorial
  let H : ℕ → ℕ := fun l => ∑ b ∈ anker c, hz c i b l
  let G : ℕ → ℕ := fun l => ∑ b ∈ anker c, tot c b l
  have cP : (univ : Finset (Equiv.Perm (Fin r))).card = F := by
    simp [F, Fintype.card_perm]
  have ne (σ : Equiv.Perm (Fin r)) (l : ℕ) (h : i ≤ l) (lr : l ≤ r) :
      2 * CutPrice.loss c (bild σ (pos r l)) < l := by
    have hc : (bild σ (pos r l)).card = l := by rw [card_bild, card_pos_eq lr]
    have := E.strict (bild σ (pos r l)) (card_pos.mp (by omega))
    omega
  have Hr : H r = 0 := by
    refine sum_eq_zero fun b hb => sum_eq_zero fun σ _ => ite_eq_right ?_
    rintro ⟨⟨y, hy, e⟩, -⟩
    have a : bild σ (pos r r) = univ := by
      apply eq_univ_of_card; rw [card_bild, card_pos_eq le_rfl, Fintype.card_fin]
    rw [a, univ_subset_iff] at hy
    exact (mem_filter.mp hb).2.2 (by rw [← e, hy])
  have Gb (l : ℕ) (h : i ≤ l) (lr : l ≤ r) : 2 * G l ≤ F * l := by
    have : G l = ∑ σ : Equiv.Perm (Fin r),
        ((anker c).filter fun b => ¬ Lebt c b (bild σ (pos r l))).card := by
      simp only [G, tot, card_filter]
      exact sum_comm
    rw [this, mul_sum, ← cP, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun σ _ => ?_
    have sub : (anker c).filter (fun b => ¬ Lebt c b (bild σ (pos r l))) ⊆
        CutPrice.missing c (bild σ (pos r l)) := by
      intro b hb
      obtain ⟨h1, h2⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨(mem_filter.mp h1).1, h2⟩
    have := card_le_card sub
    have := ne σ l h lr
    unfold CutPrice.loss at this
    omega
  have st (l : ℕ) (h : i ≤ l) (lr : l < r) :
      l.choose i * H l + 5 * G l ≤ l.choose i * H (l+1) + 5 * G (l+1) := by
    simp only [H, G, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun b hb => schritt (mem_filter.mp hb).2.1 h lr.le
  -- computation in ℚ
  have main : t.choose i * H t ≤ 5 * t * F := by
    have a := abel (r := r) lo (F : ℚ) (by positivity) (fun l => (H l : ℚ)) (fun l => (G l : ℚ))
      (by simp [Hr])
      (fun l h lr => by
        have : (2 : ℚ) * G l ≤ F * l := by exact_mod_cast Gb l h lr
        linarith)
      (fun l h lr => by
        have p : (0 : ℚ) < l.choose i := by exact_mod_cast Nat.choose_pos h
        have : (l.choose i : ℚ) * H l + 5 * G l ≤ l.choose i * H (l+1) + 5 * G (l+1) := by
          exact_mod_cast st l h lr
        rw [← sub_le_iff_le_add', le_div_iff₀ p]
        linarith)
      (r - t) t it (by omega)
    have p : (0 : ℚ) < t.choose i := by exact_mod_cast Nat.choose_pos it
    have il : (1 : ℚ) ≤ (i:ℚ) - 1 := by
      have : (2 : ℚ) ≤ i := by exact_mod_cast lo
      linarith
    have b : (t : ℚ) / ((i-1 : ℚ) * t.choose i) ≤ t * (1 / t.choose i) := by
      rw [← div_eq_mul_one_div]
      exact div_le_div_of_nonneg_left (by positivity) p (le_mul_of_one_le_left p.le il)
    have b' := mul_le_mul_of_nonneg_left b (show (0:ℚ) ≤ F / 2 by positivity)
    have g : (0 : ℚ) ≤ G t * (1 / t.choose i) := by positivity
    have : (H t : ℚ) ≤ (5 * t * F) * (1 / t.choose i) := by
      linarith
    rw [← div_eq_mul_one_div, le_div_iff₀ p] at this
    have : (t.choose i : ℚ) * H t ≤ 5 * t * F := by linarith
    exact_mod_cast this
  -- splitting the set of colors
  have teil (σ : Equiv.Perm (Fin r)) : (farben c i (bild σ (pos r t))).card ≤ t +
      ∑ b ∈ anker c, if Lebt c b (bild σ (pos r t)) then treffer c i b (bild σ (pos r t))
        else 0 := by
    set X := bild σ (pos r t) with hX
    have sub : farben c i X ⊆ (CutPrice.missing c X ∪ CutPrice.paid c X ∪ {c univ}) ∪
        (anker c).filter (fun b => Lebt c b X ∧ 0 < treffer c i b X) := by
      intro b hb
      obtain ⟨x, hx, e⟩ := mem_image.mp hb
      have hs := (mem_powersetCard.mp hx).1
      have hu : b ∈ used c := CutPrice.memUsed.mpr ⟨x, e⟩
      by_cases f : ForkAt c b
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _
          (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, f⟩, x, hs, e⟩)))
      by_cases l : Lebt c b X
      · by_cases s : b = c univ
        · exact mem_union_left _ (mem_union_right _ (mem_singleton.mpr s))
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hu, f, s⟩, l,
            card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, e⟩⟩⟩)
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hu, l⟩)))
    have a := (card_le_card sub).trans (card_union_le _ _)
    have b := card_union_le (CutPrice.missing c X ∪ CutPrice.paid c X) {c univ}
    have d := card_union_le (CutPrice.missing c X) (CutPrice.paid c X)
    have e := ne σ t it tr.le
    rw [← hX] at e
    unfold CutPrice.loss at e
    rw [card_singleton] at b
    have g : ((anker c).filter (fun b => Lebt c b X ∧ 0 < treffer c i b X)).card ≤
        ∑ b ∈ anker c, if Lebt c b X then treffer c i b X else 0 := by
      rw [card_filter]
      refine sum_le_sum fun b _ => ?_
      by_cases l : Lebt c b X <;> by_cases s : 0 < treffer c i b X <;> simp [l, s]
      omega
    omega
  calc _ ≤ ∑ σ : Equiv.Perm (Fin r), (t + ∑ b ∈ anker c,
        if Lebt c b (bild σ (pos r t)) then treffer c i b (bild σ (pos r t)) else 0) :=
        sum_le_sum fun σ _ => teil σ
    _ = F * t + t.choose i * H t := by
        rw [sum_add_distrib, sum_const, cP, smul_eq_mul, sum_comm, mul_sum]
        congr 1
        refine sum_congr rfl fun b _ => ?_
        exact zaehlen c b it tr.le (fun σ => Lebt c b (bild σ (pos r t))) (by
          intro σ τ fest
          simp only [bild_mul, bild_fest le_rfl τ fest])
    _ ≤ 6 * t * F := by linarith

end Abstand
