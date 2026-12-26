/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Kette

/-! Weighted cost of one colour, given by the family `M` of its hits.  The marks on a
chain are the hits, the bottom if `lo` and the top if `hi`.  A mark at an end need not
be an actual hit; the width condition `Schmal` is all that is used. -/

open Finset
namespace Kern
variable {d : ℕ}

/-- Binomial coefficient in a form the kernel evaluates quickly. -/
def binom (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => binom n i * (n-i) / (i+1)

theorem binom_eq (n i : ℕ) : binom n i = n.choose i := by
  induction i with
  | zero => simp [binom]
  | succ i ih =>
    rw [binom, ih, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (by omega)]

/-- `u * v * min 1 (5 / C(m,r))`, rounded up. -/
def satz (u v m r : ℕ) : ℕ :=
  let q := binom m r
  (u * v * min 5 q + q - 1) / q

/-- `u * F(i,j)`, every summand rounded up. -/
def preis (u : ℕ) (w : ℕ → ℕ) (i j : ℕ) : ℕ :=
  ((List.range (j-i+1)).map fun r => satz u (w (i+r)) (j-i) r).sum

private theorem summe_range (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

def groesstes (l : List ℕ) (f : ℕ → ℕ) : ℕ := l.foldr (fun i m => max (f i) m) 0

theorem le_groesstes {l : List ℕ} {f : ℕ → ℕ} {i : ℕ} (h : i ∈ l) : f i ≤ groesstes l f := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    change f i ≤ max (f a) (groesstes l f)
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

/-- Largest price over first marks in `A` and last marks in `B`. -/
def hoechst (u : ℕ) (w : ℕ → ℕ) (A B : List ℕ) : ℕ :=
  groesstes A fun i => groesstes B fun j => if i ≤ j then preis u w i j else 0

theorem preis_le {u : ℕ} {w : ℕ → ℕ} {A B : List ℕ} {i j : ℕ} (hi : i ∈ A) (hj : j ∈ B)
    (h : i ≤ j) : preis u w i j ≤ hoechst u w A B := by
  have a := le_groesstes (f := fun j => if i ≤ j then preis u w i j else 0) hj
  simp only [h, ite_true] at a
  exact a.trans (le_groesstes (f := fun i => groesstes B fun j =>
    if i ≤ j then preis u w i j else 0) hi)

theorem satz_spec (u v : ℕ) {m r f n : ℕ} (hr : r ≤ m) (hf : f ≤ n)
    (h : m.choose r * f ≤ 5 * n) : u * (v * f) ≤ satz u v m r * n := by
  have hp := Nat.choose_pos hr
  simp only [satz, binom_eq]
  set q := m.choose r
  have cover : u * v * min 5 q ≤ q * ((u * v * min 5 q + q - 1) / q) := by
    have := Nat.lt_mul_div_succ (u * v * min 5 q + q - 1) hp
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  have small : q * f ≤ min 5 q * n := by
    rcases le_total 5 q with a | a
    · rwa [min_eq_left a]
    · rw [min_eq_right a]; exact Nat.mul_le_mul_left _ hf
  apply Nat.le_of_mul_le_mul_left _ hp
  calc q * (u * (v * f)) = u * v * (q * f) := by ring
    _ ≤ u * v * (min 5 q * n) := Nat.mul_le_mul_left _ small
    _ = u * v * min 5 q * n := by ring
    _ ≤ q * ((u * v * min 5 q + q - 1) / q) * n := Nat.mul_le_mul_right _ cover
    _ = _ := Nat.mul_assoc _ _ _

/-- At most five hits on each rank strictly between two marks. -/
def Schmal (M : Finset (Finset (Fin d))) (lo hi : Bool) : Prop :=
  ∀ a b : Finset (Fin d), a ⊆ b → (a ∈ M ∨ (a = ∅ ∧ lo = true)) →
    (b ∈ M ∨ (b = univ ∧ hi = true)) → ∀ k, a.card < k → k < b.card →
    ((band a b k).filter (· ∈ M)).card ≤ 5

/-- Chain weight on the hits in `M`, summed over all orders. -/
def masse (M : Finset (Finset (Fin d))) (w : ℕ → ℕ) : ℕ :=
  ∑ k ∈ range (d+1), w k * freq univ M k

section
variable (M : Finset (Finset (Fin d))) (lo hi : Bool)

private def seen (x : Finset (Fin d)) : Prop :=
  x ∈ M ∨ (x = ∅ ∧ lo = true) ∨ (x = univ ∧ hi = true)

private instance : DecidablePred (seen M lo hi) := fun x => by unfold seen; infer_instance

private def marks (p : Equiv.Perm (Fin d)) : Finset ℕ :=
  (range (d+1)).filter (fun k => seen M lo hi (cut p k))

-- The sentinel is outside the index set, so orders without marks are omitted.
private def ends (p : Equiv.Perm (Fin d)) : ℕ × ℕ :=
  let s := marks M lo hi p
  if h : s.Nonempty then (s.min' h, s.max' h) else (d+1, d+1)

private def indices (d : ℕ) : Finset (ℕ × ℕ) := range (d+1) ×ˢ range (d+1)

private def block (z : ℕ × ℕ) : Finset (Equiv.Perm (Fin d)) :=
  univ.filter (fun p => ends M lo hi p = z)

variable {M lo hi}

private theorem mem_block {p : Equiv.Perm (Fin d)} {z : ℕ × ℕ} (hz : z ∈ indices d) :
    p ∈ block M lo hi z ↔ seen M lo hi (cut p z.1) ∧ seen M lo hi (cut p z.2) ∧
      ∀ k < d+1, seen M lo hi (cut p k) → z.1 ≤ k ∧ k ≤ z.2 := by
  obtain ⟨hi', hj⟩ := mem_product.mp hz
  rw [block, mem_filter, and_iff_right (mem_univ p)]
  simp only [ends]
  by_cases hn : (marks M lo hi p).Nonempty
  · rw [dite_eq_left hn, Prod.ext_iff, min'_eq_iff, max'_eq_iff]
    simp only [marks, mem_filter, mem_range, mem_range.mp hi', mem_range.mp hj, true_and, and_imp]
    constructor
    · rintro ⟨⟨h1, hlo⟩, h2, hhi⟩
      exact ⟨h1, h2, fun k hk e => ⟨hlo k hk e, hhi k hk e⟩⟩
    · rintro ⟨h1, h2, h⟩
      exact ⟨⟨h1, fun k hk e => (h k hk e).1⟩, h2, fun k hk e => (h k hk e).2⟩
  · rw [dite_eq_right hn]
    constructor
    · intro he
      have he' : d+1 = z.1 := congrArg Prod.fst he
      have := mem_range.mp hi'
      omega
    · intro he
      exact (hn ⟨z.1, mem_filter.mpr ⟨hi', he.1⟩⟩).elim

private theorem stable_block {z : ℕ × ℕ} (hz : z ∈ indices d) :
    Stable (block M lo hi z) z.1 z.2 := by
  intro p hp q h
  obtain ⟨h1, h2, hall⟩ := (mem_block hz).mp hp
  refine (mem_block hz).mpr ⟨?_, ?_, ?_⟩
  · rwa [← h z.1 (Or.inl le_rfl)]
  · rwa [← h z.2 (Or.inr le_rfl)]
  · intro k hk he
    by_cases hmid : z.1 ≤ k ∧ k ≤ z.2
    · exact hmid
    · apply hall k hk
      rwa [h k (by omega)]

private theorem split_freq {k : ℕ} (hk : k ∈ range (d+1)) :
    freq univ M k = ∑ z ∈ indices d, freq (block M lo hi z) M k := by
  unfold freq block
  rw [card_eq_sum_card_fiberwise (f := ends M lo hi) (t := indices d) (by
    intro p hp
    have hn : (marks M lo hi p).Nonempty :=
      ⟨k, mem_filter.mpr ⟨hk, Or.inl (mem_filter.mp hp).2⟩⟩
    change ends M lo hi p ∈ indices d
    simp only [ends, dite_eq_left hn]
    exact mem_product.mpr ⟨(mem_filter.mp (min'_mem _ hn)).1, (mem_filter.mp (max'_mem _ hn)).1⟩)]
  exact sum_congr rfl fun z _ => congrArg card (filter_comm _ _ _)

-- Only the ranks i,...,j contribute.
private theorem shift_sum {i j : ℕ} (hij : i ≤ j) (hj : j ≤ d) (f : ℕ → ℕ)
    (hz : ∀ k ∈ range (d+1), ¬ (i ≤ k ∧ k ≤ j) → f k = 0) :
    (∑ k ∈ range (d+1), f k) = ∑ r ∈ range (j - i + 1), f (i + r) := by
  have sub : (range (j - i + 1)).image (i + ·) ⊆ range (d+1) := by
    intro k hk
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hk
    have := mem_range.mp hr
    exact mem_range.mpr (by omega)
  rw [← sum_subset sub, sum_image (fun _ _ _ _ he => Nat.add_left_cancel he)]
  intro k hk hnot
  apply hz k hk
  intro hb
  exact hnot (mem_image.mpr ⟨k - i, mem_range.mpr (by omega), by omega⟩)

private theorem unit_rate (hc : Schmal M lo hi) {z : ℕ × ℕ} (hz : z ∈ indices d) (hj : z.2 ≤ d)
    {k : ℕ} (low : z.1 ≤ k) (up : k ≤ z.2) :
    (z.2-z.1).choose (k-z.1) * freq (block M lo hi z) M k ≤ 5 * (block M lo hi z).card := by
  have triv : freq (block M lo hi z) M k ≤ 5 * (block M lo hi z).card :=
    (card_filter_le _ _).trans (Nat.le_mul_of_pos_left _ (by decide))
  by_cases e1 : z.1 = k
  · rwa [show k-z.1 = 0 by omega, Nat.choose_zero_right, one_mul]
  by_cases e2 : k = z.2
  · rwa [e2, Nat.choose_self, one_mul, ← e2]
  rw [band_count M hj low up (stable_block hz)]
  refine le_trans (sum_le_sum ?_) ((sum_const_nat (s := block M lo hi z) (m := 5)
    (fun _ _ => rfl)).le.trans (Nat.mul_comm _ _).le)
  intro p hp
  obtain ⟨hl,hu,_⟩ := (mem_block hz).mp hp
  have s1 := cut_size p z.1 (by omega)
  have s2 := cut_size p z.2 hj
  apply hc _ _ (cut_mono p (low.trans up)) _ _ k (by omega) (by omega)
  · rcases hl with hit | l | h
    · exact .inl hit
    · exact .inr l
    · rw [h.1,card_univ,Fintype.card_fin] at s1
      omega
  · rcases hu with hit | l | h
    · exact .inl hit
    · rw [l.1,card_empty] at s2
      omega
    · exact .inr h

private theorem block_bound (u : ℕ) (w : ℕ → ℕ) {A B : List ℕ} (hc : Schmal M lo hi)
    (l1 : lo = true → 0 ∈ A) (l2 : lo = false → ∀ x ∈ M, x.card ∈ A)
    (h1 : hi = true → d ∈ B) (h2 : hi = false → ∀ x ∈ M, x.card ∈ B)
    {z : ℕ × ℕ} (hz : z ∈ indices d) :
    u * (∑ k ∈ range (d+1), w k * freq (block M lo hi z) M k) ≤
       hoechst u w A B * (block M lo hi z).card := by
  by_cases hn : (block M lo hi z).Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp hn]
    simp [freq]
  obtain ⟨p,hp⟩ := hn
  obtain ⟨hi',hj⟩ := mem_product.mp hz
  have up : z.2 ≤ d := Nat.le_of_lt_succ (mem_range.mp hj)
  obtain ⟨he,hf,hall⟩ := (mem_block hz).mp hp
  have ij := (hall z.1 (mem_range.mp hi') he).2
  have low : lo = true → z.1 = 0 := fun ht =>
    Nat.eq_zero_of_le_zero (hall 0 (by omega) (.inr (.inl ⟨cut_zero p,ht⟩))).1
  have high : hi = true → z.2 = d := fun ht => by
    have := (hall d (by omega) (.inr (.inr ⟨cut_top p,ht⟩))).2
    omega
  -- A pseudo-mark at the other end forces that end to be the mark as well.
  have s1 := cut_size p z.1 (by omega)
  have s2 := cut_size p z.2 up
  by_cases none : ∀ k ∈ range (d+1), freq (block M lo hi z) M k = 0
  · rw [sum_eq_zero (fun k hk => by rw [none k hk, mul_zero])]
    simp
  push Not at none
  obtain ⟨k0,hk0,fk⟩ := none
  obtain ⟨q,hq⟩ := card_pos.mp (Nat.pos_of_ne_zero fk)
  obtain ⟨qb,qM⟩ := mem_filter.mp hq
  obtain ⟨qe,qf,qall⟩ := (mem_block hz).mp qb
  have inA : z.1 ∈ A := by
    cases hl : lo with
    | true => rw [low hl]; exact l1 hl
    | false =>
      have key := l2 hl
      rcases he with a | a | a
      · rw [← s1]; exact key _ a
      · simp [hl] at a
      · have e := qall k0 (mem_range.mp hk0) (.inl qM)
        have : z.1 = d := by rw [← s1, a.1, card_univ, Fintype.card_fin]
        have k0d := mem_range.mp hk0
        have : k0 = z.1 := by omega
        rw [this] at qM
        have := key _ qM
        rwa [cut_size q z.1 (by omega)] at this
  have inB : z.2 ∈ B := by
    cases hl : hi with
    | true => rw [high hl]; exact h1 hl
    | false =>
      have key := h2 hl
      rcases hf with a | a | a
      · rw [← s2]; exact key _ a
      · have e := qall k0 (mem_range.mp hk0) (.inl qM)
        have : z.2 = 0 := by rw [← s2, a.1, card_empty]
        have : k0 = z.2 := by omega
        rw [this] at qM
        have := key _ qM
        rwa [cut_size q z.2 (by omega)] at this
      · simp [hl] at a
  rw [shift_sum ij up _ (by
    intro k hk hout
    have hf : freq (block M lo hi z) M k = 0 := by
      apply card_eq_zero.mpr
      apply filter_eq_empty_iff.mpr
      intro q hq e
      exact hout (((mem_block hz).mp hq).2.2 k (mem_range.mp hk) (.inl e))
    rw [hf,mul_zero]), mul_sum]
  refine le_trans ?_ (Nat.mul_le_mul_right _ (preis_le inA inB ij))
  have pr : preis u w z.1 z.2 =
      ∑ r ∈ range (z.2-z.1+1), satz u (w (z.1+r)) (z.2-z.1) r := by
    exact summe_range _ _
  rw [pr, sum_mul]
  refine sum_le_sum ?_
  intro r hr
  have hr' : r ≤ z.2 - z.1 := Nat.le_of_lt_succ (mem_range.mp hr)
  have rate := unit_rate hc hz up (Nat.le_add_right z.1 r) (by omega)
  rw [Nat.add_sub_cancel_left] at rate
  exact satz_spec u _ hr' (card_filter_le _ _) rate

/-- **Cost of one colour.**  `A` contains every possible first mark, `B` every last one. -/
theorem masse_le (u : ℕ) (w : ℕ → ℕ) {A B : List ℕ} (hc : Schmal M lo hi)
    (l1 : lo = true → 0 ∈ A) (l2 : lo = false → ∀ x ∈ M, x.card ∈ A)
    (h1 : hi = true → d ∈ B) (h2 : hi = false → ∀ x ∈ M, x.card ∈ B) :
    u * masse M w ≤ hoechst u w A B * (univ : Finset (Equiv.Perm (Fin d))).card := by
  have count : (∑ z ∈ indices d, (block M lo hi z).card) ≤
      (univ : Finset (Equiv.Perm (Fin d))).card := by
    unfold block
    rw [sum_card_fiberwise_eq_card_filter]
    exact card_filter_le _ _
  have split : masse M w =
      ∑ z ∈ indices d, ∑ k ∈ range (d+1), w k * freq (block M lo hi z) M k := by
    unfold masse
    rw [sum_comm]
    exact sum_congr rfl fun k hk => by rw [split_freq (lo := lo) (hi := hi) hk, mul_sum]
  rw [split, mul_sum]
  refine le_trans ?_ (Nat.mul_le_mul_left _ count)
  rw [mul_sum]
  exact sum_le_sum fun z hz => block_bound u w hc l1 l2 h1 h2 hz

end

theorem masse_union_le (M N : Finset (Finset (Fin d))) (w : ℕ → ℕ) :
    masse (M ∪ N) w ≤ masse M w + masse N w := by
  unfold masse
  rw [← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [← Nat.mul_add]
  refine Nat.mul_le_mul_left _ ?_
  unfold freq
  refine le_trans (card_le_card fun p hp => ?_) (card_union_le _ _)
  obtain ⟨a, b⟩ := mem_filter.mp hp
  rcases mem_union.mp b with b | b
  · exact mem_union_left _ (mem_filter.mpr ⟨a, b⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨a, b⟩)

/-- **Direct payment.**  A family of at most `m` sets, all on rank `q`. -/
theorem masse_einzeln (u : ℕ) (w : ℕ → ℕ) {M : Finset (Finset (Fin d))} {q m v : ℕ} (hq : q ≤ d)
    (rang : ∀ x ∈ M, x.card = q) (few : M.card ≤ m) (small : u * (w q * m) ≤ v * d.choose q) :
    u * masse M w ≤ v * (univ : Finset (Equiv.Perm (Fin d))).card := by
  have e : masse M w = w q * freq univ M q := by
    unfold masse
    refine sum_eq_single_of_mem q (mem_range.mpr (by omega)) fun k hk ne => ?_
    have : freq univ M k = 0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr fun p _ hit => ne (by
      rw [← rang _ hit, cut_size p k (by have := mem_range.mp hk; omega)]))
    rw [this, mul_zero]
  have un := uniform M hq
  rw [filter_true_of_mem rang] at un
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.choose_pos hq)
  set N := (univ : Finset (Equiv.Perm (Fin d))).card
  calc d.choose q * (u * masse M w) = u * w q * (d.choose q * freq univ M q) := by rw [e]; ring
    _ = u * w q * (M.card * N) := by rw [un]
    _ ≤ u * w q * (m * N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ few)
    _ = u * (w q * m) * N := by ring
    _ ≤ v * d.choose q * N := Nat.mul_le_mul_right _ small
    _ = _ := by ring

end Kern
