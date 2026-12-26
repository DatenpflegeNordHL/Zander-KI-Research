/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Haupt

/-! Cost of a colour with a lower anchor when all its hits have a prefix of
rank `q` in a small family.  Conditional on the last hit the order below it is still uniform. -/

open Finset
namespace Kern
variable {d k : ℕ}

private def stellen (M : Finset (Finset (Fin d))) (p : Equiv.Perm (Fin d)) : Finset ℕ :=
  (range (d+1)).filter fun r => cut p r ∈ M
private def ende (M : Finset (Finset (Fin d))) (p : Equiv.Perm (Fin d)) : ℕ := (stellen M p).sup id
private def gruppe (M : Finset (Finset (Fin d))) (j : ℕ) : Finset (Equiv.Perm (Fin d)) :=
  univ.filter fun p => ende M p = j

private theorem le_ende {M : Finset (Finset (Fin d))} {p : Equiv.Perm (Fin d)} {r : ℕ} (hr : r ≤ d)
    (h : cut p r ∈ M) : r ≤ ende M p :=
  le_sup (f := id) (mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩)

private theorem ende_treffer {M : Finset (Finset (Fin d))} {p : Equiv.Perm (Fin d)}
    (h : 0 < ende M p) : ende M p ≤ d ∧ cut p (ende M p) ∈ M := by
  have ne : (stellen M p).Nonempty := by
    by_contra e
    rw [not_nonempty_iff_eq_empty] at e
    unfold ende at h; rw [e] at h; simp at h
  obtain ⟨r, hr, e⟩ := exists_mem_eq_sup _ ne id
  have : ende M p = r := e
  rw [this]
  obtain ⟨h1, h2⟩ := mem_filter.mp hr
  exact ⟨by have := mem_range.mp h1; omega, h2⟩

private theorem gruppe_stabil {M : Finset (Finset (Fin d))} {j : ℕ} (j0 : 0 < j) :
    Stable (gruppe M j) 0 j := by
  intro p hp q h
  have e : ende M p = j := (mem_filter.mp hp).2
  obtain ⟨h1, h2⟩ := ende_treffer (M := M) (p := p) (by omega)
  rw [e] at h1 h2
  refine mem_filter.mpr ⟨mem_univ _, le_antisymm ?_ ?_⟩
  · refine Finset.sup_le fun r hr => ?_
    obtain ⟨r1, r2⟩ := mem_filter.mp hr
    by_contra lt
    have lt : j < r := by simpa using lt
    rw [← h r (Or.inr lt.le)] at r2
    have := le_ende (by have := mem_range.mp r1; omega) r2
    omega
  · exact le_ende h1 (by rw [← h j (Or.inr le_rfl)]; exact h2)

/-- **Cost by last hit.**  Below a hit every inner rank carries at most five hits, the weights
vanish below rank `q`, and every `q`-subset of a hit lies in `F`. -/
theorem masse_letzter (u : ℕ) (w : ℕ → ℕ) {M F : Finset (Finset (Fin d))} {q g v : ℕ} (q0 : 0 < q)
    (hq : q ≤ d) (low : ∀ r < q, w r = 0)
    (schmal : ∀ b ∈ M, ∀ r, 0 < r → r < b.card → ((band ∅ b r).filter (· ∈ M)).card ≤ 5)
    (rang : ∀ x ∈ F, x.card = q) (pre : ∀ a b, a ⊆ b → a.card = q → b ∈ M → a ∈ F)
    (tail : ∀ j : Fin (d+1), q ≤ j.val → preis u w 0 j.val ≤ g)
    (small : g * F.card ≤ v * d.choose q) :
    u * masse M w ≤ v * (univ : Finset (Equiv.Perm (Fin d))).card := by
  let J := (range (d+1)).filter fun j => q ≤ j
  have mJ : ∀ {j}, j ∈ J ↔ j ≤ d ∧ q ≤ j := by
    intro j; rw [mem_filter, mem_range]; omega
  have split : ∀ r ∈ range (d+1), w r * freq univ M r =
      ∑ j ∈ J, w r * freq (gruppe M j) M r := by
    intro r hr
    by_cases rq : r < q
    · rw [low r rq]; simp
    rw [← mul_sum]
    congr 1
    unfold freq
    rw [card_eq_sum_card_fiberwise (f := ende M) (t := J) (by
      intro p hp
      have k2 := le_ende (by have := mem_range.mp hr; omega) (mem_filter.mp hp).2
      exact mJ.mpr ⟨(ende_treffer (M := M) (p := p) (by omega)).1, by omega⟩)]
    exact sum_congr rfl fun j _ => congrArg card (filter_comm _ _ _)
  have each : ∀ j ∈ J, u * (∑ r ∈ range (d+1), w r * freq (gruppe M j) M r) ≤
      g * (gruppe M j).card := by
    intro j hj
    obtain ⟨jd, qj⟩ := mJ.mp hj
    have info : ∀ p ∈ gruppe M j, cut p j ∈ M := by
      intro p hp
      have e : ende M p = j := (mem_filter.mp hp).2
      have := (ende_treffer (M := M) (p := p) (by omega)).2
      rwa [e] at this
    have cutoff : ∑ r ∈ range (d+1), w r * freq (gruppe M j) M r =
        ∑ r ∈ range (j+1), w r * freq (gruppe M j) M r := by
      symm
      refine sum_subset (range_subset_range.mpr (by omega)) fun r hr nr => ?_
      have : freq (gruppe M j) M r = 0 := by
        refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun p hp hit => ?_)
        have e : ende M p = j := (mem_filter.mp hp).2
        have := le_ende (by have := mem_range.mp hr; omega) hit
        rw [mem_range] at nr; omega
      rw [this, mul_zero]
    have pr : preis u w 0 j = ∑ r ∈ range (j+1), satz u (w r) j r := by
      unfold preis
      simp only [Nat.sub_zero, Nat.zero_add]
      rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    rw [cutoff, mul_sum]
    refine le_trans ?_ (Nat.mul_le_mul_right _ (tail ⟨j, by omega⟩ qj))
    change _ ≤ preis u w 0 j * _
    rw [pr, sum_mul]
    refine sum_le_sum fun r hr => ?_
    have rj : r ≤ j := by have := mem_range.mp hr; omega
    refine satz_spec u _ rj (card_filter_le _ _) ?_
    have triv : freq (gruppe M j) M r ≤ 5 * (gruppe M j).card :=
      (card_filter_le _ _).trans (Nat.le_mul_of_pos_left _ (by decide))
    by_cases r0 : r = 0
    · rwa [r0, Nat.choose_zero_right, one_mul, ← r0]
    by_cases re : r = j
    · subst re; rwa [Nat.choose_self, one_mul]
    have bc := band_count M jd (Nat.zero_le r) rj (gruppe_stabil (M := M) (by omega))
    simp only [Nat.sub_zero] at bc
    rw [bc]
    refine le_trans (sum_le_sum fun p hp => ?_) ((sum_const_nat (m := 5) (fun _ _ => rfl)).le.trans
      (Nat.mul_comm _ _).le)
    rw [cut_zero]
    exact schmal _ (info p hp) r (by omega) (by rw [cut_size p j jd]; omega)
  have groups : ∑ j ∈ J, (gruppe M j).card ≤ freq univ F q := by
    unfold gruppe
    rw [sum_card_fiberwise_eq_card_filter]
    refine card_le_card fun p hp => ?_
    obtain ⟨-, hj⟩ := mem_filter.mp hp
    obtain ⟨h1, h2⟩ := mJ.mp hj
    exact mem_filter.mpr ⟨mem_univ _, pre _ (cut p (ende M p)) (cut_mono p h2)
      (cut_size p q hq) (ende_treffer (by omega)).2⟩
  have total : u * masse M w ≤ g * freq univ F q := by
    unfold masse
    rw [sum_congr rfl split, sum_comm, mul_sum]
    refine (sum_le_sum each).trans ?_
    rw [← mul_sum]
    exact Nat.mul_le_mul_left _ groups
  have pc := uniform F hq
  rw [filter_true_of_mem rang] at pc
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.choose_pos hq)
  set N := (univ : Finset (Equiv.Perm (Fin d))).card
  calc d.choose q * (u * masse M w) ≤ d.choose q * (g * freq univ F q) :=
        Nat.mul_le_mul_left _ total
    _ = (g * F.card) * N := by rw [Nat.mul_left_comm, pc, Nat.mul_assoc]
    _ ≤ (v * d.choose q) * N := Nat.mul_le_mul_right _ small
    _ = _ := by ring

/-- Symmetric weights give the same mass to the dual colouring. -/
theorem masse_dual (c : Finset (Fin d) → Fin k) (t : Fin k) (w : ℕ → ℕ)
    (sym : ∀ r ≤ d, w (d - r) = w r) :
    masse (treffer (dual c) t) w = masse (treffer c t) w := by
  have fr : ∀ r ≤ d, freq univ (treffer (dual c) t) r = freq univ (treffer c t) (d - r) := by
    intro r hr
    have h1 := uniform (treffer (dual c) t) hr
    have h2 := uniform (treffer c t) (show d - r ≤ d by omega)
    rw [Nat.choose_symm hr] at h2
    have h3 : ((treffer (dual c) t).filter fun X => X.card = r).card =
        ((treffer c t).filter fun X => X.card = d - r).card := by
      refine card_bij' (fun x _ => xᶜ) (fun x _ => xᶜ) ?_ ?_ ?_ ?_
      · intro x hx
        obtain ⟨h, e⟩ := mem_filter.mp hx
        obtain ⟨o, h⟩ := mem_treffer.mp h
        exact mem_filter.mpr ⟨mem_treffer.mpr ⟨o.compl, h⟩, by
          rw [card_compl, Fintype.card_fin, e]⟩
      · intro x hx
        obtain ⟨h, e⟩ := mem_filter.mp hx
        obtain ⟨o, h⟩ := mem_treffer.mp h
        refine mem_filter.mpr ⟨mem_treffer.mpr ⟨o.compl, ?_⟩, ?_⟩
        · change c xᶜᶜ = t; rwa [compl_compl]
        · rw [card_compl, Fintype.card_fin, e]; omega
      · intro x _; exact compl_compl x
      · intro x _; exact compl_compl x
    rw [h3, ← h2] at h1
    exact Nat.eq_of_mul_eq_mul_left (Nat.choose_pos hr) h1
  unfold masse
  rw [← sum_range_reflect (fun r => w r * freq univ (treffer c t) r)]
  refine sum_congr rfl fun r hr => ?_
  have rd : r ≤ d := by have := mem_range.mp hr; omega
  rw [show d + 1 - 1 - r = d - r by omega, sym r rd, fr r rd]

end Kern
