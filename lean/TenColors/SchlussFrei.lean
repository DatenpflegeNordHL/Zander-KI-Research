/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.Zwei8b

open Finset
namespace Kern
theorem schluss_unabhaengig {α : Type*} [DecidableEq α] (E : Finset (Finset α))
    (two : ∀ e ∈ E, e.card = 2) : ∀ (a : ℕ) (V : Finset α),
    (E.filter fun e => e ⊆ V).card < (4 * V.card - 10*a) →
      ∃ S ⊆ V, S.card = a+1 ∧ ∀ e ∈ E, ¬ e ⊆ S := by
  intro a
  induction a with
  | zero =>
    intro V h
    rcases V.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · simp at h
    · exact ⟨{v}, singleton_subset_iff.mpr hv, by simp, fun e he s => by
        have := card_le_card s; rw [two e he, card_singleton] at this; omega⟩
  | succ a ih =>
    intro V h
    have ne : V.Nonempty := by
      rw [← ne_empty_iff_nonempty]; rintro rfl; simp at h
    let N (v : α) := V.filter fun w => w ≠ v ∧ {v, w} ∈ E
    obtain ⟨v, vV, min⟩ := exists_min_image V (fun v => (N v).card) ne
    have vN : v ∉ N v := fun m => (mem_filter.mp m).2.1 rfl
    have NV : insert v (N v) ⊆ V := insert_subset vV (filter_subset _ _)
    have K : (insert v (N v)).card = (N v).card + 1 := card_insert_of_notMem vN
    have WV : (V \ insert v (N v)).card = V.card - 1 - (N v).card := by
      rw [card_sdiff_of_subset NV, K]; omega
    have lt := card_le_card NV
    let F := E.filter fun e => e ⊆ V
    have F2 : ∀ e ∈ F, e.card = 2 := fun e he => two e (mem_filter.mp he).1
    have deg : ∀ w ∈ insert v (N v), (N v).card ≤ (F.filter fun e => w ∈ e).card := by
      intro w hw
      refine (min w (NV hw)).trans (card_le_card_of_injOn (fun u => {w, u}) (fun u hu => ?_)
        fun u hu z hz e => ?_)
      · obtain ⟨uV, _, uE⟩ := mem_filter.mp (mem_coe.mp hu)
        exact mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨uE, insert_subset (NV hw)
          (singleton_subset_iff.mpr uV)⟩, by simp⟩)
      · have uw := (mem_filter.mp (mem_coe.mp hu)).2.1
        have : u ∈ ({w, z} : Finset α) := by rw [← show ({w, u} : Finset α) = {w, z} from e]; simp
        simpa [uw] using this
    have hand := (card_nsmul_le_sum _ _ _ deg).trans (zwei8_hand F F2 (insert v (N v)))
    rw [K, nsmul_eq_mul, Nat.cast_id] at hand
    have teil : (E.filter fun e => e ⊆ V \ insert v (N v)).card +
        (F.filter fun e => ∃ u ∈ insert v (N v), u ∈ e).card ≤ F.card := by
      rw [← card_union_of_disjoint (disjoint_left.mpr fun e he he' => by
        obtain ⟨_, u, hu, ue⟩ := mem_filter.mp he'
        exact (mem_sdiff.mp ((mem_filter.mp he).2 ue)).2 hu)]
      refine card_le_card (union_subset (fun e he => ?_) (filter_subset _ _))
      obtain ⟨a, b⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨a, b.trans sdiff_subset⟩
    have t : 8 * ((N v).card + 1) ≤ ((N v).card + 1) * (N v).card + 20 := by
      have g : ∀ i : ℕ, 8 * (i+1) ≤ (i+1)*i+20 := by
        intro i
        by_cases small : i ≤ 3
        · rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl <;> decide
        · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 4 ≤ i)
          simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one, Nat.mul_comm j 4]
          omega
      exact g _
    have h : F.card < (4 * V.card - 10*(a+1)) := h
    obtain ⟨S, SW, Sa, free⟩ := ih (V \ insert v (N v)) (by
      rw [WV]
      have : ((N v).card + 1) * (N v).card / 2 ≤
          (F.filter fun e => ∃ u ∈ insert v (N v), u ∈ e).card := by omega
      omega)
    have vS : v ∉ S := fun m => (mem_sdiff.mp (SW m)).2 (mem_insert_self _ _)
    refine ⟨insert v S, insert_subset vV (SW.trans sdiff_subset),
      by rw [card_insert_of_notMem vS, Sa], fun e he s => ?_⟩
    by_cases ve : v ∈ e
    · obtain ⟨w, hw⟩ := card_eq_one.mp (show (e.erase v).card = 1 by
        rw [card_erase_of_mem ve, two e he])
      have ee : {v, w} = e := by rw [← insert_erase ve, hw]
      have we : w ∈ e.erase v := by simp [hw]
      have wS := (mem_insert.mp (s (mem_of_mem_erase we))).resolve_left (ne_of_mem_erase we)
      have wV := mem_sdiff.mp (SW wS)
      exact wV.2 (mem_insert_of_mem (mem_filter.mpr ⟨wV.1, ne_of_mem_erase we, ee ▸ he⟩))
    · exact free e he fun z hz => (mem_insert.mp (s hz)).resolve_left fun e => ve (e ▸ hz)

/-- Sets of at least two points instead of edges. -/
theorem schluss_frei {α : Type*} [DecidableEq α] (K : Finset (Finset α)) (two : ∀ e ∈ K, 2 ≤ e.card)
    (a : ℕ) (V : Finset α) (few : K.card < (4 * V.card - 10*a)) :
    ∃ S ⊆ V, S.card = a+1 ∧ ∀ e ∈ K, ¬ e ⊆ S := by
  have pick : ∀ e : Finset α, ∃ p : Finset α, e ∈ K → p ⊆ e ∧ p.card = 2 := by
    intro e
    by_cases he : e ∈ K
    · obtain ⟨p, a, b⟩ := exists_subset_card_eq (two e he)
      exact ⟨p, fun _ => ⟨a, b⟩⟩
    · exact ⟨e, fun h => (he h).elim⟩
  choose p hp using pick
  obtain ⟨S, SV, Sa, free⟩ := schluss_unabhaengig (K.image p) (fun e he => by
    obtain ⟨k, hk, rfl⟩ := mem_image.mp he; exact (hp k hk).2) a V
      (((card_filter_le _ _).trans card_image_le).trans_lt few)
  exact ⟨S, SV, Sa, fun e he s => free (p e) (mem_image_of_mem p he) ((hp e he).1.trans s)⟩

theorem schluss_sechser {d k : ℕ} (g : Finset (Fin d) → Fin k) {a b : Fin k}
    {Y : Finset (Fin d)} (Y9 : Y.card = 9) {x y : Fin d} (xY : x ∈ Y) (yY : y ∈ Y) (xy : x ≠ y)
    (h2 : ∀ U ⊆ Y, U.card = 2 → ¬ (x ∈ U ∧ y ∈ U) → g U = a ∨ g U = b)
    (ha : ∀ T ⊆ Y, T.card = 4 → ¬ (x ∈ T ∧ y ∈ T) → (∀ U ⊆ T, U.card = 2 → g U = a) → g T = b)
    (hb : ∀ T ⊆ Y, T.card = 4 → ¬ (x ∈ T ∧ y ∈ T) → (∀ U ⊆ T, U.card = 2 → g U = b) → g T = a) :
    ∃ S ⊆ Y, S.card = 6 ∧ Sechs g a (fun T => T ⊂ S ∧ (T.card = 2 ∨ T.card = 4)) ∧
      Sechs g b (fun T => T ⊂ S ∧ (T.card = 2 ∨ T.card = 4)) := by
  obtain ⟨S, SY, S6, h1, h0⟩ := zwei8_marke (fun T => decide (g T = a)) Y9 xY yY xy
  have key (v : Bool) (t : Fin k) (e : t = if v then a else b)
      (big : 6 ≤ (Zwei8m (fun T => decide (g T = a)) x y v S).card) :
      Sechs g t (fun T => T ⊂ S ∧ (T.card = 2 ∨ T.card = 4)) := by
    obtain ⟨F, sub, F6⟩ := exists_subset_card_eq big
    refine ⟨F, F6, fun T hT => ?_, fun T hT U hU ne s => ?_⟩
    · obtain ⟨hT, n⟩ := mem_filter.mp (sub hT)
      obtain ⟨TS, h⟩ := mem_zwei.mp hT
      have pr (n : T.card < 6) : T ⊂ S :=
        Finset.ssubset_iff_subset_ne.mpr ⟨TS, fun e => by rw [e] at n; omega⟩
      rcases h with ⟨T2, h⟩ | ⟨T4, h⟩
      · refine ⟨?_, pr (by omega), .inl T2⟩
        have := h2 T (TS.trans SY) T2 n
        cases v
        · simp only [decide_eq_false_iff_not] at h
          simpa [e] using this.resolve_left h
        · simpa [e] using h
      · refine ⟨?_, pr (by omega), .inr T4⟩
        cases v
        · simpa [e] using ha T (TS.trans SY) T4 n fun U UT U2 => by simpa using h U UT U2
        · simpa [e] using hb T (TS.trans SY) T4 n fun U UT U2 => by
            have := h U UT U2
            simp only [Bool.not_true, decide_eq_false_iff_not] at this
            exact (h2 U (UT.trans (TS.trans SY)) U2 fun m => n ⟨UT m.1, UT m.2⟩).resolve_left this
    · obtain ⟨_, h⟩ := mem_zwei.mp (mem_filter.mp (sub (mem_coe.mp hT))).1
      obtain ⟨_, h'⟩ := mem_zwei.mp (mem_filter.mp (sub (mem_coe.mp hU))).1
      have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨s, ne⟩)
      rcases h with ⟨T2, e⟩ | ⟨T4, _⟩ <;> rcases h' with ⟨U2, _⟩ | ⟨U4, e'⟩
      · omega
      · have := e' T s T2
        rw [e] at this
        cases v <;> simp at this
      · omega
      · omega
  exact ⟨S, SY, S6, key true a rfl h1, key false b rfl h0⟩
end Kern
