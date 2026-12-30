/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.Eins8a
import TenColors.Acht3

open Finset
namespace Kern

def eins8Direkt (u n : ℕ) (w : List ℕ) (m : ℕ → ℕ) : ℕ :=
  ((List.range (n+1)).map fun q =>
    (u * (gew w q * min (m q) (binom n q)) + binom n q - 1) / binom n q).sum

theorem eins8_summe (f : ℕ → ℕ) (n : ℕ) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem eins8_masse {d : ℕ} (u : ℕ) (w : List ℕ) (M : Finset (Finset (Fin d))) (m : ℕ → ℕ)
    (few : ∀ q ≤ d, (M.filter fun x => x.card = q).card ≤ m q) :
    u * masse M (gew w) ≤
      eins8Direkt u d w m * (univ : Finset (Equiv.Perm (Fin d))).card := by
  unfold masse eins8Direkt
  rw [eins8_summe, mul_sum, sum_mul]
  refine sum_le_sum fun q hq => ?_
  have qd : q ≤ d := Nat.le_of_lt_succ (mem_range.mp hq)
  have un := uniform M qd
  have pos := Nat.choose_pos qd
  rw [binom_eq]
  have top : (M.filter fun x => x.card = q).card ≤ d.choose q := by
    refine (card_le_card (t := (univ : Finset (Fin d)).powersetCard q) fun x hx =>
      mem_powersetCard.mpr ⟨subset_univ x, (mem_filter.mp hx).2⟩).trans ?_
    rw [card_powersetCard, card_univ, Fintype.card_fin]
  have few' : (M.filter fun x => x.card = q).card ≤ min (m q) (d.choose q) := le_min (few q qd) top
  set C := d.choose q
  set N := (univ : Finset (Equiv.Perm (Fin d))).card
  set K := min (m q) C
  have cover : u * (gew w q * K) ≤ C * ((u * (gew w q * K) + C - 1) / C) := by
    have := Nat.lt_mul_div_succ (u * (gew w q * K) + C - 1) pos
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  refine Nat.le_of_mul_le_mul_left ?_ pos
  calc C * (u * (gew w q * freq univ M q)) = u * gew w q * (C * freq univ M q) := by ring
    _ = u * gew w q * ((M.filter fun x => x.card = q).card * N) := by rw [un]
    _ ≤ u * gew w q * (K * N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ few')
    _ = u * (gew w q * K) * N := by ring
    _ ≤ C * ((u * (gew w q * K) + C - 1) / C) * N := Nat.mul_le_mul_right _ cover
    _ = _ := by ring

theorem Auf.eins8_rest {d k : ℕ} {c : Finset (Fin d) → Fin k} {P L H R : Finset (Fin k)}
    (h : System c P L H) (RP : R ⊆ P) {u : ℕ} {w : List ℕ} {g₁ g₂ : Bool} {p l m s : ℕ}
    (schutz₁ : g₁ = true → ∀ x, Offen x → x.card ≤ 2 → c x ∉ R → c x ∈ L)
    (schutz₂ : g₂ = true → ∀ x, Offen x → d ≤ x.card + 2 → c x ∉ R → c x ∈ H)
    (v : Fin k → ℕ) (cost : ∀ t ∈ R, u * masse (treffer c t) (gew w) ≤
      v t * (univ : Finset (Equiv.Perm (Fin d))).card)
    (hp : (P \ R).card = p) (hl : (L \ R).card = l) (hm : (H \ R).card = m)
    (hs : ((L \ R) ∩ (H \ R)).card = s) {V : ℕ} (hV : ∑ t ∈ R, v t ≤ V)
    (z : (decide (w.length + 1 = d ∧ kosten u p d l m s g₁ g₂ w + V < u * w.sum)) = true) :
    False := by
  obtain ⟨len, lt⟩ := of_decide_eq_true z
  subst hp hl hm hs
  let b (t : Fin k) := if t ∈ R then v t else
    rolle u d g₁ g₂ w (decide (t ∈ L \ R)) (decide (t ∈ H \ R))
  have := bilanz u w len (Q := P) (fun x ox _ => h.farben x ox) b (fun t ht => by
    by_cases tR : t ∈ R
    · simpa only [b, tR, ite_true] using cost t tR
    · have := rolle_le h u w (g₁ := g₁) (g₂ := g₂) t
        (fun g x o s e => e ▸ schutz₁ g x o s (e ▸ tR))
        (fun g x o s e => e ▸ schutz₂ g x o s (e ▸ tR))
      simpa only [b, tR, ite_false, mem_sdiff, not_false_eq_true, and_true] using this)
  rw [← sum_sdiff RP] at this
  have e1 : ∑ t ∈ R, b t = ∑ t ∈ R, v t := sum_congr rfl fun t ht => by simp only [b, ht, ite_true]
  have e2 : ∑ t ∈ P \ R, b t = ∑ t ∈ P \ R,
      rolle u d g₁ g₂ w (decide (t ∈ L \ R)) (decide (t ∈ H \ R)) :=
    sum_congr rfl fun t ht => by simp only [b, (mem_sdiff.mp ht).2, ite_false]
  rw [e1, e2, rollen_summe (sdiff_subset_sdiff h.teilL (Subset.refl _))
    (sdiff_subset_sdiff h.teilH (Subset.refl _)) (rolle u d g₁ g₂ w)] at this
  simp only [kosten, mal_eq] at lt
  simp only [rolle, ite_true, Bool.false_eq_true, ite_false] at this
  omega

def eins8Ueber {d k : ℕ} (c : Finset (Fin d) → Fin k) (Z : Finset (Fin d)) (t : Fin k) (q : ℕ) :
    Finset (Finset (Fin d)) :=
  univ.filter fun x => (Offen x ∧ c x = t) ∧ Z ⊂ x ∧ x.card = Z.card + q

theorem Auf.eins8_ueber {d k n : ℕ} {c : Finset (Fin d) → Fin k} {P L H P' L' R : Finset (Fin k)}
    (h : System c P L H) {Z : Finset (Fin d)} (size : d = Z.card + n) (LP : L' ⊆ P') (HP : H ⊆ P')
    (dom : ∀ x, Offen x → Z ⊂ x → c x ∈ P')
    (lo : ∀ t ∈ L', t ∈ L ∨ ∃ g, Offen g ∧ c g = t ∧ g ⊆ Z) (RP : R ⊆ P')
    (m : Fin k → ℕ → ℕ) (lim : ∀ t ∈ R, ∀ q, 0 < q → q < n → (eins8Ueber c Z t q).card ≤ m t q)
    {u : ℕ} {w : List ℕ} {p l j s V : ℕ}
    (hp : (P' \ R).card = p) (hl : (L' \ R).card = l) (hj : (H \ R).card = j)
    (hs : ((L' \ R) ∩ (H \ R)).card = s) (hV : ∑ t ∈ R, eins8Direkt u n w (m t) ≤ V)
    (z : (decide (w.length + 1 = n ∧ kosten u p n l j s false false w + V < u * w.sum)) = true) :
    False := by
  obtain ⟨e, out, _, st⟩ := h.intervall (subset_univ Z) (by rw [card_univ, Fintype.card_fin]; exact size)
    LP HP (fun x a b => ⟨offen_zwischen a b, dom x (offen_zwischen a b) a⟩) lo (fun t ht => .inl ht)
  refine st.eins8_rest RP (g₁ := false) (g₂ := false) (by simp) (by simp)
    (fun t => eins8Direkt u n w (m t)) (fun t ht => eins8_masse u w _ _ fun q qn => ?_)
    hp hl hj hs hV z
  by_cases inn : 0 < q ∧ q < n
  · refine le_trans (card_le_card_of_injOn (fun x => Z ∪ x.map e) (fun x hx => ?_) ?_)
      (lim t ht q inn.1 inn.2)
    · obtain ⟨hx, xq⟩ := mem_filter.mp (mem_coe.mp hx)
      obtain ⟨ox, cx⟩ := mem_treffer.mp hx
      have cd := hebung_card out x
      have lt : Z ⊂ Z ∪ x.map e := Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left, fun eq => by
        rw [← eq] at cd; omega⟩
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ⟨⟨fun eq => by
        replace eq : Z ∪ x.map e = ∅ := eq
        rw [eq, card_empty] at cd; omega, fun eq => by
        replace eq : Z ∪ x.map e = univ := eq
        rw [eq, card_univ, Fintype.card_fin] at cd; omega⟩, cx⟩, lt, by rw [cd, xq]⟩)
    · intro a _ b _ eq
      exact Subset.antisymm ((hebung_sub out).mp (Eq.subset eq))
        ((hebung_sub out).mp (Eq.subset eq.symm))
  · rw [filter_eq_empty_iff.mpr, card_empty]
    · exact Nat.zero_le _
    · intro x hx xq
      have ox := (mem_treffer.mp hx).1
      exact inn ⟨xq ▸ ox.card_pos, xq ▸ ox.card_lt⟩

theorem eins8_fuenf {d k : ℕ} {c : Finset (Fin d) → Fin k} {t : Fin k}
    {Q : Finset (Fin d) → Prop} (no : ¬ Sechs c t Q) {F : Finset (Finset (Fin d))} {r : ℕ}
    (hF : ∀ x ∈ F, c x = t ∧ Q x) (rk : ∀ x ∈ F, x.card = r) : F.card ≤ 5 := by
  by_contra! big
  exact no (sechs_ebene big hF rk)

end Kern
