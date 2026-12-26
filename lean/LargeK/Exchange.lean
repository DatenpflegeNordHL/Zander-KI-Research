/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import LargeK.Path

/-! The exchange rule, and the bound for old colors along the chosen path. -/
open Finset Reduction
namespace Gross.B.Weg
variable {n k : ℕ} {c : Cube n → Fin k} {X W : Cube n} {h : Fin n} {j : ℕ}
local notation "w" => wort c X W h j
variable (g : Weg c X W h j)
include g

private theorem kollision {p q : ℕ} {z : Fin k} (pq : p < q)
    (hp : w p = z) (hq : w q = z) (e : idx j p = idx j q) :
    j = 10 ∧ ∀ l, 6 ≤ l → l ≤ 14 → farbe c X W l = farbe c (insert h X) W l := by
  obtain ⟨rfl, rfl⟩ := index_gleich pq e
  apply g.mitte
  simpa [wort, basis, idx] using hp.trans hq.symm

theorem wechsel {a b i d e : ℕ} {z : Fin k}
    (ab : a < b) (bi : b < i) (id : i < d) (de : d < e) (em : e ≤ 121)
    (ha : w a = z) (hb : w b = z) (hi : w i = z) (hd : w d = z) (he : w e = z) :
    False := by
  have ra := index j a
  have rb := index j b
  have ri := index j i
  have rd := index j d
  have re := index j e
  have eng := g.luecke (ab.trans bi) (id.trans de) em ha hi he (by omega) (by omega)
  unfold Eng at eng
  -- Five different levels in W would violate the spacing rule at the middle one.
  have dup : ∃ p q, a ≤ p ∧ p < q ∧ q ≤ e ∧ w p = z ∧ w q = z ∧ idx j p = idx j q := by
    by_cases h1 : idx j a = idx j b
    · exact ⟨a,b,le_rfl,ab,by omega,ha,hb,h1⟩
    by_cases h2 : idx j b = idx j i
    · exact ⟨b,i,ab.le,bi,by omega,hb,hi,h2⟩
    by_cases h3 : idx j i = idx j d
    · exact ⟨i,d,by omega,id,de.le,hi,hd,h3⟩
    exact ⟨d,e,by omega,de,le_rfl,hd,he,by omega⟩
  obtain ⟨p,q,ap,pq,qe,hp,hq,eq⟩ := dup
  obtain ⟨mid, win⟩ := g.kollision pq hp hq eq
  obtain ⟨pj, qj⟩ := index_gleich pq eq
  have base : a ≤ j := by omega
  have top : j < e := by omega
  have ia : idx j a = a := ite_eq_left base
  have ie := index_oben top
  -- The doubled index forces j = 10. The two inner levels must occur in the word, and they lie in
  -- the window where both rows agree.
  have left : ∃ t, idx j t = a+1 ∧ w t = z := by
    by_cases h1 : idx j i = a+1
    · exact ⟨i, h1, hi⟩
    have bj : b ≤ j := by
      by_contra! h
      have := index_oben (h.trans bi)
      omega
    have ib : idx j b = b := ite_eq_left bj
    have := (g.luecke ab (by omega) em ha hb he (by omega) (by omega)).2
    exact ⟨b, by omega, hb⟩
  have right : ∃ t, idx j t = idx j e-1 ∧ w t = z := by
    by_cases h1 : idx j i = idx j e-1
    · exact ⟨i, h1, hi⟩
    have jd : j < d := by
      by_contra! h
      have : idx j i = i := ite_eq_left (by omega)
      omega
    have := index_oben jd
    have := (g.luecke (by omega) de em ha hd he (by omega) (by omega)).2
    exact ⟨d, by omega, hd⟩
  have both (t l : ℕ) (hl : idx j t = l) (ht : w t = z) (lo : 6 ≤ l) (up : l ≤ 14) :
      farbe c X W l = z ∧ farbe c (insert h X) W l = z := by
    unfold wort at ht
    rw [hl, basis] at ht
    rw [win l lo up]
    split at ht
    · rw [win l lo up] at ht
      exact ⟨ht, ht⟩
    · exact ⟨ht, ht⟩
  obtain ⟨l, el, wl⟩ := left
  obtain ⟨r, er, wr⟩ := right
  have low : farbe c X W a = z := by simpa [wort, basis, idx, base] using ha
  have high : farbe c (insert h X) W (idx j e) = z := by
    simpa [wort, basis, not_le.mpr top] using he
  exact kreuz g.free g.dw g.hx g.hw g.u g.v (by omega) (by rw [g.m]; omega)
    low (both l _ el wl (by omega) (by omega)).2 (both r _ er wr (by omega) (by omega)).1 high

theorem vier {N : ℕ} (hm : N ≤ 122) (b : Fin k) : (treffer w N b).card ≤ 4 := by
  by_contra! h
  obtain ⟨a, ha, p, hp, i, hi, d, hd, e, he, ap, pi, id, de⟩ := fuenf h
  have := (trifft.mp he).1.2
  exact g.wechsel ap pi id de (by omega) (trifft.mp ha).2 (trifft.mp hp).2
    (trifft.mp hi).2 (trifft.mp hd).2 (trifft.mp he).2

theorem alt {N : ℕ} (hm : N ≤ 122) {b : Fin k} (zeug : ∃ L ⊆ X, c L = b) :
    (treffer w N b).card ≤ 2 := by
  by_contra! h
  obtain ⟨a, ha, i, _, e, he, ai, ie⟩ := drei h
  obtain ⟨⟨pa, _⟩, ca⟩ := trifft.mp ha
  obtain ⟨⟨_, em⟩, ce⟩ := trifft.mp he
  have ra := index j a
  have re := index j e
  have h0 := g.j6
  have eng := g.paar_alt zeug (ai.trans ie) (by omega) ca ce (by omega) (by omega)
  unfold Eng idx at eng
  split_ifs at eng <;> omega
end Gross.B.Weg
