/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.PreisKetten
import TenColors.Qfaelle

open Finset
namespace Kern
variable {d k : ℕ} {c : Finset (Fin d) → Fin k} {P L H : Finset (Fin k)}

theorem preis_ordnungen (g : Geschlossen c P L H) :
    ∃ p : Fin k × Fin 5 → Equiv.Perm (Fin d),
      ∀ X, c X ∈ L ∩ H → ∃ i, cut (p (c X, i)) X.card = X := by
  let F (t : Fin k) := univ.filter fun X => c X = t ∧ t ∈ L ∩ H
  have narrow (t) : ∀ A ⊆ F t, (∀ X ∈ A, ∀ Y ∈ A, X ⊆ Y → X = Y) → A.card ≤ 5 := by
    intro A sub anti
    by_contra! big
    obtain ⟨B, ba, six⟩ := exists_subset_card_eq (show 6 ≤ A.card from big)
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < B.card)
    obtain ⟨l, h⟩ := mem_inter.mp (mem_filter.mp (sub (ba hx))).2.2
    exact g.beide t l h ⟨B, six, fun z hz => ⟨(mem_filter.mp (sub (ba hz))).2.1, trivial⟩,
      fun u hu v hv ne s => ne (anti u (ba hu) v (ba hv) s)⟩
  choose p hp using fun t => fuenf_ordnungen (F t) (narrow t)
  exact ⟨fun w => p w.1 w.2, fun X hx => hp (c X) X (mem_filter.mpr ⟨mem_univ _, rfl, hx⟩)⟩

private theorem richtung (T : Finset (Fin k)) (p : Fin k × Fin 5 → Equiv.Perm (Fin d))
    (hd : 2 ≤ d) :
    ∃ x y : Fin d, x ≠ y ∧
      2 * ((T ×ˢ (univ : Finset (Fin 5))).filter fun w => p w x < p w y).card ≤ T.card * 5 := by
  let x : Fin d := ⟨0, by omega⟩
  let y : Fin d := ⟨1, by omega⟩
  have ne : x ≠ y := by intro h; have := congrArg Fin.val h; simp [x, y] at this
  let W := T ×ˢ (univ : Finset (Fin 5))
  let I (a b : Fin d) := W.filter fun w => p w a < p w b
  have dis : Disjoint (I x y) (I y x) :=
    disjoint_left.mpr fun _ h h' => (mem_filter.mp h).2.not_ge (mem_filter.mp h').2.le
  have total := card_le_card (show I x y ∪ I y x ⊆ W from
    union_subset (filter_subset _ _) (filter_subset _ _))
  rw [card_union_of_disjoint dis] at total
  have size : W.card = T.card * 5 := by simp [W]
  by_cases small : 2 * (I x y).card ≤ T.card * 5
  · exact ⟨x, y, ne, small⟩
  · exact ⟨y, x, ne.symm, show 2 * (I y x).card ≤ T.card * 5 by omega⟩

theorem preis_t_halb (m : KleinsterPreisfehler c P L H) :
    preisE d P L H - 333 + 17 * (((L ∩ H).card / 2 : ℕ) : ℤ) < 128 := by
  have hd := preis_dimension m.hoch
  obtain ⟨p, hp⟩ := preis_ordnungen m.ganz
  let T := L ∩ H
  obtain ⟨x, y, ne, small⟩ := richtung T p (by omega)
  let I := (T ×ˢ (univ : Finset (Fin 5))).filter fun w => p w x < p w y
  have xy : ({x} : Finset (Fin d)) ⊆ {y}ᶜ := by simp [Ne.symm ne]
  have size : ({y}ᶜ : Finset (Fin d)).card = ({x} : Finset (Fin d)).card + (d - 2) := by
    rw [card_compl, card_singleton, card_singleton, Fintype.card_fin]
    omega
  obtain ⟨e, out, top, _⟩ := koordinaten xy size
  let Z := fun z : Finset (Fin (d-2)) => {x} ∪ z.map e
  let K := fun w z => cut (p w) (Z z).card = Z z
  have kette : ∀ w ∈ I, ∀ a b, K w a → K w b → a ⊆ b ∨ b ⊆ a := by
    intro w _ a b ha hb
    unfold K at ha hb
    suffices Z a ⊆ Z b ∨ Z b ⊆ Z a from
      this.imp (hebung_sub out).mp (hebung_sub out).mp
    rcases le_total (Z a).card (Z b).card with h | h
    · exact .inl (ha ▸ hb ▸ cut_mono (p w) h)
    · exact .inr (hb ▸ ha ▸ cut_mono (p w) h)
  have deckt : ∀ z, teil c {x} e z ∈ T → ∃ w ∈ I, K w z := by
    intro z ht
    obtain ⟨i, hit⟩ := hp (Z z) ht
    refine ⟨(c (Z z), i), mem_filter.mpr ⟨mem_product.mpr ⟨ht, mem_univ _⟩, ?_⟩, hit⟩
    have xin : x ∈ Z z := mem_union_left _ (mem_singleton_self _)
    have bound : Z z ⊆ ({y}ᶜ : Finset (Fin d)) := by
      rw [← top]
      exact union_subset_union (Subset.refl _) (map_subset_map.mpr (subset_univ z))
    have yout : y ∉ Z z := fun hy => (mem_compl.mp (bound hy)) (mem_singleton_self _)
    let w := (c (Z z), i)
    have a : (p w x).val < (Z z).card := mem_cut.mp (hit.symm ▸ xin)
    have b : ¬ (p w y).val < (Z z).card := fun h => yout (hit ▸ mem_cut.mpr h)
    exact show (p w x).val < (p w y).val from lt_of_lt_of_le a (le_of_not_gt b)
  obtain ⟨D, sub, num⟩ := exists_subset_card_eq (show T.card / 2 ≤ T.card by omega)
  have platz : I.card ≤ (T \ D).card * 5 := by
    rw [card_sdiff_of_subset sub, num]
    change 2 * I.card ≤ T.card * 5 at small
    omega
  obtain ⟨_, neu⟩ := preis_umteilen (m.ganz.ganz_alt out) sub I K kette deckt platz
  have rel := preis_t_einsparung m sub (by omega : d = d - 2 + 2) neu
  rw [num] at rel
  exact rel

theorem preis_t_scharf (m : KleinsterPreisfehler c P L H) :
    ((L ∩ H).card : ℤ) ≤ 2 * ((144 - (preisE d P L H - 333)) / 17) - 1 := by
  have := preis_t_halb m
  omega

theorem preis_t (m : KleinsterPreisfehler c P L H) : (L ∩ H).card ≤ 15 := by
  have := preis_t_halb m
  have := m.hoch
  omega

theorem preis_formel_minimal
    (aus : ∀ (d : ℕ), 6 ≤ d → ∀ (j : ℕ) (g : Finset (Fin d) → Fin j) (R A B : Finset (Fin j)),
      KleinsterPreisfehler g R A B → (B \ A).card ≤ (A \ B).card →
      (∀ t ∈ R, ∃ x, g x = t) → preisE d R A B ≤ 396 → (A ∩ B).card ≤ 15 → False)
    (k : ℕ) : IsLeast (dimensionen k 5) (4*k) ∧ IsLeast (dimensionen k 6) (4*k) := by
  refine preis_formel ?_ k
  intro d _ fehler
  obtain ⟨n, _, hn, j, g, R, A, B, m, ab, genutzt, _⟩ := preis_kleinster fehler
  exact aus n hn j g R A B m ab genutzt (preis_facette m) (preis_t m)

end Kern
