/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.DrittPunkte

/-! # Majority colour and minority colours, counting pairs -/

open Finset
namespace Kern.Dritt
open Neuner (anz anz_mono)

variable {n : ℕ} {f : Finset (Fin n) → Option (Fin 3)} {t A B C : Fin 3}

/-- `A` is the majority colour on all nine-sets, `B` and `C` are the other two. -/
structure Welt (f : Finset (Fin n) → Option (Fin 3)) (A B C : Fin 3) : Prop where
  R : Regeln17 f
  gross : 17 ≤ n
  ab : A ≠ B
  ac : A ≠ C
  bc : B ≠ C
  mehr : ∀ X : Finset (Fin n), X.card = 9 → 19 ≤ anz f X A ∧ anz f X B ≤ 12 ∧ anz f X C ≤ 12

theorem Welt.symm (w : Welt f A B C) : Welt f A C B :=
  ⟨w.R, w.gross, w.ac, w.ab, w.bc.symm, fun X h => ⟨(w.mehr X h).1, (w.mehr X h).2.2,
    (w.mehr X h).2.1⟩⟩

theorem welt (R : Regeln17 f) (hn : 17 ≤ n) : ∃ A B C, Welt f A B C := by
  obtain ⟨A, h⟩ := mehrheit_neun R hn
  obtain ⟨B, C, ab, ac, bc⟩ : ∃ B C, A ≠ B ∧ A ≠ C ∧ B ≠ C := by
    clear h; revert A; decide
  exact ⟨A, B, C, R, hn, ab, ac, bc, fun X c => ⟨(h X c).1, (h X c).2 B ab.symm,
    (h X c).2 C ac.symm⟩⟩

theorem Welt.farbe (w : Welt f A B C) (s : Fin 3) : s = A ∨ s = B ∨ s = C := by
  have a := w.ab; have b := w.ac; have c := w.bc
  clear w; revert A B C s; decide

/-- Independent sets have at most nine points. -/
theorem Welt.hoch (w : Welt f A B C) (t : Fin 3) (W : Finset (Fin n)) : Hoch f t W 9 := by
  intro I _ ind
  by_contra q
  obtain ⟨X, hX, ten⟩ := exists_subset_card_eq (show 10 ≤ I.card by omega)
  obtain ⟨Q, hQ, two, h⟩ := zehn w.R ten t
  obtain ⟨x, y, xy, rfl⟩ := card_eq_two.mp two
  exact ind x (hX (hQ (mem_insert_self _ _))) y (hX (hQ (mem_insert_of_mem (mem_singleton_self _))))
    ⟨xy, h⟩

theorem Welt.neunmenge (w : Welt f A B C) {X : Finset (Fin n)} (le : X.card ≤ 9) :
    ∃ Y, X ⊆ Y ∧ Y.card = 9 := by
  obtain ⟨Y, a, -, b⟩ := exists_subsuperset_card_eq (subset_univ X) le (by
    rw [card_univ, Fintype.card_fin]; have := w.gross; omega)
  exact ⟨Y, a, b⟩

theorem Welt.zwoelf (w : Welt f A B C) {X : Finset (Fin n)} (le : X.card ≤ 9) :
    anz f X B ≤ 12 := by
  obtain ⟨Y, a, b⟩ := w.neunmenge le
  exact (anz_mono a B).trans (w.mehr Y b).2.1

/-- Six pairs of one colour in `X` block it above `X`. -/
theorem gesperrt_paare {X Y : Finset (Fin n)} (XY : X ⊆ Y) (big : 2 < Y.card)
    (h : 6 ≤ anz f X t) : Gesperrt246 f t Y := by
  obtain ⟨F, sub, six⟩ := exists_subset_card_eq h
  have k {x} (hx : x ∈ F) : x ⊆ X ∧ x.card = 2 ∧ f x = some t := by
    obtain ⟨a, b⟩ := mem_filter.mp (sub hx)
    exact ⟨(mem_powersetCard.mp a).1, (mem_powersetCard.mp a).2, b⟩
  refine ⟨F, six, fun x hx => ⟨(k hx).2.2, ?_, .inl (k hx).2.1⟩, fun x hx y hy ne le => ?_⟩
  · exact Finset.ssubset_iff_subset_ne.mpr ⟨(k hx).1.trans XY, fun e => by
      have := (k hx).2.1; rw [e] at this; omega⟩
  · exact ne (eq_of_subset_of_card_le le (by rw [(k hx).2.1, (k hy).2.1]))

/-- **Nine-set rule.**  With six `B`-pairs there are no six incomparable `C`-hits. -/
theorem Welt.neun (w : Welt f A B C) {X : Finset (Fin n)} (le : X.card ≤ 9) (hb : 6 ≤ anz f X B)
    {F : Finset (Finset (Fin n))} (six : 6 ≤ F.card)
    (hF : ∀ x ∈ F, f x = some C ∧ x ⊆ X ∧ (x.card = 2 ∨ x.card = 4 ∨ x.card = 6))
    (anti : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ¬ x ⊆ y) : False := by
  obtain ⟨Y, XY, nine⟩ := w.neunmenge le
  obtain ⟨F', sub, six⟩ := exists_subset_card_eq six
  obtain ⟨s, hs⟩ := w.R.neuner Y nine
  rcases w.farbe s with rfl | rfl | rfl
  · exact hs (gesperrt_paare Subset.rfl (by omega) (by have := (w.mehr Y nine).1; omega))
  · exact hs (gesperrt_paare XY (by omega) hb)
  · refine hs ⟨F', six, fun x hx => ?_, fun x hx y hy => anti x (sub hx) y (sub hy)⟩
    obtain ⟨a, b, c⟩ := hF x (sub hx)
    exact ⟨a, Finset.ssubset_iff_subset_ne.mpr ⟨b.trans XY, fun e => by rw [e] at c; omega⟩, c⟩

theorem Welt.nicht_beide (w : Welt f A B C) {X : Finset (Fin n)} (le : X.card ≤ 9)
    (hb : 6 ≤ anz f X B) : anz f X C ≤ 5 := by
  by_contra q
  refine w.neun le hb (F := (X.powersetCard 2).filter fun Q => f Q = some C)
    (show 6 ≤ anz f X C by omega) (fun x hx => ?_) fun x hx y hy ne le => ?_
  · obtain ⟨a, b⟩ := mem_filter.mp hx
    exact ⟨b, (mem_powersetCard.mp a).1, .inl (mem_powersetCard.mp a).2⟩
  · have a := (mem_powersetCard.mp (mem_filter.mp hx).1).2
    have b := (mem_powersetCard.mp (mem_filter.mp hy).1).2
    exact ne (eq_of_subset_of_card_le le (by omega))

theorem Welt.sechser (w : Welt f A B C) {T : Finset (Fin n)} (six : T.card = 6)
    (ha : 6 ≤ anz f T A) (hb : 6 ≤ anz f T B) : f T = some C := by
  obtain ⟨r, ra, rb, h⟩ := w.R.sechser T six A B w.ab (gesperrt_paare Subset.rfl (by omega) ha)
    (gesperrt_paare Subset.rfl (by omega) hb)
  rcases w.farbe r with rfl | rfl | rfl
  · exact absurd rfl ra
  · exact absurd rfl rb
  · exact h

/-! ### Counting -/

/-- Every pair has one of the three colours. -/
theorem Welt.summe (w : Welt f A B C) (X : Finset (Fin n)) :
    anz f X A + anz f X B + anz f X C = X.card.choose 2 := by
  classical
  have dis {s t : Fin 3} (st : s ≠ t) : Disjoint ((X.powersetCard 2).filter fun Q => f Q = some s)
      ((X.powersetCard 2).filter fun Q => f Q = some t) :=
    disjoint_left.mpr fun Q a b => st (Option.some.inj
      ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2))
  rw [← card_powersetCard]
  unfold Neuner.anz
  rw [← card_union_of_disjoint (dis w.ab), ← card_union_of_disjoint
    (disjoint_union_left.mpr ⟨dis w.ac, dis w.bc⟩)]
  congr 1
  ext Q
  simp only [mem_union, mem_filter]
  constructor
  · rintro ((h | h) | h) <;> exact h.1
  · intro h
    obtain ⟨t, ht⟩ := w.R.paare Q (mem_powersetCard.mp h).2
    rcases w.farbe t with rfl | rfl | rfl
    · exact .inl (.inl ⟨h, ht⟩)
    · exact .inl (.inr ⟨h, ht⟩)
    · exact .inr ⟨h, ht⟩

theorem Welt.grade (w : Welt f A B C) {X : Finset (Fin n)} {x : Fin n} (hx : x ∉ X) :
    (nb f A X x).card + (nb f B X x).card + (nb f C X x).card = X.card := by
  classical
  have dis {s t : Fin 3} (st : s ≠ t) : Disjoint (nb f s X x) (nb f t X x) :=
    disjoint_left.mpr fun Q a b => st (Option.some.inj
      ((mem_nb.mp a).2.2.symm.trans (mem_nb.mp b).2.2))
  rw [← card_union_of_disjoint (dis w.ab), ← card_union_of_disjoint
    (disjoint_union_left.mpr ⟨dis w.ac, dis w.bc⟩)]
  congr 1
  ext y
  simp only [mem_union, mem_nb]
  constructor
  · rintro ((h | h) | h) <;> exact h.1
  · intro h
    have xy : x ≠ y := fun e => hx (e ▸ h)
    obtain ⟨t, ht⟩ := w.R.paare {x, y} (card_pair xy)
    rcases w.farbe t with rfl | rfl | rfl
    · exact .inl (.inl ⟨h, xy, ht⟩)
    · exact .inl (.inr ⟨h, xy, ht⟩)
    · exact .inr ⟨h, xy, ht⟩

theorem nb_mono {X Y : Finset (Fin n)} (h : X ⊆ Y) (x : Fin n) : nb f t X x ⊆ nb f t Y x :=
  filter_subset_filter _ h

theorem anz_dazu {X : Finset (Fin n)} {x : Fin n} (hx : x ∉ X) :
    anz f (insert x X) t = anz f X t + (nb f t X x).card := by
  classical
  rw [Neuner.anz_ohne (insert x X) t x, erase_insert hx]
  congr 1
  unfold Neuner.grad
  symm
  refine card_bij (fun y _ => {x, y}) (fun y hy => ?_) (fun y hy z hz e => ?_) fun Q hQ => ?_
  · obtain ⟨yX, a⟩ := mem_nb.mp hy
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, card_pair a.1⟩, a.2, mem_insert_self _ _⟩
    exact insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr (mem_insert_of_mem yX))
  · have h : y ∈ ({x, z} : Finset (Fin n)) := e ▸ mem_insert_of_mem (mem_singleton_self _)
    rcases mem_insert.mp h with h | h
    · exact absurd h.symm (mem_nb.mp hy).2.1
    · exact mem_singleton.mp h
  · obtain ⟨hQ, col, xQ⟩ := mem_filter.mp hQ
    obtain ⟨sub, two⟩ := mem_powersetCard.mp hQ
    obtain ⟨y, hy⟩ := card_eq_one.mp (by rw [card_erase_of_mem xQ, two] : (Q.erase x).card = 1)
    have e : Q = {x, y} := by rw [← insert_erase xQ, hy]
    have yQ : y ∈ Q.erase x := hy ▸ mem_singleton_self _
    obtain ⟨yx, yQ⟩ := mem_erase.mp yQ
    refine ⟨y, mem_nb.mpr ⟨?_, Ne.symm yx, e ▸ col⟩, e.symm⟩
    rcases mem_insert.mp (sub yQ) with h | h
    · exact absurd h yx
    · exact h

/-- Pairs inside two disjoint sets and between them. -/
theorem anz_union {U V : Finset (Fin n)} (dis : Disjoint U V) :
    anz f (U ∪ V) t = anz f U t + ∑ v ∈ V, (nb f t U v).card + anz f V t := by
  classical
  induction V using Finset.induction_on with
  | empty =>
    have : anz f ∅ t = 0 := by simp [Neuner.anz]
    simp [this]
  | insert v V hv ih =>
    obtain ⟨vU, dis⟩ := disjoint_insert_right.mp dis
    have e : nb f t (U ∪ V) v = nb f t U v ∪ nb f t V v := filter_union _ _ _
    have d : Disjoint (nb f t U v) (nb f t V v) := disjoint_filter_filter dis
    rw [union_insert, anz_dazu (by simp [vU, hv]), ih dis, sum_insert hv, anz_dazu hv, e,
      card_union_of_disjoint d]
    omega

theorem mem_paare {X : Finset (Fin n)} {x y : Fin n} (hx : x ∈ X) (hy : y ∈ X)
    (a : Adj f t x y) : {x, y} ∈ (X.powersetCard 2).filter fun Q => f Q = some t :=
  mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hx (singleton_subset_iff.mpr hy),
    card_pair a.1⟩, a.2⟩

theorem unab_of {X : Finset (Fin n)} (h : anz f X t = 0) : Unab f t X := fun _ hx _ hy a =>
  notMem_empty _ (card_eq_zero.mp h ▸ mem_paare hx hy a)

theorem anz_of {X : Finset (Fin n)} (h : Unab f t X) : anz f X t = 0 := by
  refine card_eq_zero.mpr (eq_empty_of_forall_notMem fun Q hQ => ?_)
  obtain ⟨hQ, col⟩ := mem_filter.mp hQ
  obtain ⟨sub, two⟩ := mem_powersetCard.mp hQ
  obtain ⟨x, y, xy, rfl⟩ := card_eq_two.mp two
  exact h x (sub (mem_insert_self _ _)) y (sub (mem_insert_of_mem (mem_singleton_self _))) ⟨xy, col⟩

/-- If four points never contain two pairs of the colour, there is at most one. -/
theorem wenig {S : Finset (Fin n)} (four : 4 ≤ S.card)
    (h : ∀ V ⊆ S, V.card = 4 → anz f V t ≤ 1) : anz f S t ≤ 1 := by
  classical
  by_contra q
  obtain ⟨P, hP, Q, hQ, ne⟩ := one_lt_card.mp (show 1 < anz f S t by omega)
  obtain ⟨hP, cP⟩ := mem_filter.mp hP
  obtain ⟨hQ, cQ⟩ := mem_filter.mp hQ
  obtain ⟨sP, tP⟩ := mem_powersetCard.mp hP
  obtain ⟨sQ, tQ⟩ := mem_powersetCard.mp hQ
  obtain ⟨V, a, b, c⟩ := exists_subsuperset_card_eq (union_subset sP sQ)
    ((card_union_le P Q).trans (by omega)) four
  have := h V b c
  refine absurd (one_lt_card.mpr ⟨P, ?_, Q, ?_, ne⟩) (not_lt.mpr this)
  · exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_union_left.trans a, tP⟩, cP⟩
  · exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_union_right.trans a, tQ⟩, cQ⟩

theorem Welt.elf (w : Welt f A B C) {S : Finset (Fin n)} (h : anz f S t ≤ 1) : S.card ≤ 10 := by
  obtain ⟨I, -, ind, le⟩ := ausduennen (f := f) (t := t) S
  have := w.hoch t I I Subset.rfl ind
  omega

/-- If every part has a point with at most one neighbour, half of the points are independent. -/
theorem haelfte : ∀ (s : ℕ) (W : Finset (Fin n)), Hoch f t W s →
    (∀ V ⊆ W, V.Nonempty → ∃ v ∈ V, (nb f t V v).card ≤ 1) → W.card ≤ 2*s := by
  classical
  intro s
  induction s with
  | zero =>
    intro W h _
    by_contra q
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < W.card by omega)
    have := h {x} (singleton_subset_iff.mpr hx) fun a ha b hb e =>
      e.ne ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)
    simp at this
  | succ s ih =>
    intro W h k
    rcases W.eq_empty_or_nonempty with rfl | ne
    · simp
    obtain ⟨v, vW, hv⟩ := k W Subset.rfl ne
    have := ih _ (h.weg vW) fun V hV => k V (hV.trans sdiff_subset)
    have := card_weg (f := f) (t := t) (W := W) (v := v)
    omega

end Kern.Dritt
