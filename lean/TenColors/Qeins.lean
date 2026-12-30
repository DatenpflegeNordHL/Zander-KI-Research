/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.Qzwei

open Finset
namespace Kern
open Q

def LokalZehn : Prop :=
  ∀ (g : Paint 10) (o : Orders 10) (G : Fin 10 → Finset (Fin 5)), Total o →
    (∀ W, Rules g W) → (∀ v, (G v).card = 2) →
    (∀ Y : Finset (Fin 10), (Y.card = 2 ∧ g Y = none) ∨ (Y.card = 7 ∧ Block g Y) →
      ∀ u ∉ Y, ∃ i, ∀ v ∈ Y, i ∈ G v ∧ o i u v) → False

def LokalD77 : Prop :=
  ∀ (g : Paint 77) (M : Finset (Finset (Fin 77))), M.card ≤ 5 →
    (∀ X ∈ M, X.card = 2) →
    (∀ W, (∀ X ∈ M, ¬ X ⊆ W) → Rules g W) →
    700 ≤ (((univ.powersetCard 2).filter fun X => g X = none) ∪ M).card

namespace Q
variable {d n k r : ℕ} {c : Finset (Fin d) → Fin k} {P L H : Finset (Fin k)}
  {t : Fin k} {p : Fin 5 → Equiv.Perm (Fin d)}

/-- Mark a pair of each minimal lower T-hit in the selected coordinates. -/
theorem Fall.marks (h : Fall r c P L H) (tl : t ∈ L) (th : t ∈ H) (e : Fin n ↪ Fin d) :
    ∃ M : Finset (Finset (Fin n)), M.card ≤ 5 ∧ (∀ X ∈ M, X.card = 2) ∧
      ∀ W, (∀ X ∈ M, ¬ X ⊆ W) → Clean c t e W := by
  let S := (univ : Finset (Finset (Fin n))).filter fun X => Stelle X ∧ c (X.map e) = t
  let A := S.filter fun X => ∀ Y ∈ S, ¬ Y ⊂ X
  have info {X} (m : X ∈ A) : Stelle X ∧ c (X.map e) = t :=
    (mem_filter.mp (mem_filter.mp m).1).2
  have small : A.card ≤ 5 := by
    by_contra! big
    obtain ⟨F, sub, cf⟩ := exists_subset_card_eq (show 6 ≤ A.card from big)
    refine h.st.beide t tl th ⟨F.image (·.map e),
      by rw [card_image_of_injective _ (map_injective e), cf], ?_, ?_⟩
    · intro Z hz
      obtain ⟨X, hx, rfl⟩ := mem_image.mp hz
      obtain ⟨size, eq⟩ := info (sub hx)
      unfold Stelle at size
      exact ⟨eq, h.op (by rw [card_map]; omega) (by rw [card_map]; omega)⟩
    · intro X hx Y hy ne le
      obtain ⟨U, hu, rfl⟩ := mem_image.mp (mem_coe.mp hx)
      obtain ⟨V, hv, rfl⟩ := mem_image.mp (mem_coe.mp hy)
      exact (mem_filter.mp (sub hv)).2 U (mem_filter.mp (sub hu)).1
        (map_ssubset_map.mp (Finset.ssubset_iff_subset_ne.mpr ⟨le, ne⟩))
  have pick : ∀ X : Finset (Fin n), ∃ Y ⊆ X, X ∈ A → Y.card = 2 := by
    intro X
    by_cases m : X ∈ A
    · have sz := (info m).1
      unfold Stelle at sz
      obtain ⟨Y, xy, cy⟩ := exists_subset_card_eq (show 2 ≤ X.card by omega)
      exact ⟨Y, xy, fun _ => cy⟩
    · exact ⟨X, Subset.refl _, fun hm => (m hm).elim⟩
  choose edge sub two using pick
  refine ⟨A.image edge, card_image_le.trans small, ?_, ?_⟩
  · intro Y hy
    obtain ⟨X, hx, rfl⟩ := mem_image.mp hy
    exact two X hx
  · intro W unmarked X xw size eq
    obtain ⟨Y, hy, min⟩ := exists_min_image (S.filter (· ⊆ X)) card
      ⟨X, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, size, eq⟩, Subset.refl _⟩⟩
    obtain ⟨ys, yx⟩ := mem_filter.mp hy
    have ya : Y ∈ A := mem_filter.mpr ⟨ys, fun Z zs zy =>
      (not_lt_of_ge (min Z (mem_filter.mpr ⟨zs, zy.subset.trans yx⟩))) (card_lt_card zy)⟩
    exact unmarked _ (mem_image_of_mem edge ya) ((sub Y).trans (yx.trans xw))

def newEdges (c : Finset (Fin d) → Fin k) (L : Finset (Fin k)) (e : Fin n ↪ Fin d) :=
  (univ.powersetCard 2).filter fun X => c (X.map e) ∉ L

theorem Fall.lower77 (h : Fall r c P L H) (one : L ∩ H = {t})
    (low : LokalD77) (e : Fin 77 ↪ Fin d) : 700 ≤ (newEdges c L e).card + 5 := by
  obtain ⟨tl, th⟩ := mem_inter.mp (show t ∈ L ∩ H by simp [one])
  obtain ⟨a, s⟩ := sides h.cl tl
  obtain ⟨M, small, two, clean⟩ := h.marks tl th e
  have bound := low (paint c a e) M small two fun W ok => h.rules s one (clean W ok)
  refine bound.trans ((card_le_card (t := newEdges c L e ∪ M) (union_subset ?_ subset_union_right)).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left small _)))
  intro X hx
  by_cases xm : X ∈ M
  · exact mem_union_right _ xm
  obtain ⟨pair, none⟩ := mem_filter.mp hx
  have size := (mem_powersetCard.mp pair).2
  have ok := clean X fun Y hy yx => xm ((eq_of_subset_of_card_le yx
    (by rw [size, two Y hy])) ▸ hy)
  exact mem_union_left _ (mem_filter.mpr ⟨pair, (s.fresh (ok X (Subset.refl _) (.inl size))).mp none⟩)

def wrong (p : Fin 5 → Equiv.Perm (Fin d)) (x y : Fin d) : Finset (Fin 5) :=
  univ.filter fun i => p i x < p i y

/-- Only the upper side is cleaned. The centre is outside the ten
neighbours. Its position enters the local test only through the sets G. -/
theorem Fall.incoming (h : Fall r c P L H) (one : L ∩ H = {t})
    (ten : LokalZehn) (hp : Covers p c t) (x : Fin d) (e : Fin 10 ↪ Fin d)
    (clean : ∀ X : Finset (Fin 10), Offen (X.map e) → dual c (X.map e) ≠ t)
    (edges : ∀ u, x ≠ e u ∧ c {x, e u} ∉ L ∧ (wrong p x (e u)).card ≤ 2) : False := by
  obtain ⟨a, s⟩ := sides h.ch (mem_inter.mp (show t ∈ L ∩ H by simp [one])).2
  have ok (W : Finset (Fin 10)) : Clean (dual c) t e W := by
    intro X _ size
    unfold Stelle at size
    exact clean X (h.op (by rw [card_map]; omega) (by rw [card_map]; omega))
  have pad (u) : ∃ J : Finset (Fin 5), wrong p x (e u) ⊆ J ∧ J.card = 2 := by
    obtain ⟨J, sub, _, size⟩ := exists_subsuperset_card_eq (subset_univ _)
      (edges u).2.2 (by rw [card_univ, Fintype.card_fin]; omega)
    exact ⟨J, sub, size⟩
  choose G sub size using pad
  refine ten (paint (dual c) a e) (pull p e) G (pull_total _ _)
    (fun W => h.flip.rules s (by rwa [inter_comm]) (ok W)) size ?_
  intro Y test u out
  have hi : Test (dual c) H t (Y.map e) := by
    rcases test with ⟨cy, y⟩ | ⟨cy, y⟩
    · exact .inl ⟨by rw [card_map, cy], (s.fresh (ok Y Y (Subset.refl _) (.inl cy))).mp y⟩
    · exact .inr ⟨by rw [card_map, cy], h.flip.blocked s (by omega) (ok Y) y⟩
  have lo : Test c L t {x, e u} := .inl ⟨card_pair (edges u).1, (edges u).2.1⟩
  have dis : Disjoint ({x, e u} : Finset (Fin d)) (Y.map e) := by
    refine disjoint_left.mpr ?_
    intro z hz zy
    obtain ⟨v, vy, rfl⟩ := mem_map.mp zy
    rcases mem_insert.mp hz with eq | m
    · exact (edges v).1 eq.symm
    · exact out (e.injective (mem_singleton.mp m) ▸ vy)
  obtain ⟨i, sep⟩ := h.sep one hp lo hi dis
  exact ⟨i, fun v vy =>
    ⟨sub v (mem_filter.mpr ⟨mem_univ _, sep x (by simp) _ (mem_map_of_mem e vy)⟩),
      sep (e u) (by simp) _ (mem_map_of_mem e vy)⟩⟩

/-- Each pair has a majority-later endpoint. -/
theorem later (p : Fin 5 → Equiv.Perm (Fin d)) (x y : Fin d) :
    (wrong p x y).card ≤ 2 ∨ (wrong p y x).card ≤ 2 := by
  have dis : Disjoint (wrong p x y) (wrong p y x) :=
    disjoint_left.mpr fun _ hx hy => lt_asymm (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have bound := card_le_univ (wrong p x y ∪ wrong p y x)
  rw [card_union_of_disjoint dis, Fintype.card_fin] at bound
  omega

theorem Fall.upper77 (h : Fall r c P L H) (one : L ∩ H = {t})
    (ten : LokalZehn) (hp : Covers p c t) (e : Fin 77 ↪ Fin d)
    (clean : ∀ X : Finset (Fin 77), Offen (X.map e) → dual c (X.map e) ≠ t) :
    (newEdges c L e).card ≤ 9 * 77 := by
  classical
  let E := newEdges c L e
  have orient : ∀ X, ∃ x y : Fin 77, X ∈ E →
      x ≠ y ∧ X = {x,y} ∧ (wrong p (e x) (e y)).card ≤ 2 := by
    intro X
    by_cases m : X ∈ E
    · obtain ⟨u, v, ne, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp (mem_filter.mp m).1).2
      rcases later p (e u) (e v) with a | b
      · exact ⟨u, v, fun _ => ⟨ne, rfl, a⟩⟩
      · exact ⟨v, u, fun _ => ⟨ne.symm, pair_comm _ _, b⟩⟩
    · exact ⟨0, 0, fun a => (m a).elim⟩
  choose x y info using orient
  refine le_trans (b := 9 * (univ : Finset (Fin 77)).card) ?_ (by simp)
  refine card_le_mul_card_image_of_maps_to (f := x) (fun _ _ => mem_univ _) 9 ?_
  intro z _
  let F := E.filter fun X => x X = z
  have data {X} (m : X ∈ F) : z ≠ y X ∧ X = {z, y X} ∧
      (wrong p (e z) (e (y X))).card ≤ 2 := by
    obtain ⟨m, eq⟩ := mem_filter.mp m
    rw [← eq]; exact info X m
  have cy : (F.image y).card = F.card := card_image_iff.mpr fun X hx Y hy eq => by
    exact (data hx).2.1.trans ((congrArg (fun v => ({z,v} : Finset (Fin 77))) eq).trans
      (data hy).2.1.symm)
  by_contra! big
  change 9 < F.card at big
  obtain ⟨a, sub⟩ := select (show 10 ≤ (F.image y).card by omega)
  refine h.incoming one ten hp (e z) (a.trans e) ?_ ?_
  · intro X ox
    simpa only [map_map] using clean (X.map a) (by rwa [map_map])
  · intro u
    obtain ⟨X, m, eq⟩ := mem_image.mp (sub univ (mem_map_of_mem a (mem_univ u)))
    change e z ≠ e (a u) ∧ c {e z, e (a u)} ∉ L ∧ (wrong p (e z) (e (a u))).card ≤ 2
    rw [← eq]
    obtain ⟨ne, pair, w⟩ := data m
    refine ⟨e.injective.ne ne, ?_, w⟩
    have old := (mem_filter.mp (mem_filter.mp m).1).2
    rw [pair, map_insert, map_singleton] at old
    exact old

/-- 700 ≤ |E| + 5 ≤ 9 * 77 + 5 = 698. -/
theorem Fall.eins (h : Fall r c P L H) (one : (L ∩ H).card = 1) (big : 82 ≤ d)
    (ten : LokalZehn) (low : LokalD77) : False := by
  obtain ⟨t, eq⟩ := card_eq_one.mp one
  obtain ⟨tl, th⟩ := mem_inter.mp (show t ∈ L ∩ H by simp [eq])
  obtain ⟨V, _, cv, clean⟩ := clear_set h.st.spiegel th tl univ (n := 77)
    (by rw [card_univ, Fintype.card_fin]; omega)
  obtain ⟨e, sub⟩ := select cv.ge
  obtain ⟨p, hp⟩ := h.st.anker_ordnungen tl th
  have a := h.lower77 eq low e
  have b := h.upper77 eq ten (p := p) hp e (fun X => clean _ (sub X))
  omega

end Q

theorem q_eins (ten : LokalZehn) (low : LokalD77) {q : ℕ} (big : 20 ≤ q)
    (prev : ∀ i, 4 ≤ i → i < q → ∀ s, Aus (i+2) (4*i+2) 3 3 s) :
    Aus (q+2) (4*q+2) 3 3 1 := by
  intro k c P L H st cp cl ch one
  exact (q_fall (by omega) prev st cp cl ch).eins one (by omega) ten low

/-- Only disjoint lists remain unbounded. For one common anchor the
remaining interval is 9 through 21 colours, inclusive. -/
theorem formel_qrest (lokal : Lokal17) (zwei : LokalZwei) (ten : LokalZehn) (low : LokalD77)
    (null : ∀ j, 9 ≤ j → Aus j (4*j-6) 3 3 0)
    (eins : ∀ j, 9 ≤ j → j ≤ 21 → Aus j (4*j-6) 3 3 1) (k : ℕ) :
    IsLeast (dimensionen k 5) (4*k) ∧ IsLeast (dimensionen k 6) (4*k) := by
  refine formel_drei ?_ k
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro four s
    rcases (by omega : q = 4 ∨ q = 5 ∨ q = 6 ∨ 7 ≤ q) with rfl | rfl | rfl | big
    · exact q_sechs s
    · exact q_sieben lokal s
    · exact q_acht lokal s
    have prev (i) (hi : 4 ≤ i) (lt : i < q) := ih i lt hi
    rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ 3 < s) with
      rfl | rfl | rfl | rfl | large
    · rw [show 4*q+2 = 4*(q+2)-6 by omega]
      exact null _ (by omega)
    · by_cases b : 20 ≤ q
      · exact q_eins ten low b prev
      rw [show 4*q+2 = 4*(q+2)-6 by omega]
      exact eins _ (by omega) (by omega)
    · exact q_zwei zwei big prev
    · exact q_drei four (voll_vor_Q prev (q-1) (by omega))
    · exact .leer (by omega)

/-- The version with the small SAT instances in place of the twenty-point exclusion. -/
theorem formel_qsat (lokal : Lokal17) (sat : ZertifikateZwei) (ten : LokalZehn) (low : LokalD77)
    (null : ∀ j, 9 ≤ j → Aus j (4*j-6) 3 3 0)
    (eins : ∀ j, 9 ≤ j → j ≤ 21 → Aus j (4*j-6) 3 3 1) (k : ℕ) :
    IsLeast (dimensionen k 5) (4*k) ∧ IsLeast (dimensionen k 6) (4*k) :=
  formel_qrest lokal (lokalZwei_von sat) ten low null eins k

end Kern
