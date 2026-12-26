/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import FixedGap.Extremal
import FixedGap.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-! Section 4 of the article: replacing one point in many sets at once. -/

open Finset Reduction Stack
namespace Abstand
variable {r k : ℕ}

/-- Number of points that complete A to a set of color b. -/
def ersatzZahl (c : Cube r → Fin k) (A : Cube r) (b : Fin k) : ℕ :=
  (univ.filter fun y => y ∉ A ∧ c (insert y A) = b).card

/-- Some point of x can be replaced in at least r/J ways without changing the color. -/
def Gut (c : Cube r → Fin k) (J : ℕ) (x : Cube r) : Prop :=
  ∃ p ∈ x, r ≤ J * ersatzZahl c (x.erase p) (c x)

instance (c : Cube r → Fin k) (J : ℕ) : DecidablePred (Gut c J) := fun x => by
  unfold Gut; infer_instance

theorem bildCongr {σ τ : Equiv.Perm (Fin r)} {E : Cube r} (h : ∀ x ∈ E, σ x = τ x) :
    bild σ E = bild τ E := by
  simp only [bild, map_eq_image]
  exact image_congr fun x hx => h x hx

theorem bildMul (σ τ : Equiv.Perm (Fin r)) (E : Cube r) :
    bild (σ * τ) E = bild σ (bild τ E) := by
  simp only [bild, map_map]; rfl

theorem bildCard (σ : Equiv.Perm (Fin r)) (E : Cube r) : (bild σ E).card = E.card :=
  card_map _

theorem bildTausch (σ : Equiv.Perm (Fin r)) {e : Cube r} {p q : Fin r} (hp : p ∈ e)
    (hq : q ∉ e) :
    bild (σ * Equiv.swap p q) e = insert (σ q) (bild σ (e.erase p)) := by
  have h : bild (σ * Equiv.swap p q) (e.erase p) = bild σ (e.erase p) :=
    bildCongr fun x hx => by
      have a := mem_erase.mp hx
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne a.1 (fun h => hq (by rw [← h]; exact a.2))]
  rw [← h]
  conv_lhs => rw [← insert_erase hp]
  simp only [bild, map_insert]
  simp

theorem transitiv {E F : Cube r} (h : E.card = F.card) :
    ∃ τ : Equiv.Perm (Fin r), bild τ E = F := by
  let e : {x // x ∈ E} ≃ {x // x ∈ F} := Fintype.equivOfCardEq (by simpa using h)
  refine ⟨e.extendSubtype, eq_of_subset_of_card_le ?_ (by rw [bildCard, h])⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
  exact e.extendSubtype_mem x hx

/-- The frequency of an event depends only on the size of the edge. -/
theorem zahlGleich (P : Cube r → Prop) [DecidablePred P] {E F : Cube r}
    (h : E.card = F.card) :
    (univ.filter fun σ => P (bild σ E)).card = (univ.filter fun σ => P (bild σ F)).card := by
  obtain ⟨τ, rfl⟩ := transitiv h
  simp only [card_filter, ← bildMul]
  exact (Equiv.sum_comp (Equiv.mulRight τ) fun σ => if P (bild σ E) then 1 else 0).symm

/-- Averaging: if for every order at most s/J of the swaps of p with a point of Q give an order
with P, then at most s · r!/(J · |Q|) orders have P. -/
theorem mittelung (Q : Finset (Fin r)) (p : Fin r) (P : Equiv.Perm (Fin r) → Prop)
    [DecidablePred P] (J s : ℕ)
    (h : ∀ σ, J * (Q.filter fun q => P (σ * Equiv.swap p q)).card ≤ s) :
    J * (Q.card * (univ.filter P).card) ≤ r.factorial * s := by
  have u := umordnen Q (Equiv.swap p) (fun σ => if P σ then 1 else 0)
  simp only [← card_filter, smul_eq_mul] at u
  rw [← u, mul_sum]
  refine (sum_le_card_nsmul _ _ s fun σ _ => h σ).trans ?_
  simp [Fintype.card_perm]

theorem paar (c : Cube r → Fin k) (J : ℕ) {T e F : Cube r} (he : e ⊆ T) (hF : F ⊆ T)
    {p : Fin r} (hp : p ∈ e) (pF : p ∉ F) :
    J * ((univ \ T).card * (univ.filter fun σ : Equiv.Perm (Fin r) =>
      ¬ Gut c J (bild σ e) ∧ c (bild σ e) = c (bild σ F)).card) ≤ r.factorial * r := by
  refine mittelung _ p _ J r fun σ => ?_
  set A := bild σ (e.erase p) with hA
  have ne {q} (hq : q ∈ univ \ T) : q ∉ e ∧ q ∉ F ∧ σ q ∉ A := by
    have hq := (mem_sdiff.mp hq).2
    refine ⟨fun h => hq (he h), fun h => hq (hF h), fun h => hq (he ?_)⟩
    obtain ⟨x, hx, e⟩ := mem_map.mp h
    exact σ.injective e ▸ (mem_erase.mp hx).2
  have fest {q} (hq : q ∈ univ \ T) : bild (σ * Equiv.swap p q) F = bild σ F :=
    bildCongr fun x hx => by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (fun h => pF (by rw [← h]; exact hx))
        (fun h => (ne hq).2.1 (by rw [← h]; exact hx))]
  set S := (univ \ T).filter fun q => ¬ Gut c J (bild (σ * Equiv.swap p q) e) ∧
    c (bild (σ * Equiv.swap p q) e) = c (bild (σ * Equiv.swap p q) F) with hS
  have inS {q} (h : q ∈ S) : q ∈ univ \ T ∧ ¬ Gut c J (insert (σ q) A) ∧
      c (insert (σ q) A) = c (bild σ F) := by
    obtain ⟨a, b, d⟩ := mem_filter.mp h
    rw [bildTausch σ hp (ne a).1] at b d
    rw [fest a] at d
    exact ⟨a, b, d⟩
  rcases S.eq_empty_or_nonempty with h | ⟨q, hq⟩
  · simp [h]
  · obtain ⟨a, b, d⟩ := inS hq
    have klein : J * ersatzZahl c A (c (insert (σ q) A)) < r := by
      by_contra! g
      exact b ⟨σ q, mem_insert_self _ _, by rwa [erase_insert (ne a).2.2]⟩
    refine (Nat.mul_le_mul_left J ?_).trans klein.le
    rw [← card_map σ.toEmbedding]
    refine card_le_card fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
    obtain ⟨a', _, d'⟩ := inS hx
    exact mem_filter.mpr ⟨mem_univ _, (ne a').2.2, d'.trans d.symm⟩

/-- For each order: bad edges have a color of their own or have a partner. -/
theorem einzeln (c : Cube r → Fin k) (J i : ℕ) (T : Cube r) (σ : Equiv.Perm (Fin r)) :
    ((T.powersetCard i).filter fun e => ¬ Gut c J (bild σ e)).card ≤
      (farben c i (bild σ T)).card + ∑ e ∈ T.powersetCard i, ((T.powersetCard i).filter
        fun F => F ≠ e ∧ ¬ Gut c J (bild σ e) ∧ c (bild σ e) = c (bild σ F)).card := by
  set P := T.powersetCard i with hP
  let U := P.filter fun e => ∀ F ∈ P, F ≠ e → c (bild σ e) ≠ c (bild σ F)
  let N := fun e => P.filter
    fun F => F ≠ e ∧ ¬ Gut c J (bild σ e) ∧ c (bild σ e) = c (bild σ F)
  have hU : U.card ≤ (farben c i (bild σ T)).card := by
    refine card_le_card_of_injOn (fun e => c (bild σ e)) ?_ ?_
    · intro e he
      have h := mem_powersetCard.mp (mem_filter.mp he).1
      exact mem_image_of_mem c (mem_powersetCard.mpr
        ⟨map_subset_map.mpr h.1, (bildCard σ e).trans h.2⟩)
    · intro e he F hF h
      by_contra ne
      exact (mem_filter.mp he).2 F (mem_filter.mp hF).1 (Ne.symm ne) h
  have sub : (P.filter fun e => ¬ Gut c J (bild σ e)) ⊆
      U ∪ P.filter fun e => 0 < (N e).card := by
    intro e he
    obtain ⟨he, bad⟩ := mem_filter.mp he
    by_cases h : e ∈ U
    · exact mem_union_left _ h
    · refine mem_union_right _ (mem_filter.mpr ⟨he, ?_⟩)
      have : ∃ F ∈ P, F ≠ e ∧ c (bild σ e) = c (bild σ F) := by
        by_contra! g
        exact h (mem_filter.mpr ⟨he, g⟩)
      obtain ⟨F, hF, ne, eq⟩ := this
      exact card_pos.mpr ⟨F, mem_filter.mpr ⟨hF, ne, bad, eq⟩⟩
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add hU ?_))
  rw [card_filter]
  refine sum_le_sum fun e _ => ?_
  change _ ≤ (N e).card
  split_ifs <;> omega

theorem schlechtRoh (c : Cube r → Fin k) (sp : Sparsam c) {J i t : ℕ} (hi : 2 ≤ i)
    (it : i ≤ t) (tr : 2 * t ≤ r) (r0 : t < r) {E : Cube r} (hE : E.card = i) :
    J * ((univ.filter fun σ => ¬ Gut c J (bild σ E)).card * t.choose i) ≤
      J * (6 * t * r.factorial) + t.choose i * (t.choose i * (2 * r.factorial)) := by
  have hT : (pos r t).card = t := by
    have : pos r t = (univ : Finset (Fin t)).map (Fin.castLEEmb r0.le) := by
      ext x
      simp only [pos, mem_filter, mem_univ, true_and, mem_map]
      exact ⟨fun h => ⟨⟨x.val, h⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.isLt⟩
    rw [this, card_map, card_univ, Fintype.card_fin]
  set T := pos r t
  set P := T.powersetCard i with hP
  have cP : P.card = t.choose i := by rw [hP, card_powersetCard, hT]
  have left : (univ.filter fun σ => ¬ Gut c J (bild σ E)).card * t.choose i =
      ∑ σ, (P.filter fun e => ¬ Gut c J (bild σ e)).card := by
    simp only [card_filter]
    rw [sum_comm, ← cP, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun e he => ?_
    simp only [← card_filter]
    exact zahlGleich (fun x => ¬ Gut c J x) (hE.trans (mem_powersetCard.mp he).2.symm)
  have right : ∑ σ : Equiv.Perm (Fin r), ∑ e ∈ P, (P.filter fun F => F ≠ e ∧
        ¬ Gut c J (bild σ e) ∧ c (bild σ e) = c (bild σ F)).card =
      ∑ e ∈ P, ∑ F ∈ P, (univ.filter fun σ : Equiv.Perm (Fin r) => F ≠ e ∧
        ¬ Gut c J (bild σ e) ∧ c (bild σ e) = c (bild σ F)).card := by
    simp only [card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun e _ => sum_comm
  have cell : ∀ e ∈ P, ∀ F ∈ P, J * (univ.filter fun σ : Equiv.Perm (Fin r) => F ≠ e ∧
        ¬ Gut c J (bild σ e) ∧ c (bild σ e) = c (bild σ F)).card ≤ 2 * r.factorial := by
    intro e he F hF
    by_cases ne : F = e
    · simp [ne]
    obtain ⟨he, ce⟩ := mem_powersetCard.mp he
    obtain ⟨hF, cF⟩ := mem_powersetCard.mp hF
    obtain ⟨p, hp, pF⟩ : ∃ p ∈ e, p ∉ F := by
      by_contra! g
      exact ne (eq_of_subset_of_card_le g (by omega)).symm
    have h := paar c J he hF hp pF
    have cQ : (univ \ T).card = r - t := by
      rw [card_sdiff_of_subset (subset_univ _), hT, card_univ, Fintype.card_fin]
    rw [cQ] at h
    simp only [ne_eq, ne, not_false_eq_true, true_and]
    set X := (univ.filter fun σ : Equiv.Perm (Fin r) =>
      ¬ Gut c J (bild σ e) ∧ c (bild σ e) = c (bild σ F)).card
    refine Nat.le_of_mul_le_mul_left (c := r - t) ?_ (by omega)
    calc (r - t) * (J * X) = J * ((r - t) * X) := by ring
      _ ≤ r.factorial * r := h
      _ ≤ r.factorial * (2 * (r - t)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have all := sum_le_sum fun σ (_ : σ ∈ univ) => einzeln c J i T σ
  rw [← left, sum_add_distrib, right] at all
  refine (Nat.mul_le_mul_left J (all.trans (Nat.add_le_add_right (sp i t hi it r0) _))).trans ?_
  rw [mul_add]
  refine Nat.add_le_add_left ?_ _
  rw [mul_sum, ← cP, ← smul_eq_mul (a := P.card)]
  refine sum_le_card_nsmul _ _ _ fun e he => ?_
  rw [mul_sum, ← smul_eq_mul (a := P.card)]
  exact sum_le_card_nsmul _ _ _ fun F hF => cell e he F hF

theorem binomGross {H i : ℕ} (hH : 0 < H) (hi : 2 ≤ i) (i7 : i ≤ 7) :
    48 * H * (5040 * 48 * 7 * H + 6) ≤ (5040 * 48 * 7 * H + 6).choose i := by
  set s := 5040 * 48 * 7 * H with hs
  have a : (s + 6 + 1 - i) ^ i ≤ i.factorial * (s + 6).choose i := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.pow_sub_le_descFactorial _ _
  have f : i.factorial ≤ 5040 := Nat.factorial_le i7
  have b : s ^ 2 ≤ (s + 6 + 1 - i) ^ i :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) hi)
  have d : s ^ 2 ≤ 5040 * (s + 6).choose i := b.trans (a.trans (Nat.mul_le_mul_right _ f))
  have e : 5040 * (48 * H * (s + 6)) ≤ s ^ 2 := by
    calc 5040 * (48 * H * (s + 6)) ≤ 5040 * (48 * H * (7 * s)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = s ^ 2 := by rw [hs]; ring
  omega

/-- For each set E of two to seven positions, the image of E is bad for a proportion of at most
1/(4H) of the orders. -/
theorem schlecht (H : ℕ) (hH : 0 < H) : ∃ J B, ∀ r, B ≤ r → ∀ k (c : Cube r → Fin k),
    Sparsam c → ∀ E : Cube r, 2 ≤ E.card → E.card ≤ 7 →
      4 * H * (univ.filter fun σ => ¬ Gut c J (bild σ E)).card ≤ r.factorial := by
  set t := 5040 * 48 * 7 * H + 6 with ht
  refine ⟨16 * H * 2 ^ t, 2 * t, fun r hr k c sp E h2 h7 => ?_⟩
  have g := binomGross hH h2 h7
  rw [← ht] at g
  have m := schlechtRoh c sp (J := 16 * H * 2 ^ t) h2 (by omega) hr (by omega) rfl
  set C := t.choose E.card
  have C2 : C ≤ 2 ^ t := Nat.choose_le_two_pow _ _
  set b := (univ.filter fun σ => ¬ Gut c (16 * H * 2 ^ t) (bild σ E)).card
  set R := r.factorial
  set Z := 2 ^ t
  have C0 : 0 < C := lt_of_lt_of_le (by positivity) g
  have Z0 : 0 < Z := by positivity
  refine Nat.le_of_mul_le_mul_left (c := 4 * Z * C) ?_ (by positivity)
  calc 4 * Z * C * (4 * H * b) = 16 * H * Z * (b * C) := by ring
    _ ≤ 16 * H * Z * (6 * t * R) + C * (C * (2 * R)) := m
    _ = 2 * (48 * H * t) * (Z * R) + 2 * C * (C * R) := by ring
    _ ≤ 2 * C * (Z * R) + 2 * C * (Z * R) := by gcongr
    _ = 4 * Z * C * R := by ring

/-! Simultaneous replacement. -/

/-- At most J colors arise from at least r/J completions of A. -/
theorem wenigeFarben (c : Cube r → Fin k) (J : ℕ) (r0 : 0 < r) (A : Cube r) :
    (univ.filter fun b => r ≤ J * ersatzZahl c A b).card ≤ J := by
  set G := univ.filter fun b => r ≤ J * ersatzZahl c A b
  refine Nat.le_of_mul_le_mul_right (c := r) ?_ r0
  calc G.card * r ≤ ∑ b ∈ G, J * ersatzZahl c A b := by
        rw [← smul_eq_mul]
        exact card_nsmul_le_sum _ _ _ fun b hb => (mem_filter.mp hb).2
    _ = J * ∑ b ∈ G, ersatzZahl c A b := by rw [mul_sum]
    _ ≤ J * r := by
        refine Nat.mul_le_mul_left _ ?_
        unfold ersatzZahl
        rw [← card_biUnion]
        · exact (card_le_univ _).trans (by simp)
        · intro a _ b _ ab
          refine disjoint_left.mpr fun y ha hb => ab ?_
          exact (mem_filter.mp ha).2.2.symm.trans (mem_filter.mp hb).2.2

/-- Color vector of a point y at the position p. -/
def vektor {M : ℕ} (c : Cube r → Fin k) (J : ℕ) (wahl : Cube r → Fin r) (u : Fin M → Fin r)
    (p : Fin M) (y : Fin r) : Cube M → Option (Fin k) := fun E =>
  if p ∈ E ∧ wahl (insert y ((E.erase p).image u)) = y ∧
      r ≤ J * ersatzZahl c ((E.erase p).image u) (c (insert y ((E.erase p).image u)))
    then some (c (insert y ((E.erase p).image u))) else none

/-- Points that may be placed at the position p. -/
def frei {M : ℕ} (u : Fin M → Fin r) (p : Fin M) : Finset (Fin r) :=
  univ.filter fun y => ∀ j, j ≠ p → u j ≠ y

theorem vektorZahl {M : ℕ} (c : Cube r → Fin k) (J : ℕ) (r0 : 0 < r) (wahl : Cube r → Fin r)
    (u : Fin M → Fin r) (p : Fin M) (S : Finset (Fin r)) :
    (S.image (vektor c J wahl u p)).card ≤ (J + 1) ^ 2 ^ M := by
  let G := fun E : Cube M => insert none ((univ.filter fun b =>
    r ≤ J * ersatzZahl c ((E.erase p).image u) b).image some)
  have sub : S.image (vektor c J wahl u p) ⊆ Fintype.piFinset G := by
    intro v hv
    obtain ⟨y, _, rfl⟩ := mem_image.mp hv
    refine Fintype.mem_piFinset.mpr fun E => ?_
    unfold vektor
    split_ifs with h
    · exact mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, h.2.2⟩))
    · exact mem_insert_self _ _
  refine (card_le_card sub).trans ?_
  rw [Fintype.card_piFinset]
  refine (prod_le_pow_card _ _ (J + 1) fun E _ => ?_).trans (by simp)
  exact (card_insert_le _ _).trans (Nat.add_le_add_right
    (card_image_le.trans (wenigeFarben c J r0 _)) 1)

theorem vektorCongr {M : ℕ} (c : Cube r → Fin k) (J : ℕ) (wahl : Cube r → Fin r)
    {u v : Fin M → Fin r} {p : Fin M} (h : ∀ j, j ≠ p → u j = v j) :
    vektor c J wahl u p = vektor c J wahl v p := by
  funext y E
  have : (E.erase p).image u = (E.erase p).image v :=
    image_congr fun j hj => h j (mem_erase.mp hj).1
  unfold vektor
  rw [this]

theorem freiCongr {M : ℕ} {u v : Fin M → Fin r} {p : Fin M} (h : ∀ j, j ≠ p → u j = v j) :
    frei u p = frei v p := by
  ext y
  simp only [frei, mem_filter, mem_univ, true_and]
  exact forall_congr' fun j => forall_congr' fun hj => by rw [h j hj]

/-- Fewer than six points with the same color vector. -/
def Knapp {M : ℕ} (c : Cube r → Fin k) (J : ℕ) (wahl : Cube r → Fin r) (u : Fin M → Fin r)
    (p : Fin M) : Prop :=
  ((frei u p).filter fun y => vektor c J wahl u p y = vektor c J wahl u p (u p)).card < 6

instance {M : ℕ} (c : Cube r → Fin k) (J : ℕ) (wahl : Cube r → Fin r) (u : Fin M → Fin r)
    (p : Fin M) : Decidable (Knapp c J wahl u p) := by unfold Knapp; infer_instance

theorem knappSelten {M : ℕ} (c : Cube r → Fin k) (J : ℕ) (r0 : 0 < r) (wahl : Cube r → Fin r)
    (a : Fin M ↪ Fin r) (p : Fin M) :
    (r - M) * (univ.filter fun σ : Equiv.Perm (Fin r) => Knapp c J wahl (σ ∘ a) p).card ≤
      r.factorial * ((J + 1) ^ 2 ^ M * 5) := by
  have cQ : (univ \ univ.map a).card = r - M := by
    rw [card_sdiff_of_subset (subset_univ _), card_map]; simp
  rw [← cQ, ← one_mul (_ * _)]
  refine mittelung _ (a p) _ 1 _ fun σ => ?_
  rw [one_mul]
  refine le_trans ?_ (Envelope.thin (frei (σ ∘ a) p) (vektor c J wahl (σ ∘ a) p) _
    (vektorZahl c J r0 wahl (σ ∘ a) p _))
  rw [← card_map σ.toEmbedding]
  refine card_le_card fun y hy => ?_
  obtain ⟨q, hq, rfl⟩ := mem_map.mp hy
  obtain ⟨hq, kn⟩ := mem_filter.mp hq
  have qa (j) : a j ≠ q := fun h =>
    (mem_sdiff.mp hq).2 (mem_map.mpr ⟨j, mem_univ _, h⟩)
  have eq : ∀ j, j ≠ p → (⇑(σ * Equiv.swap (a p) q) ∘ a) j = (σ ∘ a) j := fun j hj => by
    simp only [Function.comp, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (fun h => hj (a.injective h)) (qa j)]
  have at' : (⇑(σ * Equiv.swap (a p) q) ∘ a) p = σ q := by
    simp [Function.comp, Equiv.Perm.mul_apply]
  unfold Knapp at kn
  rw [vektorCongr c J wahl eq, freiCongr eq, at'] at kn
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun j _ h => ?_⟩, kn⟩
  exact qa j (σ.injective h)

/-- An order without failures gives the selection. -/
theorem fertig {M : ℕ} (hM : 0 < M) (c : Cube r → Fin k) (J : ℕ) (wahl : Cube r → Fin r)
    (hw : ∀ x, Gut c J x → wahl x ∈ x ∧ r ≤ J * ersatzZahl c (x.erase (wahl x)) (c x))
    (w : Fin M ↪ Fin r)
    (gut : ∀ E : Cube M, 2 ≤ E.card → E.card ≤ 7 → Gut c J (E.map w))
    (viel : ∀ p, ¬ Knapp c J wahl w p) : Auswahl c M := by
  classical
  have fuenf (p) : ∃ f : Fin 5 ↪ Fin r, (∀ j q, f j ≠ w q) ∧
      ∀ j, vektor c J wahl w p (f j) = vektor c J wahl w p (w p) := by
    have h := viel p
    unfold Knapp at h
    set S := (frei w p).filter fun y => vektor c J wahl w p y = vektor c J wahl w p (w p)
    have h5 : 5 ≤ (S.erase (w p)).card := by
      have := pred_card_le_card_erase (s := S) (a := w p)
      omega
    obtain ⟨T, hT, cT⟩ := exists_subset_card_eq h5
    let e : Fin 5 ≃ ↥T := (Fintype.equivFinOfCardEq (by simpa using cT)).symm
    have mem (j) := mem_erase.mp (hT (e j).property)
    refine ⟨e.toEmbedding.trans (Function.Embedding.subtype _), fun j q h => ?_,
      fun j => (mem_filter.mp (mem j).2).2⟩
    have h : (e j).val = w q := h
    by_cases hq : q = p
    · exact (mem j).1 (hq ▸ h)
    · exact (mem_filter.mp (mem_filter.mp (mem j).2).1).2 q hq h.symm
  choose ersatz neu gleich using fuenf
  let stelle : Cube M → Fin M := fun E =>
    if h : ∃ p ∈ E, w p = wahl (E.map w) then h.choose else ⟨0, hM⟩
  refine ⟨w, stelle, ersatz, neu, fun E h2 h7 => ?_⟩
  obtain ⟨m, gr⟩ := hw _ (gut E h2 h7)
  have ex : ∃ p ∈ E, w p = wahl (E.map w) := mem_map.mp m
  have hs : stelle E = ex.choose := dite_eq_left ex
  obtain ⟨sE, sw⟩ := ex.choose_spec
  rw [← hs] at sE sw
  refine ⟨sE, fun j => ?_⟩
  set p := stelle E
  have g := congrFun (gleich p j) E
  have ganz : insert (w p) ((E.erase p).image w) = E.map w := by
    rw [← image_insert, insert_erase sE, map_eq_image]
  have rest : (E.map w).erase (w p) = (E.erase p).image w := by
    rw [← ganz, erase_insert]
    intro h
    obtain ⟨x, hx, e⟩ := mem_image.mp h
    exact (mem_erase.mp hx).1 (w.injective e)
  rw [← sw, rest] at gr
  have voll : vektor c J wahl w p (w p) E = some (c (E.map w)) := by
    unfold vektor
    rw [ganz]
    exact ite_eq_left ⟨sE, sw.symm, gr⟩
  rw [voll] at g
  unfold vektor at g
  split_ifs at g with h
  rw [map_eq_image]
  exact Option.some.inj g

theorem auswahl (M : ℕ) (hM : 0 < M) : ∃ B, ∀ r, B ≤ r → ∀ k (c : Cube r → Fin k), Sparsam c → Auswahl c M := by
  classical
  obtain ⟨J, B, hB⟩ := schlecht (2 ^ M) (by positivity)
  set V := (J + 1) ^ 2 ^ M with hV
  refine ⟨B + M + 20 * M * V + 1, fun r hr k c sp => ?_⟩
  have r0 : 0 < r := by omega
  have hB := hB r (by omega) k c sp
  let a : Fin M ↪ Fin r := Fin.castLEEmb (by omega)
  have ex (x : Cube r) : ∃ y, Gut c J x → y ∈ x ∧ r ≤ J * ersatzZahl c (x.erase y) (c x) := by
    by_cases h : Gut c J x
    · obtain ⟨p, h⟩ := h
      exact ⟨p, fun _ => h⟩
    · exact ⟨⟨0, r0⟩, fun g => (h g).elim⟩
  choose wahl hw using ex
  let I := univ.filter fun E : Cube M => 2 ≤ E.card ∧ E.card ≤ 7
  have cS : (univ : Finset (Equiv.Perm (Fin r))).card = r.factorial := by
    simp [Fintype.card_perm]
  obtain ⟨σ, _, h1, h2⟩ := Envelope.sample (univ : Finset (Equiv.Perm (Fin r))) I univ
    (fun E => univ.filter fun σ => ¬ Gut c J (bild σ (E.map a)))
    (fun p => univ.filter fun σ => Knapp c J wahl (σ ∘ a) p)
    (by rw [cS]; positivity)
    (by
      rw [cS]
      refine Nat.le_of_mul_le_mul_left (c := 2 ^ M) ?_ (by positivity)
      calc _ = ∑ E ∈ I, 4 * 2 ^ M *
              (univ.filter fun σ => ¬ Gut c J (bild σ (E.map a))).card := by
            rw [← mul_sum]; ring
        _ ≤ I.card * r.factorial := by
            rw [← smul_eq_mul]
            refine sum_le_card_nsmul _ _ _ fun E hE => ?_
            have := (mem_filter.mp hE).2
            exact hB _ (by simpa using this.1) (by simpa using this.2)
        _ ≤ 2 ^ M * r.factorial :=
            Nat.mul_le_mul_right _ ((card_le_univ _).trans (by simp)))
    (by
      rw [cS]
      refine Nat.le_of_mul_le_mul_left (c := r - M) ?_ (by omega)
      calc _ = 4 * ∑ p : Fin M, (r - M) *
              (univ.filter fun σ : Equiv.Perm (Fin r) => Knapp c J wahl (σ ∘ a) p).card := by
            rw [← mul_sum]; ring
        _ ≤ 4 * (M * (r.factorial * (V * 5))) := by
            refine Nat.mul_le_mul_left _ ((sum_le_card_nsmul _ _ _ fun p _ =>
              knappSelten c J r0 wahl a p).trans (by simp [hV]))
        _ = 20 * M * V * r.factorial := by ring
        _ ≤ (r - M) * r.factorial := Nat.mul_le_mul_right _ (by omega))
  refine fertig hM c J wahl hw (a.trans σ.toEmbedding) (fun E e2 e7 => ?_) fun p h => ?_
  · by_contra g
    refine h1 E (mem_filter.mpr ⟨mem_univ _, e2, e7⟩) (mem_filter.mpr ⟨mem_univ _, ?_⟩)
    rwa [bild, map_map]
  · exact h2 p (mem_univ _) (mem_filter.mpr ⟨mem_univ _, h⟩)

end Abstand
