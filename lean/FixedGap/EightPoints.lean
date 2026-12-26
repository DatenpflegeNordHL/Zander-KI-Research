/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import FixedGap.Extremal
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith

/-! Sections 5 and 6 of the article: the selection leads to a contradiction. -/

open Finset Reduction Stack
namespace Abstand
variable {r k : ℕ}

/-- Homogeneous pattern: positions are natural numbers below N. Equality of colors and the
selected position depend only on the order. -/
structure Muster (c : Cube r → Fin k) (N : ℕ) where
  P : ℕ → Fin r
  J : Finset ℕ → ℕ
  R : ℕ → Fin 5 → Fin r
  inj : ∀ a b, a < N → b < N → P a = P b → a = b
  neu : ∀ n j m, m < N → R n j ≠ P m
  Rinj : ∀ n, Function.Injective (R n)
  mem : ∀ A, A ⊆ range N → 2 ≤ A.card → A.card ≤ 7 → J A ∈ A
  farbe : ∀ A, A ⊆ range N → 2 ≤ A.card → A.card ≤ 7 → ∀ j,
    c (insert (R (J A) j) ((A.erase (J A)).image P)) = c (A.image P)
  gleich : ∀ (U : Finset ℕ) (φ : ℕ → ℕ), U ⊆ range N → StrictMonoOn φ U →
    U.image φ ⊆ range N → U.card ≤ 8 → ∀ A B, A ⊆ U → B ⊆ U →
    c ((A.image φ).image P) = c ((B.image φ).image P) → c (A.image P) = c (B.image P)
  ort : ∀ (A : Finset ℕ) (φ : ℕ → ℕ), A ⊆ range N → StrictMonoOn φ A →
    A.image φ ⊆ range N → 2 ≤ A.card → A.card ≤ 7 → J (A.image φ) = φ (J A)

/-- Comparison data of a set of eight points. -/
abbrev Daten := (Cube 8 → Cube 8 → Prop) × (Cube 8 → Fin 8 → Prop)

def daten {M : ℕ} (g : Cube M → Fin k) (st : Cube M → Fin M) (e : Fin 8 → Fin M) : Daten :=
  (fun A B => g (A.image e) = g (B.image e), fun A j => st (A.image e) = e j)

/-- Extending on the right to eight positions. -/
theorem auffuellen {N : ℕ} (U : Finset ℕ) (φ : ℕ → ℕ) (hU : U ⊆ range N)
    (mono : StrictMonoOn φ U) (hφ : U.image φ ⊆ range N) (card : U.card ≤ 8) :
    ∃ a b : Fin 8 → ℕ, StrictMono a ∧ StrictMono b ∧ (∀ i, a i < N + 8) ∧ (∀ i, b i < N + 8) ∧
      (∀ x ∈ U, ∃ i, a i = x) ∧ ∀ i, a i ∈ U → b i = φ (a i) := by
  have dis : Disjoint U (Ico N (N + (8 - U.card))) := by
    rw [disjoint_left]
    intro x hx h
    have := mem_range.mp (hU hx)
    have := mem_Ico.mp h
    omega
  have hQ : (U ∪ Ico N (N + (8 - U.card))).card = 8 := by
    rw [card_union_of_disjoint dis, Nat.card_Ico]; omega
  let a := (U ∪ Ico N (N + (8 - U.card))).orderEmbOfFin hQ
  have ha : ∀ i, (a i ∈ U ∧ a i < N ∧ φ (a i) < N) ∨ (N ≤ a i ∧ a i < N + 8) := by
    intro i
    rcases mem_union.mp (orderEmbOfFin_mem _ hQ i) with h | h
    · exact .inl ⟨h, mem_range.mp (hU h), mem_range.mp (hφ (mem_image_of_mem _ h))⟩
    · have h' : a i ∈ Ico N (N + (8 - U.card)) := h
      have := mem_Ico.mp h'
      exact .inr ⟨this.1, by omega⟩
  refine ⟨a, fun i => if a i < N then φ (a i) else a i, a.strictMono, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j ij
    have hij : a i < a j := a.strictMono ij
    dsimp only
    rcases ha i with h | h <;> rcases ha j with h' | h'
    · rw [ite_eq_left h.2.1, ite_eq_left h'.2.1]; exact mono h.1 h'.1 hij
    · rw [ite_eq_left h.2.1, ite_eq_right (by omega)]; omega
    · omega
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact hij
  · intro i; rcases ha i with h | h <;> omega
  · intro i; dsimp only; rcases ha i with h | h
    · rw [ite_eq_left h.2.1]; omega
    · rw [ite_eq_right (by omega)]; omega
  · intro x hx
    have : x ∈ Set.range a := by
      rw [range_orderEmbOfFin]; exact mem_coe.mpr (mem_union_left _ hx)
    exact this
  · intro i h
    exact ite_eq_left (mem_range.mp (hU h))

theorem muster
    (homogen : ∀ s L N : ℕ, ∃ M, ∀ n, M ≤ n → ∀ f : Finset (Fin n) → Fin L,
      ∃ S : Finset (Fin n), S.card = N ∧ ∃ a, ∀ e ⊆ S, e.card = s → f e = a) (N : ℕ) :
    ∃ M, 0 < M ∧ ∀ r k (c : Cube r → Fin k), Auswahl c M → Nonempty (Muster c N) := by
  classical
  obtain ⟨M, hM⟩ := homogen 8 (Fintype.card Daten) (N + 8)
  refine ⟨M + 1, M.succ_pos, ?_⟩
  rintro r k c ⟨w, st, ers, neu, aus⟩
  let g : Cube (M + 1) → Fin k := fun E => c (E.map w)
  obtain ⟨S, hS, d, hd⟩ := hM (M + 1) M.le_succ fun E => Fintype.equivFin Daten
    (if h : E.card = 8 then daten g st (E.orderEmbOfFin h) else (fun _ _ => True, fun _ _ => True))
  have hom : ∀ a b : Fin 8 → Fin (M + 1), StrictMono a → StrictMono b → (∀ i, a i ∈ S) →
      (∀ i, b i ∈ S) → daten g st a = daten g st b := by
    have key : ∀ a : Fin 8 → Fin (M + 1), StrictMono a → (∀ i, a i ∈ S) →
        Fintype.equivFin Daten (daten g st a) = d := by
      intro a ha hs
      have h8 : (univ.image a).card = 8 := by
        rw [card_image_of_injective _ ha.injective]; simp
      have := hd (univ.image a) (by
        intro x hx; obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hs i) h8
      rw [dite_eq_left h8, ← orderEmbOfFin_unique h8
        (fun x => mem_image_of_mem _ (mem_univ x)) ha] at this
      exact this
    intro a b ha hb sa sb
    exact (Fintype.equivFin Daten).injective ((key a ha sa).trans (key b hb sb).symm)
  let p : ℕ → Fin (M + 1) := fun n =>
    if h : n < N + 8 then S.orderEmbOfFin hS ⟨n, h⟩ else 0
  have pm : ∀ a b, a < b → b < N + 8 → p a < p b := by
    intro a b ab hb
    simp only [p, dite_eq_left hb, dite_eq_left (ab.trans hb)]
    exact (S.orderEmbOfFin hS).strictMono (by simpa using ab)
  have pS : ∀ a, a < N + 8 → p a ∈ S := by
    intro a ha
    simp only [p, dite_eq_left ha]
    exact orderEmbOfFin_mem _ _ _
  have pinj : ∀ a b, a < N → b < N → p a = p b → a = b := by
    intro a b ha hb e
    rcases lt_trichotomy a b with h | h | h
    · exact absurd e (pm a b h (by omega)).ne
    · exact h
    · exact absurd e (pm b a h (by omega)).ne'
  -- transfer along φ
  have trans : ∀ (U : Finset ℕ) (φ : ℕ → ℕ), U ⊆ range N → StrictMonoOn φ U →
      U.image φ ⊆ range N → U.card ≤ 8 →
      (∀ A B, A ⊆ U → B ⊆ U → (g ((A.image φ).image p) = g ((B.image φ).image p) ↔
        g (A.image p) = g (B.image p))) ∧
      ∀ A, A ⊆ U → ∀ x ∈ U, (st ((A.image φ).image p) = p (φ x) ↔ st (A.image p) = p x) := by
    intro U φ hU mono hφ card
    obtain ⟨a, b, ha, hb, la, lb, cov, ab⟩ := auffuellen U φ hU mono hφ card
    have D := hom (p ∘ a) (p ∘ b) (fun i j h => pm _ _ (ha h) (la j))
      (fun i j h => pm _ _ (hb h) (lb j)) (fun i => pS _ (la i)) (fun i => pS _ (lb i))
    have pull : ∀ A, A ⊆ U → ∃ A0 : Cube 8, A0.image (p ∘ a) = A.image p ∧
        A0.image (p ∘ b) = (A.image φ).image p := by
      intro A hA
      have e : (univ.filter fun i => a i ∈ A).image a = A := by
        ext x
        simp only [mem_image, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hx; obtain ⟨i, rfl⟩ := cov x (hA hx); exact ⟨i, hx, rfl⟩
      refine ⟨univ.filter fun i => a i ∈ A, ?_, ?_⟩
      · rw [← image_image, e]
      · rw [← image_image]
        congr 1
        conv_rhs => rw [← e, image_image]
        apply image_congr
        intro i hi
        exact ab i (hA (mem_filter.mp hi).2)
    constructor
    · intro A B hA hB
      obtain ⟨A0, a1, a2⟩ := pull A hA
      obtain ⟨B0, b1, b2⟩ := pull B hB
      have := congrFun (congrFun (congrArg Prod.fst D) A0) B0
      simp only [daten, a1, a2, b1, b2] at this
      exact (iff_of_eq this).symm
    · intro A hA x hx
      obtain ⟨A0, a1, a2⟩ := pull A hA
      obtain ⟨i, rfl⟩ := cov x hx
      have := congrFun (congrFun (congrArg Prod.snd D) A0) i
      simp only [daten, a1, a2, Function.comp, ab i hx] at this
      exact (iff_of_eq this).symm
  have cardp : ∀ A : Finset ℕ, A ⊆ range N → (A.image p).card = A.card := fun A hA =>
    card_image_of_injOn fun x hx y hy e =>
      pinj x y (mem_range.mp (hA hx)) (mem_range.mp (hA hy)) e
  let J : Finset ℕ → ℕ := fun A =>
    if h : ∃ x, x ∈ A ∧ p x = st (A.image p) then h.choose else 0
  have hJ : ∀ A, A ⊆ range N → 2 ≤ A.card → A.card ≤ 7 →
      J A ∈ A ∧ p (J A) = st (A.image p) := by
    intro A hA h2 h7
    have := (aus (A.image p) (by rwa [cardp A hA]) (by rwa [cardp A hA])).1
    have h : ∃ x, x ∈ A ∧ p x = st (A.image p) := by
      obtain ⟨x, hx, e⟩ := mem_image.mp this; exact ⟨x, hx, e⟩
    simp only [J, dite_eq_left h]
    exact h.choose_spec
  have im : ∀ A : Finset ℕ, A.image (w ∘ p) = (A.image p).map w := by
    intro A; rw [map_eq_image, image_image]
  refine ⟨{
    P := w ∘ p
    J := J
    R := fun n => ers (p n)
    inj := ?_
    neu := ?_
    Rinj := ?_
    mem := fun A h h2 h7 => (hJ A h h2 h7).1
    farbe := ?_
    gleich := ?_
    ort := ?_ }⟩
  · exact fun a b ha hb e => pinj a b ha hb (w.injective e)
  · exact fun n j m _ => neu _ _ _
  · exact fun n => (ers (p n)).injective
  · intro A hA h2 h7 j
    obtain ⟨m, e⟩ := hJ A hA h2 h7
    have := (aus (A.image p) (by rwa [cardp A hA]) (by rwa [cardp A hA])).2 j
    rw [← e] at this
    rw [im, im, ← this]
    congr 3
    ext x
    simp only [mem_image, mem_erase]
    constructor
    · rintro ⟨y, ⟨ne, hy⟩, rfl⟩
      exact ⟨fun h => ne (pinj _ _ (mem_range.mp (hA hy)) (mem_range.mp (hA m)) h), y, hy, rfl⟩
    · rintro ⟨ne, y, hy, rfl⟩
      exact ⟨y, ⟨fun h => ne (by rw [h]), hy⟩, rfl⟩
  · intro U φ hU mono hφ card A B hA hB e
    rw [im, im] at e ⊢
    exact ((trans U φ hU mono hφ card).1 A B hA hB).mp e
  · intro A φ hA mono hφ h2 h7
    have cφ : (A.image φ).card = A.card := card_image_of_injOn mono.injOn
    obtain ⟨m, e⟩ := hJ A hA h2 h7
    obtain ⟨m', e'⟩ := hJ (A.image φ) hφ (by omega) (by omega)
    have := ((trans A φ hA mono hφ (by omega)).2 A (Subset.refl A) (J A) m).mpr e.symm
    rw [← e'] at this
    exact pinj _ _ (mem_range.mp (hφ m')) (mem_range.mp (hφ (mem_image_of_mem _ m))) this

/-- Six different indices with hits of equal rank. -/
theorem sechsAus {ι : Type*} [Fintype ι] (hι : 6 ≤ Fintype.card ι) {c : Cube r → Fin k}
    {A : Cube r} {b : Fin k} (i : ℕ) (f : ι → Cube r) (inj : Function.Injective f)
    (h : ∀ j, f j ⊆ A ∧ (f j).card = i ∧ c (f j) = b) : Sechs c A b := by
  classical
  refine ⟨i, hι.trans ?_⟩
  rw [← card_univ, ← card_image_of_injective univ inj]
  apply card_le_card
  intro x hx
  obtain ⟨j, _, rfl⟩ := mem_image.mp hx
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(h j).1, (h j).2.1⟩, (h j).2.2⟩

namespace Muster
variable {c : Cube r → Fin k} {N : ℕ} (m : Muster c N)
include m

theorem injOn {A : Finset ℕ} (h : A ⊆ range N) : Set.InjOn m.P A := fun x hx y hy e =>
  m.inj x y (mem_range.mp (h hx)) (mem_range.mp (h hy)) e

theorem card {A : Finset ℕ} (h : A ⊆ range N) : (A.image m.P).card = A.card :=
  card_image_of_injOn (m.injOn h)

/-- Different sets have different images. -/
theorem bildInj {A B : Finset ℕ} (hA : A ⊆ range N) (hB : B ⊆ range N)
    (e : A.image m.P = B.image m.P) : A ⊆ B := by
  intro x hx
  have : m.P x ∈ B.image m.P := e ▸ mem_image_of_mem _ hx
  obtain ⟨y, hy, h⟩ := mem_image.mp this
  rwa [← m.inj y x (mem_range.mp (hB hy)) (mem_range.mp (hA hx)) h]

/-- The edge and its five exchanged edges. -/
theorem ersatzSechs {B : Finset ℕ} (hB : B ⊆ range N) (h2 : 2 ≤ B.card) (h7 : B.card ≤ 7) :
    Sechs c (B.image m.P ∪ univ.image (m.R (m.J B))) (c (B.image m.P)) := by
  classical
  have hJ := m.mem B hB h2 h7
  have hE : (B.erase (m.J B)) ⊆ range N := (erase_subset _ _).trans hB
  have fresh : ∀ j (A : Finset ℕ), A ⊆ range N → m.R (m.J B) j ∉ A.image m.P := by
    intro j A hA h
    obtain ⟨x, hx, e⟩ := mem_image.mp h
    exact m.neu _ _ x (mem_range.mp (hA hx)) e.symm
  refine sechsAus (ι := Option (Fin 5)) (by simp) B.card
    (fun o => o.elim (B.image m.P) fun j => insert (m.R (m.J B) j) ((B.erase (m.J B)).image m.P))
    ?_ ?_
  · rintro (_ | a) (_ | b) e
    · rfl
    · have e : B.image m.P = insert (m.R (m.J B) b) ((B.erase (m.J B)).image m.P) := e
      exact absurd (e ▸ mem_insert_self _ _) (fresh b B hB)
    · have e : insert (m.R (m.J B) a) ((B.erase (m.J B)).image m.P) = B.image m.P := e
      exact absurd (e ▸ mem_insert_self _ _) (fresh a B hB)
    · have e : insert (m.R (m.J B) a) ((B.erase (m.J B)).image m.P) =
        insert (m.R (m.J B) b) ((B.erase (m.J B)).image m.P) := e
      have := e ▸ mem_insert_self (m.R (m.J B) a) ((B.erase (m.J B)).image m.P)
      rcases mem_insert.mp this with h | h
      · rw [m.Rinj _ h]
      · exact absurd h (fresh a _ hE)
  · rintro (_ | j)
    · exact ⟨subset_union_left, m.card hB, rfl⟩
    · refine ⟨insert_subset (mem_union_right _ (mem_image_of_mem _ (mem_univ j)))
        ((image_subset_image (erase_subset _ _)).trans subset_union_left), ?_, m.farbe B hB h2 h7 j⟩
      change (insert (m.R (m.J B) j) ((B.erase (m.J B)).image m.P)).card = _
      rw [card_insert_of_notMem (fresh j _ hE), m.card hE, card_erase_add_one hJ]

/-- Stretched edge with the position x moved. -/
def streck (A : Finset ℕ) (x t : ℕ) : Finset ℕ :=
  insert (14 * x + t) ((A.erase x).image (14 * ·))

omit m in
theorem streckBild {A : Finset ℕ} {x : ℕ} (hx : x ∈ A) (t : ℕ) :
    A.image (fun z => if z = x then 14 * x + t else 14 * z) = streck A x t := by
  conv_lhs => rw [← insert_erase hx]
  rw [image_insert, ite_eq_left rfl, streck]
  congr 1
  apply image_congr
  intro z hz
  exact ite_eq_right (ne_of_mem_erase hz)

omit m in
theorem streckSub {A : Finset ℕ} {x t n : ℕ} (hx : x ∈ A) (hA : A ⊆ range n) (ht : t < 14) :
    streck A x t ⊆ range (14 * n) := by
  intro z hz
  rw [mem_range]
  rcases mem_insert.mp hz with rfl | hz
  · have := mem_range.mp (hA hx); omega
  · obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    have := mem_range.mp (hA (erase_subset _ _ hy)); omega

omit m in
theorem streckMono (A : Finset ℕ) (x t : ℕ) (ht : t < 14) :
    StrictMonoOn (fun z => if z = x then 14 * x + t else 14 * z) A := by
  intro a _ b _ ab
  dsimp only
  split_ifs <;> omega

/-- Colors that differ under one exchange stay different along a whole block. -/
theorem verschieden {A : Finset ℕ} {x y n : ℕ} (hn : 14 * n ≤ N) (hA : A ⊆ range n) (hy : y < n)
    (h7 : A.card ≤ 7) (hx : x ∈ A) (yA : y ∉ A) (xy : x < y) (gap : ∀ z ∈ A, z ≤ x ∨ y < z)
    (ne : c (A.image m.P) ≠ c ((insert y (A.erase x)).image m.P)) :
    ∀ t t', t < t' → t' < 14 →
      c ((streck A x t).image m.P) ≠ c ((streck A x t').image m.P) := by
  intro t t' tt ht e
  let ψ : ℕ → ℕ := fun z => if z = x then 14 * x + t else if z = y then 14 * x + t' else 14 * z
  have i1 : A.image ψ = streck A x t := by
    rw [← streckBild hx]
    apply image_congr
    intro z hz
    have : z ≠ y := fun h => yA (h ▸ hz)
    simp only [ψ, ite_eq_right this]
  have i2 : (insert y (A.erase x)).image ψ = streck A x t' := by
    rw [image_insert, streck]
    congr 1
    · simp only [ψ, ite_eq_right xy.ne', ite_true]
    · apply image_congr
      intro z hz
      have hz := mem_erase.mp hz
      have : z ≠ y := fun h => yA (h ▸ hz.2)
      simp only [ψ, ite_eq_right this, ite_eq_right hz.1]
  have hU : insert y A ⊆ range N := by
    intro z hz
    rw [mem_range]
    rcases mem_insert.mp hz with rfl | hz
    · omega
    · have := mem_range.mp (hA hz); omega
  refine ne (m.gleich (insert y A) ψ hU ?_ ?_ ?_ A (insert y (A.erase x)) (subset_insert _ _)
    (insert_subset_insert _ (erase_subset _ _)) (by rw [i1, i2]; exact e))
  · intro a ha b hb ab
    have q : ∀ z ∈ (↑(insert y A) : Set ℕ), z = y ∨ z ≤ x ∨ y < z := by
      intro z hz
      rcases mem_insert.mp (mem_coe.mp hz) with h | h
      · exact .inl h
      · exact .inr (gap z h)
    have qa := q a ha
    have qb := q b hb
    simp only [ψ]
    split_ifs <;> omega
  · rw [image_insert, i1]
    refine insert_subset ?_ ((streckSub hx hA (by omega)).trans (range_subset_range.mpr hn))
    have := mem_range.mp (hA hx)
    simp only [ψ, ite_eq_right xy.ne', ite_true, mem_range]
    omega
  · rw [card_insert_of_notMem yA]; omega

omit m in
/-- 14 different colors with six hits each need more than 28 points. -/
theorem vierzehn (E : Extremal c) (Z : Cube r) (F : ℕ → Fin k) (hZ : Z.card ≤ 28)
    (ne : ∀ t t', t < t' → t' < 14 → F t ≠ F t') (h : ∀ t < 14, Sechs c Z (F t)) : False := by
  classical
  have card : ((range 14).image F).card = 14 := by
    rw [card_image_of_injOn, card_range]
    intro a ha b hb e
    have ha := mem_range.mp (mem_coe.mp ha)
    have hb := mem_range.mp (mem_coe.mp hb)
    rcases lt_trichotomy a b with l | l | l
    · exact absurd e (ne a b l hb)
    · exact l
    · exact absurd e.symm (ne b a l ha)
  have hne : Z.Nonempty := by
    obtain ⟨i, hi⟩ := h 0 (by omega)
    by_contra hZ
    rw [not_nonempty_iff_eq_empty] at hZ
    subst hZ
    have := (hi.trans (card_filter_le _ _)).trans_eq (card_powersetCard _ _)
    rw [card_empty] at this
    cases i <;> simp at this
  have := E.sechs Z hne ((range 14).image F) (by
    intro b hb
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hb
    exact h t (mem_range.mp ht))
  omega

/-- First case: exchanging a position that is not selected does not change the color. -/
theorem frei (E : Extremal c) {A : Finset ℕ} {x y n : ℕ} (hn : 14 * n ≤ N) (hA : A ⊆ range n)
    (hy : y < n) (h2 : 2 ≤ A.card) (h7 : A.card ≤ 7) (hx : x ∈ A) (yA : y ∉ A) (xy : x < y)
    (gap : ∀ z ∈ A, z ≤ x ∨ y < z) (hJ : m.J A ≠ x) :
    c (A.image m.P) = c ((insert y (A.erase x)).image m.P) := by
  classical
  by_contra ne
  have hAN : A ⊆ range N := hA.trans (range_subset_range.mpr (by omega))
  let Y : Finset ℕ := (A.erase x).image (14 * ·) ∪ (range 14).image (14 * x + ·)
  refine vierzehn E (Y.image m.P ∪ univ.image (m.R (14 * m.J A)))
    (fun t => c ((streck A x t).image m.P)) ?_
    (m.verschieden hn hA hy h7 hx yA xy gap ne) ?_
  · have h1 : ((A.erase x).image (14 * ·)).card ≤ 6 :=
      card_image_le.trans (by rw [card_erase_of_mem hx]; omega)
    have h2 : ((range 14).image (14 * x + ·)).card ≤ 14 :=
      card_image_le.trans (by rw [card_range])
    have h3 : Y.card ≤ 20 := (card_union_le _ _).trans (by omega)
    have h4 : (univ.image (m.R (14 * m.J A))).card ≤ 5 := card_image_le.trans (by simp)
    have h5 : (Y.image m.P).card ≤ 20 := card_image_le.trans h3
    exact (card_union_le _ _).trans (by omega)
  · intro t ht
    have hs := (streckSub hx hA ht).trans (range_subset_range.mpr hn)
    have cs : (streck A x t).card = A.card := by
      rw [← streckBild hx]; exact card_image_of_injOn (streckMono A x t ht).injOn
    have ort : m.J (streck A x t) = 14 * m.J A := by
      rw [← streckBild hx, m.ort A _ hAN (streckMono A x t ht)
        (by rw [streckBild hx]; exact hs) h2 h7]
      exact ite_eq_right hJ
    have s := m.ersatzSechs hs (by omega) (by omega)
    rw [ort] at s
    refine s.mono (union_subset_union (image_subset_image ?_) (Subset.refl _))
    refine insert_subset (mem_union_right _ (mem_image_of_mem _ (mem_range.mpr ht)))
      subset_union_left

/-- Second case: the selected position may move as well. -/
theorem wandern (E : Extremal c) {A : Finset ℕ} {x y n : ℕ} (hn : 196 * n ≤ N)
    (hA : A ⊆ range n) (hy : y < n) (h2 : 2 ≤ A.card) (h7 : A.card ≤ 7) (hx : x ∈ A)
    (yA : y ∉ A) (xy : x < y) (gap : ∀ z ∈ A, z ≤ x ∨ y < z) :
    c (A.image m.P) = c ((insert y (A.erase x)).image m.P) := by
  classical
  by_contra ne
  have hJ : m.J A = x := by
    by_contra h
    exact ne (m.frei E (by omega) hA hy h2 h7 hx yA xy gap h)
  have hAN : A ⊆ range N := hA.trans (range_subset_range.mpr (by omega))
  obtain ⟨l, hl, lx⟩ := exists_mem_ne (by omega : 1 < A.card) x
  have lA : l ∈ A.erase x := mem_erase.mpr ⟨lx, hl⟩
  let X : Finset ℕ := ((A.erase x).erase l).image (14 * ·)
  let C : ℕ → ℕ → Finset ℕ := fun t u => insert (14 * l + u) (insert (14 * x + t) X)
  have c0 : ∀ t, streck A x t = C t 0 := by
    intro t
    simp only [streck, C, X]
    conv_lhs => rw [← insert_erase lA, image_insert]
    rw [insert_comm]; rfl
  have Xm : ∀ z ∈ X, ∃ a, a ≠ l ∧ a ≠ x ∧ z = 14 * a := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
    exact ⟨a, ne_of_mem_erase ha, ne_of_mem_erase (erase_subset _ _ ha), rfl⟩
  have rest : ∀ t < 14, ∀ u < 6, 14 * l + u ∉ insert (14 * x + t) X := by
    intro t ht u hu h
    rcases mem_insert.mp h with h | h
    · omega
    · obtain ⟨a, h1, h2, h3⟩ := Xm _ h
      omega
  have sub : ∀ t < 14, ∀ u < 6, C t u ⊆ range (14 * n) := by
    intro t ht u hu
    have s := streckSub hx hA ht
    rw [c0] at s
    refine insert_subset ?_ ((subset_insert _ _).trans s)
    have := mem_range.mp (hA hl)
    rw [mem_range]; omega
  have crd : ∀ t < 14, ∀ u < 6, (C t u).card = A.card := by
    intro t ht u hu
    have : (C t 0).card = A.card := by
      rw [← c0, ← streckBild hx]; exact card_image_of_injOn (streckMono A x t ht).injOn
    rw [← this]
    simp only [C]
    rw [card_insert_of_notMem (rest t ht u hu), card_insert_of_notMem (rest t ht 0 (by omega))]
  have nN : range (14 * n) ⊆ range N := range_subset_range.mpr (by omega)
  have farb : ∀ t < 14, ∀ u < 6, c ((C t u).image m.P) = c ((C t 0).image m.P) := by
    intro t ht u hu
    rcases Nat.eq_zero_or_pos u with rfl | pos
    · rfl
    have ort : m.J (C t 0) = 14 * x + t := by
      rw [← c0, ← streckBild hx, m.ort A _ hAN (streckMono A x t ht)
        (by rw [streckBild hx, c0]; exact (sub t ht 0 (by omega)).trans nN) h2 h7, hJ]
      exact ite_eq_left rfl
    have key := m.frei E (A := C t 0) (x := 14 * l) (y := 14 * l + u) (n := 14 * n) (by omega)
      (sub t ht 0 (by omega)) (by have := mem_range.mp (hA hl); omega)
      (by rw [crd t ht 0 (by omega)]; exact h2) (by rw [crd t ht 0 (by omega)]; exact h7)
      (mem_insert_self _ _) (by
        intro h
        rcases mem_insert.mp h with h | h
        · omega
        · exact rest t ht u hu h) (by omega) (by
        intro z hz
        rcases mem_insert.mp hz with h | h
        · omega
        · rcases mem_insert.mp h with h | h
          · omega
          · obtain ⟨a, h1, h2, h3⟩ := Xm _ h
            omega) (by rw [ort]; omega)
    rw [key]
    congr 2
    simp only [C, add_zero]
    rw [erase_insert (by simpa using rest t ht 0 (by omega))]
  let Y : Finset ℕ := X ∪ ((range 14).image (14 * x + ·) ∪ (range 6).image (14 * l + ·))
  refine vierzehn E (Y.image m.P) (fun t => c ((streck A x t).image m.P)) ?_
    (m.verschieden (by omega) hA hy h7 hx yA xy gap ne) ?_
  · have h1 : X.card ≤ 5 := card_image_le.trans (by
      rw [card_erase_of_mem lA, card_erase_of_mem hx]; omega)
    have h2 : ((range 14).image (14 * x + ·)).card ≤ 14 :=
      card_image_le.trans (by rw [card_range])
    have h3 : ((range 6).image (14 * l + ·)).card ≤ 6 :=
      card_image_le.trans (by rw [card_range])
    have h4 := card_union_le ((range 14).image (14 * x + ·)) ((range 6).image (14 * l + ·))
    have h5 : Y.card ≤ _ := card_union_le _ _
    exact card_image_le.trans (by omega)
  · intro t ht
    refine sechsAus (ι := Fin 6) (by simp) A.card (fun u => (C t u).image m.P) ?_ ?_
    · intro u v e
      have s := m.bildInj ((sub t ht u u.2).trans nN) ((sub t ht v v.2).trans nN) e
      rcases mem_insert.mp (s (mem_insert_self _ _)) with h | h
      · exact Fin.ext (by omega)
      · exact absurd h (rest t ht u u.2)
    · intro u
      refine ⟨image_subset_image ?_, ?_, ?_⟩
      · refine insert_subset (mem_union_right _ (mem_union_right _
          (mem_image_of_mem _ (mem_range.mpr u.2)))) (insert_subset (mem_union_right _
          (mem_union_left _ (mem_image_of_mem _ (mem_range.mpr ht)))) subset_union_left)
      · rw [m.card ((sub t ht u u.2).trans nN), crd t ht u u.2]
      · rw [farb t ht u u.2, c0]

/-- On the first n positions every level from 2 to 7 is monochromatic. -/
theorem einfarbig (E : Extremal c) {n : ℕ} (hn : 196 * n ≤ N) :
    ∀ (s : ℕ) (A : Finset ℕ), ∑ z ∈ A, z = s → A ⊆ range n → 2 ≤ A.card → A.card ≤ 7 →
      c (A.image m.P) = c ((range A.card).image m.P) := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro A hs hA h2 h7
  by_cases hr : range A.card ⊆ A
  · rw [← eq_of_subset_of_card_le hr (by rw [card_range])]
    simp
  obtain ⟨x, hx, xA⟩ := not_subset.mp hr
  have hx := mem_range.mp hx
  have ne : (A.filter fun z => x < z).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at h
    have : A ⊆ range x := by
      intro z hz
      have h1 := h hz
      have : z ≠ x := fun e => xA (e ▸ hz)
      rw [mem_range]; omega
    have := card_le_card this
    rw [card_range] at this
    omega
  obtain ⟨yA, xy⟩ := mem_filter.mp (min'_mem _ ne)
  have low : ∀ z ∈ A, x < z → (A.filter fun z => x < z).min' ne ≤ z := fun z hz h =>
    min'_le _ _ (mem_filter.mpr ⟨hz, h⟩)
  generalize (A.filter fun z => x < z).min' ne = y at yA xy low
  have yn := mem_range.mp (hA yA)
  have xE : x ∉ A.erase y := fun h => xA (erase_subset _ _ h)
  have cB : (insert x (A.erase y)).card = A.card := by
    rw [card_insert_of_notMem xE, card_erase_add_one yA]
  have sB : insert x (A.erase y) ⊆ range n :=
    insert_subset (mem_range.mpr (by omega)) ((erase_subset _ _).trans hA)
  have sum : ∑ z ∈ insert x (A.erase y), z < s := by
    rw [sum_insert xE, ← hs, ← add_sum_erase A (fun z => z) yA]
    omega
  have step := m.wandern E hn sB yn (by omega) (by omega) (mem_insert_self _ _)
    (by
      intro h
      rcases mem_insert.mp h with h | h
      · omega
      · exact notMem_erase _ _ h) xy (by
      intro z hz
      rcases mem_insert.mp hz with h | h
      · omega
      · have h1 := ne_of_mem_erase h
        have h2 := low z (erase_subset _ _ h)
        omega)
  rw [erase_insert xE, insert_erase yA] at step
  rw [← step, ih _ sum _ rfl sB (by omega) (by omega), cB]

end Muster

/-- Colors with six hits in A, and forked colors with one hit in A, cost one unit each. -/
theorem Extremal.kosten {c : Cube r → Fin k} (E : Extremal c) (A : Cube r) (ne : A.Nonempty)
    (T : Finset (Fin k)) (h : ∀ b ∈ T, Sechs c A b ∨ (ForkAt c b ∧ ∃ x, x ⊆ A ∧ c x = b)) :
    2 * T.card < A.card := by
  classical
  refine lt_of_le_of_lt (Nat.mul_le_mul_left 2 ?_) (E.strict A ne)
  have sub : T ⊆ CutPrice.missing c A ∪ CutPrice.paid c A := by
    intro b hb
    rcases h b hb with s | ⟨f, x, hx⟩
    · obtain ⟨i, hi⟩ := s
      obtain ⟨x, hx⟩ := card_pos.mp (show 0 < _ from lt_of_lt_of_le (by decide) hi)
      obtain ⟨hx, hc⟩ := mem_filter.mp hx
      have hx := (mem_powersetCard.mp hx).1
      by_cases f : ForkAt c b
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, f⟩, x, hx, hc⟩)
      · refine mem_union_left _ (mem_filter.mpr ⟨CutPrice.memUsed.mpr ⟨x, hc⟩, ?_⟩)
        rintro ⟨y, hy, e⟩
        exact f (gabel (Sechs.mono ⟨i, hi⟩ hy) e)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, f⟩, x, hx⟩)
  exact (card_le_card sub).trans (card_union_le _ _)

/-- Section 6: eight points suffice for the contradiction. -/
theorem Muster.falsch {c : Cube r → Fin k} (m : Muster c 1568) (E : Extremal c) : False := by
  classical
  let Z : ℕ → Cube r := fun i => (range i).image m.P
  have sub8 : ∀ i ≤ 8, range i ⊆ range 1568 := fun i hi => range_subset_range.mpr (by omega)
  have cZ : ∀ i ≤ 8, (Z i).card = i := fun i hi => by
    simp only [Z]; rw [m.card (sub8 i hi), card_range]
  have nZ : ∀ i ≤ 8, 0 < i → (Z i).Nonempty := fun i hi h =>
    card_pos.mp (by rw [cZ i hi]; exact h)
  have mZ : ∀ i j, i ≤ j → Z i ⊆ Z j := fun i j h =>
    image_subset_image (range_subset_range.mpr h)
  -- all edges of one rank have the color of Z i
  have rang : ∀ i j, 2 ≤ i → i ≤ 7 → j ≤ 8 → 6 ≤ j.choose i → Sechs c (Z j) (c (Z i)) := by
    intro i j h2 h7 hj hc
    refine ⟨i, hc.trans ?_⟩
    rw [filter_true_of_mem, card_powersetCard, cZ j hj]
    intro x hx
    obtain ⟨hx, cx⟩ := mem_powersetCard.mp hx
    obtain ⟨B, hB, rfl⟩ := subset_image_iff.mp hx
    have hB : B ⊆ range 8 := (coe_subset.mp hB).trans (range_subset_range.mpr hj)
    have cB : B.card = i := by
      rw [← cx, m.card (hB.trans (sub8 8 le_rfl))]
    have := m.einfarbig E (n := 8) (by omega) _ B rfl hB (by omega) (by omega)
    rw [this, cB]
  -- the same color in a higher rank gives a fork
  have fork : ∀ i j, 2 ≤ i → i ≤ 7 → j ≤ 8 → 6 ≤ j.choose i → c (Z i) = c (Z j) →
      ForkAt c (c (Z i)) := fun i j h2 h7 hj hc e => gabel (rang i j h2 h7 hj hc) e.symm
  have a2 : ¬ ForkAt c (c (Z 2)) := by
    intro f
    have := E.kosten (Z 2) (nZ 2 (by omega) (by omega)) {c (Z 2)} (by
      intro b hb; rw [mem_singleton.mp hb]; exact .inr ⟨f, Z 2, Subset.refl _, rfl⟩)
    rw [cZ 2 (by omega), card_singleton] at this
    omega
  have n24 : c (Z 2) ≠ c (Z 4) := fun e =>
    a2 (fork 2 4 (by omega) (by omega) (by omega) (by decide) e)
  have n26 : c (Z 2) ≠ c (Z 6) := fun e =>
    a2 (fork 2 6 (by omega) (by omega) (by omega) (by decide) e)
  have n27 : c (Z 2) ≠ c (Z 7) := fun e =>
    a2 (fork 2 7 (by omega) (by omega) (by omega) (by decide) e)
  have a4 : ¬ ForkAt c (c (Z 4)) := by
    intro f
    have := E.kosten (Z 4) (nZ 4 (by omega) (by omega)) {c (Z 2), c (Z 4)} (by
      intro b hb
      rcases mem_insert.mp hb with rfl | hb
      · exact .inl (rang 2 4 (by omega) (by omega) (by omega) (by decide))
      · rw [mem_singleton.mp hb]; exact .inr ⟨f, Z 4, Subset.refl _, rfl⟩)
    rw [cZ 4 (by omega), card_pair n24] at this
    omega
  have n46 : c (Z 4) ≠ c (Z 6) := fun e =>
    a4 (fork 4 6 (by omega) (by omega) (by omega) (by decide) e)
  have n47 : c (Z 4) ≠ c (Z 7) := fun e =>
    a4 (fork 4 7 (by omega) (by omega) (by omega) (by decide) e)
  have a6 : ¬ ForkAt c (c (Z 6)) := by
    intro f
    have := E.kosten (Z 6) (nZ 6 (by omega) (by omega)) {c (Z 2), c (Z 4), c (Z 6)} (by
      intro b hb
      rcases mem_insert.mp hb with rfl | hb
      · exact .inl (rang 2 6 (by omega) (by omega) (by omega) (by decide))
      rcases mem_insert.mp hb with rfl | hb
      · exact .inl (rang 4 6 (by omega) (by omega) (by omega) (by decide))
      · rw [mem_singleton.mp hb]; exact .inr ⟨f, Z 6, Subset.refl _, rfl⟩)
    rw [cZ 6 (by omega), card_eq_three.mpr ⟨_, _, _, n24, n26, n46, rfl⟩] at this
    omega
  have n67 : c (Z 6) ≠ c (Z 7) := fun e =>
    a6 (fork 6 7 (by omega) (by omega) (by omega) (by decide) e)
  have := E.sechs (Z 8) (nZ 8 (by omega) (by omega)) {c (Z 2), c (Z 4), c (Z 6), c (Z 7)} (by
    intro b hb
    simp only [mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact rang 2 8 (by omega) (by omega) (by omega) (by decide)
    · exact rang 4 8 (by omega) (by omega) (by omega) (by decide)
    · exact rang 6 8 (by omega) (by omega) (by omega) (by decide)
    · exact rang 7 8 (by omega) (by omega) (by omega) (by decide))
  rw [cZ 8 (by omega), card_insert_of_notMem (by simp [n24, n26, n27]),
    card_eq_three.mpr ⟨_, _, _, n46, n47, n67, rfl⟩] at this
  omega

theorem schluss
    (homogen : ∀ s L N : ℕ, ∃ M, ∀ n, M ≤ n → ∀ f : Finset (Fin n) → Fin L,
      ∃ S : Finset (Fin n), S.card = N ∧ ∃ a, ∀ e ⊆ S, e.card = s → f e = a) :
    ∃ M, 0 < M ∧ ∀ r k (c : Cube r → Fin k), Extremal c → ¬ Auswahl c M := by
  obtain ⟨M, pos, h⟩ := muster homogen 1568
  exact ⟨M, pos, fun r k c E a => (h r k c a).elim fun m => m.falsch E⟩

end Abstand
