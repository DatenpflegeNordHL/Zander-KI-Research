/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLHomogen
import FixedGap.EightPoints
import Mathlib.Data.Fintype.BigOperators

open Finset Reduction Stack Abstand
namespace ZL

theorem datenZahl : Fintype.card Daten = 2 ^ 67584 := by
  classical
  simp only [Daten, Cube, Fintype.card_prod, Fintype.card_fun, Fintype.card_prop,
    Fintype.card_finset, Fintype.card_fin]
  rw [← pow_mul, ← pow_mul, ← pow_add]
  exact congrArg (fun n : ℕ => (2 : ℕ) ^ n) (show 2 ^ 8 * 2 ^ 8 + 8 * 2 ^ 8 = 67584 by decide)

theorem muster (N M : ℕ)
    (hM : ∀ n, M ≤ n → ∀ f : Finset (Fin n) → Fin (Fintype.card Daten),
      ∃ S : Finset (Fin n), S.card = N + 8 ∧ ∃ a, ∀ e ⊆ S, e.card = 8 → f e = a) :
    ∀ r k (c : Cube r → Fin k), Auswahl c (M + 1) → Nonempty (Muster c N) := by
  classical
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

theorem keinMusterVon (L M : ℕ) (hL : Fintype.card Daten = L)
    (hM : ∀ n, M ≤ n → ∀ f : Finset (Fin n) → Fin L,
      ∃ S : Finset (Fin n), S.card = 1568 + 8 ∧ ∃ a, ∀ e ⊆ S, e.card = 8 → f e = a)
    (r k : ℕ) (c : Cube r → Fin k) (E : Extremal c) : ¬ Auswahl c (M + 1) := by
  subst L
  intro aus
  exact (muster 1568 M hM r k c aus).elim fun m => m.falsch E

def positionen : ℕ := ram (2 ^ 67584) 8 (1568 + 8) + 1

theorem keinMuster : ∀ r k (c : Cube r → Fin k), Extremal c → ¬ Auswahl c (ram (2 ^ 67584) 8 (1568 + 8) + 1) :=
  keinMusterVon (2 ^ 67584) (ram (2 ^ 67584) 8 (1568 + 8)) datenZahl
    (ZL.homogen 8 (2 ^ 67584) (1568 + 8))

end ZL
