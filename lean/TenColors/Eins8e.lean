/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.Eins8d

open Finset
namespace Kern

section
variable {k : ℕ} {c : Finset (Fin 22) → Fin k} {P L H : Finset (Fin k)} {t : Fin k}

theorem Eins8.sperre (h : Eins8 c P L H) {X : Finset (Fin 22)} {n : ℕ} (size : X.card + n = 22)
    (oX : Offen X) {B : Finset (Fin k)} (BL : B ⊆ L)
    (six : ∀ s ∈ B, Sechs c s fun y => Offen y ∧ y ⊂ X)
    (aus : ∀ s, Aus (8 - B.card) n (4 - B.card + 1) 4 s) : c X ∈ L ∧ c X ∉ B := by
  have nB : c X ∉ B := fun m => h.st.gesperrt (BL m) (six _ m) oX (Subset.refl _) rfl
  refine ⟨?_, nB⟩
  by_contra neu
  have B8 := card_le_card BL
  rw [h.l4] at B8
  refine h.st.abzug (p := 8 - B.card) (n := n) (B := B) (L' := insert (c X) (L \ B)) (H' := H)
    (subset_univ X) (by rw [card_univ, Fintype.card_fin]; omega) (BL.trans h.st.teilL)
    (by rw [h.p8]; omega) ?_ ?_ ?_ ?_ (fun s hs => .inl hs) ?_
  · intro x a b m
    exact h.st.gesperrt (BL m) (six _ m) (offen_zwischen a b) a.subset rfl
  · intro s hs m
    rcases mem_insert.mp hs with rfl | hs
    · exact nB m
    · exact (mem_sdiff.mp hs).2 m
  · exact fun s sH m => h.st.gesperrt_einseitig (BL m) (six s m) sH
  · intro s hs
    rcases mem_insert.mp hs with rfl | hs
    · exact .inr ⟨X, oX, rfl, Subset.refl _⟩
    · exact .inl (mem_sdiff.mp hs).1
  · rw [card_insert_of_notMem fun m => neu (mem_sdiff.mp m).1, card_sdiff_of_subset BL, h.l4, h.h4]
    exact aus

/-- **Four-sets.** -/
theorem Eins8.vierer (h : Eins8 c P L H) {Q : Finset (Fin 22)} (Q4 : Q.card = 4) {s : Fin k}
    (sL : s ∈ L) (six : Sechs c s fun y => Offen y ∧ y ⊂ Q) : c Q ∈ L ∧ c Q ≠ s := by
  have := h.sperre (X := Q) (n := 18) (by omega) (offen_iff.mpr (by omega)) (B := {s})
    (singleton_subset_iff.mpr sL) (fun r hr => mem_singleton.mp hr ▸ six) sieben18voll
  exact ⟨this.1, fun e => this.2 (mem_singleton.mpr e)⟩

/-- A four-set whose pairs all have one colour blocks this colour. -/
theorem eins8_paarvierer {Q : Finset (Fin 22)} (Q4 : Q.card = 4) {s : Fin k}
    (all : ∀ p ⊆ Q, p.card = 2 → c p = s) : Sechs c s fun y => Offen y ∧ y ⊂ Q := by
  refine sechs_ebene (F := Q.powersetCard 2) (r := 2) (by rw [card_powersetCard, Q4]; decide)
    (fun p hp => ?_) fun p hp => (mem_powersetCard.mp hp).2
  obtain ⟨pQ, p2⟩ := mem_powersetCard.mp hp
  exact ⟨all p pQ p2, offen_iff.mpr (by omega), Finset.ssubset_iff_subset_ne.mpr
    ⟨pQ, fun e => by rw [e] at p2; omega⟩⟩

/-- **Six-sets.** -/
theorem Eins8.sechser (h : Eins8 c P L H) {X : Finset (Fin 22)} (X6 : X.card = 6) {s r : Fin k}
    (sL : s ∈ L) (rL : r ∈ L) (sr : s ≠ r) (six : Sechs c s fun y => Offen y ∧ y ⊂ X)
    (six' : Sechs c r fun y => Offen y ∧ y ⊂ X) : c X ∈ L ∧ c X ≠ s ∧ c X ≠ r := by
  have cB := card_pair sr
  have := h.sperre (X := X) (n := 16) (by omega) (offen_iff.mpr (by omega)) (B := {s, r})
    (insert_subset sL (singleton_subset_iff.mpr rL)) (fun q hq => by
      rcases mem_insert.mp hq with rfl | hq
      · exact six
      · exact mem_singleton.mp hq ▸ six') (by rw [cB]; exact fun s => (sechs16 s).dual)
  exact ⟨this.1, fun e => this.2 (by simp [e]), fun e => this.2 (by simp [e])⟩

theorem Eins8.schluss (h : Eins8 c P L H) (hT : L ∩ H = {t}) (lokal : Lokal17)
    (paare : ∀ X, X.card = 2 → c X ∈ L) : False := by
  obtain ⟨tL, tH⟩ := Eins8.t_mem hT
  obtain ⟨V, V17, frei, neun⟩ := h.loeschen hT
  obtain ⟨S, SV, S17⟩ := exists_subset_card_eq V17
  let e : Fin 17 ↪ Fin 22 := (S.orderEmbOfFin S17).toEmbedding
  have eV (X : Finset (Fin 17)) : X.map e ⊆ V := fun a ha => by
    obtain ⟨i, _, rfl⟩ := mem_map.mp ha
    exact SV (S.orderEmbOfFin_mem S17 i)
  have ohne {s} (sL : s ∈ L) (st : s ≠ t) : s ∈ L \ H := mem_sdiff.mpr ⟨sL, fun m =>
    st (mem_singleton.mp (hT ▸ mem_inter.mpr ⟨sL, m⟩))⟩
  have drei : (L \ H).card = 3 := by
    have := card_sdiff_add_card_inter L H
    have := h.l4; have := h.s1; omega
  let σ : ↥(L \ H) ≃ Fin 3 := equivFinOfCardEq drei
  let f (x : Finset (Fin 17)) : Option (Fin 3) :=
    if m : c (x.map e) ∈ L \ H then some (σ ⟨c (x.map e), m⟩) else none
  let w (i : Fin 3) : Fin k := σ.symm i
  have wm (i) : w i ∈ L \ H := (σ.symm i).2
  have wi {i j} (r : w i = w j) : i = j := σ.symm.injective (Subtype.ext r)
  have fw {x i} : f x = some i ↔ c (x.map e) = w i := by
    constructor
    · intro r
      by_cases m : c (x.map e) ∈ L \ H
      · simp only [f, m, dite_true, Option.some.injEq] at r
        simp [w, ← r]
      · simp only [f, m, dite_false] at r
        cases r
    · intro r
      have m : c (x.map e) ∈ L \ H := r ▸ wm i
      simp only [f, m, dite_true, Option.some.injEq]
      rw [← σ.apply_symm_apply i]
      exact congrArg σ (Subtype.ext r)

  have farbe (x : Finset (Fin 17)) (x2 : 2 ≤ x.card) (xL : c (x.map e) ∈ L) :
      ∃ i, f x = some i := by
    have := card_le_univ x
    rw [Fintype.card_fin] at this
    have cx := card_map e (s := x)
    have ne := frei (x.map e) (eV x) (by omega) (offen_iff.mpr (by omega))
    refine ⟨σ ⟨_, ohne xL ne⟩, fw.mpr (by simp [w])⟩
  have heb {i X} (g : Gesperrt246 f i X) : Sechs c (w i) fun y => Offen y ∧ y ⊂ X.map e := by
    obtain ⟨F, six, hF, anti⟩ := g
    refine ⟨F.image (·.map e), by rw [card_image_of_injective _ (map_injective e), six], ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      obtain ⟨a, b, r⟩ := hF y hy
      have := card_map e (s := y)
      exact ⟨fw.mp a, offen_iff.mpr (by omega), map_ssubset_map.mpr b⟩
    · intro x hx y hy ne sub
      obtain ⟨a, ha, rfl⟩ := mem_image.mp (mem_coe.mp hx)
      obtain ⟨b, hb, rfl⟩ := mem_image.mp (mem_coe.mp hy)
      exact anti a ha b hb (fun r => ne (by rw [r])) (map_subset_map.mp sub)
  refine lokal ⟨f, fun X X2 => ?_, fun X X4 i all => ?_, fun X X6 i j ne a b => ?_, fun X X9 => ?_⟩
  · exact farbe X (by omega) (paare _ (by rw [card_map, X2]))
  · obtain ⟨a, b⟩ := h.vierer (Q := X.map e) (by rw [card_map, X4]) (mem_sdiff.mp (wm i)).1
      (heb (i := i) (X := X) ⟨X.powersetCard 2, by rw [card_powersetCard, X4]; rfl, fun x hx => by
        obtain ⟨xX, x2⟩ := mem_powersetCard.mp hx
        exact ⟨all x xX x2, Finset.ssubset_iff_subset_ne.mpr ⟨xX, fun r => by rw [r] at x2; omega⟩,
          .inl x2⟩, fun x hx y hy ne s => ne (eq_of_subset_of_card_le s (by
            rw [(mem_powersetCard.mp hx).2, (mem_powersetCard.mp hy).2]))⟩)
    obtain ⟨j, hj⟩ := farbe X (by omega) a
    exact ⟨j, fun r => b (by rw [← r]; exact fw.mp hj), hj⟩
  · obtain ⟨q, r, s⟩ := h.sechser (X := X.map e) (by rw [card_map, X6]) (mem_sdiff.mp (wm i)).1
      (mem_sdiff.mp (wm j)).1 (fun r => ne (wi r)) (heb a) (heb b)
    obtain ⟨l, hl⟩ := farbe X (by omega) q
    exact ⟨l, fun e' => r (by rw [← e']; exact fw.mp hl), fun e' => s (by rw [← e']; exact fw.mp hl), hl⟩
  · by_contra! all
    refine neun (X.map e) (eV X) (by rw [card_map, X9]) fun s hs => ?_
    have := heb (all (σ ⟨s, hs⟩))
    rwa [show w (σ ⟨s, hs⟩) = s by simp [w]] at this

end

theorem acht22_eins_bedingt (lokal : Lokal17)
    (neu : ∀ (k : ℕ) (c : Finset (Fin 22) → Fin k) (P L H : Finset (Fin k)), Eins8 c P L H →
      ∀ X, X.card = 2 → c X ∈ L) : Aus 8 22 4 4 1 := by
  intro k c P L H st p8 l4 h4 s1
  obtain ⟨t, hT⟩ := card_eq_one.mp s1
  have h : Eins8 c P L H := ⟨st, p8, l4, h4, s1⟩
  exact h.schluss hT lokal (neu k c P L H h)

end Kern
