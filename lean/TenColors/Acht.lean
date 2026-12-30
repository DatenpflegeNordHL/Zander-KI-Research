/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Rest7

open Finset
namespace Kern

set_option maxRecDepth 4096

/-- Row 1. -/
theorem acht19_z1 : Aus 8 19 6 4 3 :=
  .frei einheit [0,1,3,1,2,2,2,2,3,3,3,3,2,3,1,3,3,0] (by decide +kernel)
/-- Row 2. -/
theorem acht19_z2 : Aus 8 19 6 4 4 :=
  .frei einheit [0,2,2,0,2,1,2,2,2,2,1,2,1,2,2,2,2,0] (by decide +kernel)
/-- Row 3. -/
theorem acht19_z3 : Aus 8 19 5 5 3 :=
  .frei einheit [0,3,6,1,4,3,4,4,5,5,4,4,3,4,1,6,3,0] (by decide +kernel)
/-- Row 4. -/
theorem acht19_z4 : Aus 8 19 5 5 4 :=
  .frei einheit [0,9,18,3,12,10,9,13,10,10,13,9,10,12,3,18,9,0] (by decide +kernel)
/-- Row 5. -/
theorem acht19_z5 : Aus 8 19 5 5 5 :=
  .frei einheit [0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0] (by decide +kernel)
/-- Row 6. -/
theorem acht19_z6 : Aus 8 19 6 4 2 :=
  .frei einheit [0,0,1,1,0,1,1,1,1,1,1,1,1,1,0,1,1,0] (by decide +kernel)
/-- Row 7. -/
theorem acht19_z7 : Aus 8 19 5 5 2 :=
  .frei einheit [0,2,2,0,2,1,2,2,2,2,2,2,1,2,0,2,2,0] (by decide +kernel)

theorem acht19 (s : ℕ) : Aus 8 19 6 4 s := by
  rcases (by omega : s < 2 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ 4 < s) with b | rfl | rfl | rfl | b
  · exact .leer (by omega)
  · exact acht19_z6
  · exact acht19_z1
  · exact acht19_z2
  · exact .leer (by omega)

theorem acht19m (s : ℕ) : Aus 8 19 5 5 s := by
  rcases (by omega : s < 2 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ 5 < s) with
    b | rfl | rfl | rfl | rfl | b
  · exact .leer (by omega)
  · exact acht19_z7
  · exact acht19_z3
  · exact acht19_z4
  · exact acht19_z5
  · exact .leer (by omega)

theorem acht22_null : Aus 8 22 4 4 0 :=
  .frei einheit [0,0,7,4,4,5,5,6,6,7,7,7,6,6,5,5,4,4,7,0,0] (by decide +kernel)

section
variable {d n k p : ℕ} {c : Finset (Fin d) → Fin k} {P L H : Finset (Fin k)}

theorem Auf.abzug (h : System c P L H) {B L' H' : Finset (Fin k)} {X Y : Finset (Fin d)}
    (XY : X ⊆ Y) (size : Y.card = X.card + n) (BP : B ⊆ P) (Pp : P.card = p + B.card)
    (weg : ∀ x, X ⊂ x → x ⊂ Y → c x ∉ B)
    (lB : ∀ t ∈ L', t ∉ B) (hB : ∀ t ∈ H', t ∉ B)
    (lo : ∀ t ∈ L', t ∈ L ∨ ∃ g, Offen g ∧ c g = t ∧ g ⊆ X)
    (hi : ∀ t ∈ H', t ∈ H ∨ ∃ g, Offen g ∧ c g = t ∧ Y ⊆ g)
    (aus : ∀ s, Aus p n L'.card H'.card s) : False := by
  have lP : L' ⊆ P \ B := fun t ht => mem_sdiff.mpr ⟨by
    rcases lo t ht with a | ⟨g, o, rfl, _⟩
    · exact h.teilL a
    · exact h.farben g o, lB t ht⟩
  have hP : H' ⊆ P \ B := fun t ht => mem_sdiff.mpr ⟨by
    rcases hi t ht with a | ⟨g, o, rfl, _⟩
    · exact h.teilH a
    · exact h.farben g o, hB t ht⟩
  obtain ⟨e, _, _, st⟩ := h.intervall XY size lP hP (fun x a b =>
    ⟨offen_zwischen a b, mem_sdiff.mpr ⟨h.farben x (offen_zwischen a b), weg x a b⟩⟩) lo hi
  exact aus _ k _ _ _ _ st (by rw [card_sdiff_of_subset BP]; omega) rfl rfl rfl

theorem Auf.antikette (h : System c P L H) (F : Finset (Finset (Fin d)))
    (hF : ∀ x ∈ F, Offen x ∧ c x ∈ L ∩ H)
    (anti : ∀ x ∈ F, ∀ y ∈ F, x ⊆ y → x = y) : F.card ≤ 5 * (L ∩ H).card := by
  refine card_le_mul_card_image_of_maps_to (f := c) (fun x hx => (hF x hx).2) 5 fun t ht => ?_
  by_contra! big
  obtain ⟨E, sub, six⟩ := exists_subset_card_eq (show 6 ≤ _ from big)
  obtain ⟨tL, tH⟩ := mem_inter.mp ht
  exact h.beide t tL tH ⟨E, six, fun x hx =>
      ⟨(mem_filter.mp (sub hx)).2, (hF x (mem_filter.mp (sub hx)).1).1⟩,
    fun x hx y hy ne s => ne (anti x (mem_filter.mp (sub hx)).1 y (mem_filter.mp (sub hy)).1 s)⟩

end

/-! ### The forbidden pattern -/

theorem Auf.muster {d k p : ℕ} {c : Finset (Fin (d+4)) → Fin k} {P L H : Finset (Fin k)}
    (h : System c P L H) (Pp : P.card = p + 1) (aus : ∀ s, Aus p d L.card H.card s)
    {t : Fin k} (tL : t ∈ L) (tH : t ∈ H) {Q : Finset (Fin (d+4))} (Q4 : Q.card = 4) :
    ∃ X ⊆ Q, X.card = 2 ∧ (c X ∈ L ∨ c Xᶜ ∈ H) := by
  by_contra! neu
  have hit : ∀ X, ∃ S, X ∈ Q.powersetCard 2 → Offen S ∧ c S = t ∧ S ∩ Q = X := by
    intro X
    by_cases hX : X ∈ Q.powersetCard 2
    swap
    · exact ⟨X, fun a => (hX a).elim⟩
    obtain ⟨XQ, X2⟩ := mem_powersetCard.mp hX
    have Y2 : (Q \ X).card = 2 := by rw [card_sdiff_of_subset XQ]; omega
    have XY : X ⊆ (Q \ X)ᶜ := fun a ha => by simp [ha]
    have Yc : (Q \ X)ᶜ.card = d + 2 := by rw [card_compl, Fintype.card_fin]; omega
    have oX : Offen X := offen_iff.mpr ⟨by omega, by omega⟩
    have nX := (neu X XQ X2).1
    have nY := (neu (Q \ X) sdiff_subset Y2).2
    by_contra! none
    refine h.abzug (p := p) (n := d) (B := {t}) (L' := insert (c X) (L.erase t))
      (H' := insert (c (Q \ X)ᶜ) (H.erase t)) XY (by omega)
      (singleton_subset_iff.mpr (h.teilL tL)) (by simpa using Pp) ?_ ?_ ?_ ?_ ?_ ?_
    · intro x a b m
      refine (none x).2 (offen_zwischen a b) (mem_singleton.mp m) ?_
      ext i
      have ai (m : i ∈ X) : i ∈ x := a.subset m
      have bi (m : i ∈ x) : i ∈ (Q \ X)ᶜ := b.subset m
      have qi (m : i ∈ X) : i ∈ Q := XQ m
      simp only [mem_compl, mem_sdiff] at bi
      simp only [mem_inter]
      tauto
    · intro u hu m
      rw [mem_singleton.mp m] at hu
      rcases mem_insert.mp hu with e | hu
      · exact nX (e ▸ tL)
      · exact notMem_erase _ _ hu
    · intro u hu m
      rw [mem_singleton.mp m] at hu
      rcases mem_insert.mp hu with e | hu
      · exact nY (e ▸ tH)
      · exact notMem_erase _ _ hu
    · intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact .inr ⟨X, oX, rfl, Subset.refl _⟩
      · exact .inl (mem_of_mem_erase hu)
    · intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact .inr ⟨_, offen_iff.mpr ⟨by omega, by omega⟩, rfl, Subset.refl _⟩
      · exact .inl (mem_of_mem_erase hu)
    · rw [card_insert_of_notMem fun m => nX (mem_of_mem_erase m), card_erase_add_one tL,
        card_insert_of_notMem fun m => nY (mem_of_mem_erase m), card_erase_add_one tH]
      exact aus
  choose S hS using hit
  have spur : ∀ X ∈ Q.powersetCard 2, ∀ Y ∈ Q.powersetCard 2, S X ⊆ S Y → X = Y := by
    intro X hX Y hY s
    refine eq_of_subset_of_card_le ?_ (by
      rw [(mem_powersetCard.mp hX).2, (mem_powersetCard.mp hY).2])
    rw [← (hS X hX).2.2, ← (hS Y hY).2.2]
    exact inter_subset_inter s (Subset.refl _)
  refine h.beide t tL tH ⟨(Q.powersetCard 2).image S, ?_, ?_, ?_⟩
  · rw [card_image_iff.mpr fun X hX Y hY e =>
      spur X (mem_coe.mp hX) Y (mem_coe.mp hY) (Eq.subset e), card_powersetCard, Q4]
    rfl
  · intro x hx
    obtain ⟨X, hX, rfl⟩ := mem_image.mp hx
    exact ⟨(hS X hX).2.1, (hS X hX).1⟩
  · intro x hx y hy ne s
    obtain ⟨X, hX, rfl⟩ := mem_image.mp (mem_coe.mp hx)
    obtain ⟨Y, hY, rfl⟩ := mem_image.mp (mem_coe.mp hy)
    exact ne (by rw [spur X hX Y hY s])

/-! ### Four common colours -/

theorem gierig {α : Type*} [DecidableEq α] (E : Finset (Finset α)) (two : ∀ e ∈ E, e.card = 2)
    (V : Finset α) (g : ℕ) (few : 2 * E.card < V.card * (g+1)) :
    ∃ v ∈ V, ∃ W ⊆ V.erase v, V.card ≤ W.card + g + 1 ∧ ∀ w ∈ W, {v, w} ∉ E := by
  have : ∃ v ∈ V, (E.filter fun e => v ∈ e).card ≤ g := by
    by_contra! big
    have low : V.card * (g+1) ≤ ∑ v ∈ V, (E.filter fun e => v ∈ e).card := by
      simpa using card_nsmul_le_sum V _ (g+1) fun v hv => big v hv
    have high : ∑ v ∈ V, (E.filter fun e => v ∈ e).card ≤ E.card * 2 := by
      simp only [card_filter]
      rw [sum_comm]
      refine (sum_le_card_nsmul _ _ 2 fun e he => ?_).trans (by simp)
      rw [← card_filter, ← two e he]
      exact card_le_card fun v hv => (mem_filter.mp hv).2
    omega
  obtain ⟨v, vV, deg⟩ := this
  refine ⟨v, vV, (V.erase v).filter fun w => {v, w} ∉ E, filter_subset _ _, ?_,
    fun w hw => (mem_filter.mp hw).2⟩
  have bad : ((V.erase v).filter fun w => {v, w} ∈ E).card ≤ (E.filter fun e => v ∈ e).card := by
    refine card_le_card_of_injOn (fun w => {v, w}) (fun w hw => ?_) fun a ha b hb e => ?_
    · exact mem_coe.mpr (mem_filter.mpr ⟨(mem_filter.mp (mem_coe.mp hw)).2, by simp⟩)
    · have av := (mem_erase.mp (mem_filter.mp (mem_coe.mp ha)).1).1
      have : a ∈ ({v, b} : Finset α) := by
        rw [← show ({v, a} : Finset α) = {v, b} from e]; simp
      simpa [av] using this
  have := card_filter_add_card_filter_not (s := V.erase v) (fun w => {v, w} ∈ E)
  rw [card_erase_of_mem vV] at this
  have := card_pos.mpr ⟨v, vV⟩
  omega

theorem vier_frei (E : Finset (Finset (Fin 22))) (two : ∀ e ∈ E, e.card = 2) (few : E.card ≤ 40) :
    ∃ Q : Finset (Fin 22), Q.card = 4 ∧ ∀ X ⊆ Q, X.card = 2 → X ∉ E := by
  obtain ⟨x, _, A, Ax, A18, hx⟩ := gierig E two univ 3 (by simp; omega)
  rw [card_univ, Fintype.card_fin] at A18
  obtain ⟨y, yA, B, By, B13, hy⟩ := gierig E two A 4 (by omega)
  obtain ⟨z, zB, C, Cz, C6, hz⟩ := gierig E two B 6 (by omega)
  obtain ⟨w, wC⟩ := card_pos.mp (show 0 < C.card by omega)
  have zA := mem_of_mem_erase (By zB)
  have wB := mem_of_mem_erase (Cz wC)
  have wA := mem_of_mem_erase (By wB)
  have yx := ne_of_mem_erase (Ax yA)
  have zx := ne_of_mem_erase (Ax zA)
  have wx := ne_of_mem_erase (Ax wA)
  have zy := ne_of_mem_erase (By zB)
  have wy := ne_of_mem_erase (By wB)
  have wz := ne_of_mem_erase (Cz wC)
  refine ⟨{x, y, z, w}, by
    simp [yx.symm, zx.symm, wx.symm, zy.symm, wy.symm, wz.symm], fun X XQ X2 m => ?_⟩
  obtain ⟨a, b, ab, rfl⟩ := card_eq_two.mp X2
  have ha := XQ (mem_insert_self a _)
  have hb := XQ (mem_insert_of_mem (mem_singleton_self b))
  have m' : {b, a} ∈ E := by rwa [pair_comm]
  simp only [mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    first
    | exact ab rfl
    | exact hx _ ‹_› m
    | exact hx _ ‹_› m'
    | exact hy _ ‹_› m
    | exact hy _ ‹_› m'
    | exact hz _ ‹_› m
    | exact hz _ ‹_› m'

/-- **Four common colours.** -/
theorem acht22_vier : Aus 8 22 4 4 4 := by
  intro k c P L H st p8 l4 h4 s4
  have eL : L ∩ H = L := eq_of_subset_of_card_le inter_subset_left (by omega)
  have eH : L ∩ H = H := eq_of_subset_of_card_le inter_subset_right (by omega)
  let E (c : Finset (Fin 22) → Fin k) := (univ.powersetCard 2).filter fun X => c X ∈ L ∩ H
  have E20 (c : Finset (Fin 22) → Fin k) (L' H' : Finset (Fin k)) (e : L' ∩ H' = L ∩ H)
      (st : System c P L' H') : (E c).card ≤ 20 := by
    have r2 {x} (hx : x ∈ E c) : x.card = 2 := (mem_powersetCard.mp (mem_filter.mp hx).1).2
    have := st.antikette (E c) (fun x hx => ⟨offen_iff.mpr (by have := r2 hx; omega), by
      rw [e]; exact (mem_filter.mp hx).2⟩) fun x hx y hy s =>
        eq_of_subset_of_card_le s (by rw [r2 hx, r2 hy])
    rw [e, s4] at this
    exact this
  obtain ⟨Q, Q4, free⟩ := vier_frei (E c ∪ E (dual c)) (fun e he => by
      rcases mem_union.mp he with h | h <;> exact (mem_powersetCard.mp (mem_filter.mp h).1).2)
    ((card_union_le _ _).trans (Nat.add_le_add (E20 c L H rfl st)
      (E20 (dual c) H L (inter_comm _ _) st.spiegel)))
  obtain ⟨t, ht⟩ := card_pos.mp (show 0 < (L ∩ H).card by omega)
  obtain ⟨X, XQ, X2, m⟩ := st.muster (d := 18) (p := 7) p8
    (by rw [l4, h4]; exact sieben18voll) (mem_inter.mp ht).1 (mem_inter.mp ht).2 Q4
  have X' : X ∈ (univ : Finset (Fin 22)).powersetCard 2 := mem_powersetCard.mpr ⟨subset_univ _, X2⟩
  refine free X XQ X2 (mem_union.mpr ?_)
  rcases m with m | m
  · exact .inl (mem_filter.mpr ⟨X', by rwa [eL]⟩)
  · exact .inr (mem_filter.mpr ⟨X', by rw [eH]; exact m⟩)

end Kern
