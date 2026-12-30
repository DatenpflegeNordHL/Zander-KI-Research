/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNV28
import TenColors.ZNMehr14

open Finset
namespace Kern.ZN
abbrev Punkt := Fin 21
abbrev Stelle21 := Finset Punkt
abbrev Bild21 := Stelle21 → Option (Fin 3)

structure Feld (f : Bild21) (B : Finset Stelle21) : Prop where
  few : B.card ≤ 5
  nine : ∀ X ∈ B, X.card = 9
  klein : ∀ X, X ≠ ∅ → X.card ≤ 2 → ∃ t, f X = some t
  sperre : ∀ X t, GesperrtAlle f t X → f X ≠ some t
  vier : ∀ X, X.card = 4 → ∀ t, GesperrtAlle f t X → ∃ s, s ≠ t ∧ f X = some s
  sechs : ∀ X, X.card = 6 → ∀ s t, s ≠ t → GesperrtAlle f s X → GesperrtAlle f t X →
    ∃ r, r ≠ s ∧ r ≠ t ∧ f X = some r
  neun : ∀ X, X.card = 9 → X ∉ B → ∃ t, ¬ GesperrtAlle f t X

variable {k n : ℕ} {c : Finset (Fin n) → Fin k} {P L H : Finset (Fin k)} {t : Fin k}

theorem wahl21 (hn : 26 ≤ n) (st : System c P L H) (hT : L ∩ H = {t}) :
    ∃ V : Finset (Fin n), V.card = 21 ∧ ∀ x ⊆ V, Offen x → c x ≠ t := by
  let D := (univ : Finset (Finset (Fin n))).filter fun x => Offen x ∧ c x = t
  let M := D.filter fun x => ∀ y ∈ D, y ⊆ x → y = x
  have small : M.card ≤ 5 := by
    have := st.antikette M (fun x hx => by
      obtain ⟨ox,cx⟩ := (mem_filter.mp (mem_filter.mp hx).1).2
      exact ⟨ox,by rw [hT,mem_singleton]; exact cx⟩)
      (fun x hx y hy => (mem_filter.mp hy).2 x (mem_filter.mp hx).1)
    simpa [hT] using this
  have pick (x) : ∃ a : Fin n, x ∈ M → a ∈ x := by
    by_cases m : x ∈ M
    · obtain ⟨a,u⟩ := ne_empty_iff_nonempty.mp (mem_filter.mp (mem_filter.mp m).1).2.1.1
      exact ⟨a,fun _ => u⟩
    exact ⟨⟨0,by omega⟩,fun h => False.elim (m h)⟩
  choose p hp using pick
  obtain ⟨V,u,v⟩ := exists_subset_card_eq (s := (M.image p)ᶜ) (n := 21)
    (by rw [card_compl,Fintype.card_fin];have := card_image_le (s := M) (f := p);omega)
  refine ⟨V,v,fun x s ox e => ?_⟩
  obtain ⟨y,hy,min⟩ := exists_min_image (D.filter fun y => y ⊆ x) card
    ⟨x,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ox,e⟩,Subset.rfl⟩⟩
  obtain ⟨yd,yx⟩ := mem_filter.mp hy
  have ym : y ∈ M := mem_filter.mpr ⟨yd,fun z zd zy =>
    eq_of_subset_of_card_le zy (min z (mem_filter.mpr ⟨zd,zy.trans yx⟩))⟩
  exact mem_compl.mp (u (s (yx (hp _ ym)))) (mem_image_of_mem p ym)

theorem feld21_bild (hn : 26 ≤ n) (st : System c P L H) (l4 : L.card = 4) (s1 : (L ∩ H).card = 1)
    (old : ∀ X, Offen X → X.card ≤ 2 → c X ∈ L)
    (four : ∀ {X : Finset (Fin n)}, X.card = 4 → ∀ {s}, s ∈ L →
      Sechs c s (fun y => Offen y ∧ y ⊂ X) → c X ∈ L ∧ c X ≠ s)
    (six : ∀ {X : Finset (Fin n)}, X.card = 6 → ∀ {s r}, s ∈ L → r ∈ L → s ≠ r →
      Sechs c s (fun y => Offen y ∧ y ⊂ X) → Sechs c r (fun y => Offen y ∧ y ⊂ X) →
      c X ∈ L ∧ c X ≠ s ∧ c X ≠ r)
    (bad : ∀ {t}, L ∩ H = {t} → ∀ {X : Finset (Fin n)}, X.card = 9 →
      (∀ s ∈ L \ H, Sechs c s fun y => Offen y ∧ y ⊂ X) → c X ≠ t →
      (∀ Y, X ⊆ Y → Y.card = 10 → c Y ≠ t) → False) :
    ∃ (f : Bild21) (B : Finset Stelle21) (e : Punkt ↪ Fin n) (w : Fin 3 → Fin k),
      (∀ i, w i ∈ L \ H) ∧ (∀ X i, f X = some i ↔ c (X.map e) = w i) ∧ Feld f B := by
  obtain ⟨t,hT⟩ := card_eq_one.mp s1
  obtain ⟨V,v,frei⟩ := wahl21 hn st hT
  let e : Punkt ↪ Fin n := (V.orderEmbOfFin v).toEmbedding
  have eV (X : Stelle21) : X.map e ⊆ V := fun a ha => by
    obtain ⟨i, _, rfl⟩ := mem_map.mp ha
    exact V.orderEmbOfFin_mem v i
  have op {X : Stelle21} (ne : X ≠ ∅) : Offen (X.map e) := by
    have := card_pos.mpr (ne_empty_iff_nonempty.mp ne)
    have := card_le_card (eV X)
    apply offen_iff.mpr
    simp only [card_map] at *
    omega
  let W := (univ : Finset (Finset (Fin n))).filter fun x => x.card = 10 ∧ c x = t
  have W5 : W.card ≤ 5 := by
    have := st.antikette W (fun x hx => by
      obtain ⟨x10,cx⟩ := (mem_filter.mp hx).2
      exact ⟨offen_iff.mpr (by omega),by rw [hT,mem_singleton];exact cx⟩)
      (fun x hx y hy s => eq_of_subset_of_card_le s (by
        rw [(mem_filter.mp hx).2.1,(mem_filter.mp hy).2.1]))
    simpa [s1] using this
  let B := ((univ : Stelle21).powersetCard 9).filter fun X => X.map e ∈ W.image (· ∩ V)
  have B5 : B.card ≤ 5 := by
    have sub : B.image (·.map e) ⊆ W.image (· ∩ V) := by
      intro z m
      obtain ⟨x,hx,rfl⟩ := mem_image.mp m
      exact (mem_filter.mp hx).2
    have := (card_le_card sub).trans (card_image_le.trans W5)
    rwa [card_image_of_injective _ (map_injective e)] at this
  have ohne {s} (sL : s ∈ L) (st : s ≠ t) : s ∈ L \ H := mem_sdiff.mpr ⟨sL, fun m =>
    st (mem_singleton.mp (hT ▸ mem_inter.mpr ⟨sL, m⟩))⟩
  have drei : (L \ H).card = 3 := by
    have := card_sdiff_add_card_inter L H
    omega
  let σ : ↥(L \ H) ≃ Fin 3 := equivFinOfCardEq drei
  let f (x : Stelle21) : Option (Fin 3) :=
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
  have farbe (x : Stelle21) (ne : x ≠ ∅) (xL : c (x.map e) ∈ L) :
      ∃ i, f x = some i :=
    ⟨σ ⟨_,ohne xL (frei _ (eV x) (op ne))⟩,fw.mpr (by simp [w])⟩
  have heb {i X} (g : GesperrtAlle f i X) : Sechs c (w i) fun y => Offen y ∧ y ⊂ X.map e := by
    obtain ⟨F, six, hF, anti⟩ := g
    refine ⟨F.image (·.map e), by rw [card_image_of_injective _ (map_injective e), six], ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      obtain ⟨a, b, r⟩ := hF y hy
      exact ⟨fw.mp a, op b, map_ssubset_map.mpr r⟩
    · intro x hx y hy ne sub
      obtain ⟨a, ha, rfl⟩ := mem_image.mp (mem_coe.mp hx)
      obtain ⟨b, hb, rfl⟩ := mem_image.mp (mem_coe.mp hy)
      exact anti a ha b hb (fun r => ne (by rw [r])) (map_subset_map.mp sub)
  refine ⟨f,B,e,w,wm,fun _ _ => fw,B5,fun X m => (mem_powersetCard.mp (mem_filter.mp m).1).2,
    fun X ne a => farbe X ne (old _ (op ne) (by rwa [card_map])),
    fun X i a e' => ?_,fun X x i a => ?_,fun X x i j ne a b => ?_,fun X x nb => ?_⟩
  · have ne : X ≠ ∅ := by
      obtain ⟨F,d,m,_⟩ := a
      obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < F.card)
      have := card_lt_card (m z hz).2.2
      intro q
      rw [q,card_empty] at this
      omega
    exact st.gesperrt (mem_sdiff.mp (wm i)).1 (heb a) (op ne) Subset.rfl (fw.mp e')
  · obtain ⟨l,r⟩ := four (by rw [card_map,x]) (mem_sdiff.mp (wm i)).1 (heb a)
    obtain ⟨j,hj⟩ := farbe X (by intro h;rw [h,card_empty] at x;omega) l
    exact ⟨j,fun q => r (by rw [← q];exact fw.mp hj),hj⟩
  · obtain ⟨q,r,s⟩ := six (by rw [card_map,x]) (mem_sdiff.mp (wm i)).1
      (mem_sdiff.mp (wm j)).1 (fun r => ne (wi r)) (heb a) (heb b)
    obtain ⟨l,hl⟩ := farbe X (by intro h;rw [h,card_empty] at x;omega) q
    exact ⟨l,fun e' => r (by rw [← e'];exact fw.mp hl),fun e' => s (by rw [← e'];exact fw.mp hl),hl⟩
  · by_contra! all
    refine bad hT (X := X.map e) (by rw [card_map,x]) (fun s hs => ?_)
      (frei _ (eV X) (offen_iff.mpr (by rw [card_map];omega))) ?_
    · have := heb (all (σ ⟨s,hs⟩))
      rwa [show w (σ ⟨s,hs⟩) = s by simp [w]] at this
    intro Y xy y tY
    have yw : Y ∈ W := mem_filter.mpr ⟨mem_univ _,y,tY⟩
    have eq : X.map e = Y ∩ V := by
      refine eq_of_subset_of_card_le (subset_inter xy (eV X)) ?_
      have gt : (Y ∩ V).card < Y.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨inter_subset_left,fun a => frei _ (show Y ⊆ V by nth_rw 1 [← a];exact inter_subset_right)
          (offen_iff.mpr (by omega)) tY⟩)
      rw [card_map];omega
    exact nb (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,x⟩,mem_image.mpr ⟨Y,yw,eq.symm⟩⟩)
theorem feld21 (hn : 26 ≤ n) (st : System c P L H) (l4 : L.card = 4) (s1 : (L ∩ H).card = 1)
    (old : ∀ X, Offen X → X.card ≤ 2 → c X ∈ L)
    (four : ∀ {X : Finset (Fin n)}, X.card = 4 → ∀ {s}, s ∈ L →
      Sechs c s (fun y => Offen y ∧ y ⊂ X) → c X ∈ L ∧ c X ≠ s)
    (six : ∀ {X : Finset (Fin n)}, X.card = 6 → ∀ {s r}, s ∈ L → r ∈ L → s ≠ r →
      Sechs c s (fun y => Offen y ∧ y ⊂ X) → Sechs c r (fun y => Offen y ∧ y ⊂ X) →
      c X ∈ L ∧ c X ≠ s ∧ c X ≠ r)
    (bad : ∀ {t}, L ∩ H = {t} → ∀ {X : Finset (Fin n)}, X.card = 9 →
      (∀ s ∈ L \ H, Sechs c s fun y => Offen y ∧ y ⊂ X) → c X ≠ t →
      (∀ Y, X ⊆ Y → Y.card = 10 → c Y ≠ t) → False) :
    ∃ f B, Feld f B := by
  obtain ⟨f,B,_,_,_,_,h⟩ := feld21_bild hn st l4 s1 old four six bad
  exact ⟨f,B,h⟩
end Kern.ZN
