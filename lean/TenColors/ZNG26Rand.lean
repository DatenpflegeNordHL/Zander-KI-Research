/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNG26

open Finset
namespace Kern.ZN.G26
variable {k : ℕ} {c : Finset (Fin 26) → Fin k} {P L H : Finset (Fin k)} {t : Fin k}

theorem Data.rand (h : Data c P L H) (gc : Geschlossen c P L H) (hT : L ∩ H = {t}) {V : Finset (Fin 26)}
    (v19 : 18 ≤ V.card) (vL : c V ∈ L) (vt : c V ≠ t) : False := by
  obtain ⟨tL, tH⟩ := mem_inter.mp (show t ∈ L ∩ H by simp [hT])
  let K : Finset (Fin k) := {c V}
  let M := (univ : Finset (Finset (Fin 26))).filter fun x =>
    (x ⊆ V ∧ Stelle x ∧ c x ∈ insert t K) ∧ ∀ y, y ⊂ x → Stelle y → c y ≠ c x
  have memM {x} : x ∈ M ↔ (x ⊆ V ∧ Stelle x ∧ c x ∈ insert t K) ∧
      ∀ y, y ⊂ x → Stelle y → c y ≠ c x := by
    simp only [M, mem_filter, mem_univ, true_and]
  have Mc : M.card ≤ 5 * (insert t K).card := by
    refine card_le_mul_card_image_of_maps_to (f := c) (fun x hx => (memM.mp hx).1.2.2) 5
      fun s hs => ?_
    by_contra! big
    obtain ⟨F, sub, F6⟩ := exists_subset_card_eq (show 6 ≤ _ from big)
    have inf (x) (hx : x ∈ F) := mem_filter.mp (sub hx)
    have six : Sechs c s fun x => Offen x ∧ x ⊆ V ∧ Stelle x := by
      refine ⟨F, F6, fun x hx => ?_, fun x hx y hy ne xy => ?_⟩
      · obtain ⟨xM, cx⟩ := inf x hx
        obtain ⟨⟨a, b, _⟩, _⟩ := memM.mp xM
        exact ⟨cx, offen_iff.mpr (by rcases b with b|b|b <;> omega), a, b⟩
      · obtain ⟨xM, cx⟩ := inf x hx
        obtain ⟨yM, cy⟩ := inf y hy
        exact (memM.mp yM).2 x (Finset.ssubset_iff_subset_ne.mpr ⟨xy, ne⟩) (memM.mp xM).1.2.1
          (cx.trans cy.symm)
    rcases mem_insert.mp hs with rfl | hs
    · exact h.st.beide _ tL tH (six.mono fun x hx => hx.1)
    · rw [mem_singleton.mp hs] at six
      refine gc.unten V trivial vL ?_
      refine six.mono fun x hx => ⟨trivial, Finset.ssubset_iff_subset_ne.mpr
        ⟨hx.2.1, fun r => ?_⟩⟩
      have := hx.2.2
      rw [r] at this
      rcases this with r | r | r <;> omega
  have pick : ∀ x : Finset (Fin 26), ∃ e : Finset (Fin 26), x ∈ M → e ⊆ x ∧ e.card = 2 := by
    intro x
    by_cases hx : x ∈ M
    · obtain ⟨e, a, b⟩ := exists_subset_card_eq (show 2 ≤ x.card by
        rcases (memM.mp hx).1.2.1 with r | r | r <;> omega)
      exact ⟨e, fun _ => ⟨a, b⟩⟩
    · exact ⟨∅, fun a => (hx a).elim⟩
  choose f hf using pick
  have small := (card_image_le (f := f) (s := M) |>.trans Mc).trans
    (Nat.mul_le_mul_left _ (card_insert_le _ _))
  have g : Eins8Graph V (M.image f) := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := mem_image.mp he
    exact ⟨(hf x hx).2, (hf x hx).1.trans (memM.mp hx).1.1⟩
  have cover : ∀ x ⊆ V, Stelle x → c x ∈ insert t K → ∃ e ∈ M.image f, e ⊆ x := by
    intro x xB rx cx
    obtain ⟨y, hy, min⟩ := exists_min_image
      (x.powerset.filter fun y => Stelle y ∧ c y = c x) card
      ⟨x, mem_filter.mpr ⟨mem_powerset_self x, rx, rfl⟩⟩
    obtain ⟨yx, ry, cy⟩ := mem_filter.mp hy
    rw [mem_powerset] at yx
    have yM : y ∈ M := memM.mpr ⟨⟨yx.trans xB, ry, by rw [cy]; exact cx⟩, fun z zy rz cz => by
      have := min z (mem_filter.mpr ⟨mem_powerset.mpr (zy.subset.trans yx), rz, cz.trans cy⟩)
      have := card_lt_card zy
      omega⟩
    exact ⟨f y, mem_image_of_mem _ yM, (hf y yM).1.trans yx⟩

  have sz : K.card = 1 := card_singleton _
  obtain ⟨S, SV, frei, gr⟩ := eins8_unabh 2 _ rfl g
  have Ksub : insert t K ⊆ L := insert_subset tL (singleton_subset_iff.mpr vL)
  have zwei : (L \ insert t K).card = 2 := by
    rw [card_sdiff_of_subset Ksub, h.l4, card_insert_of_notMem, sz]
    simp [K, Ne.symm vt]
  obtain ⟨a, b, ab, eq⟩ := card_eq_two.mp zwei
  have sub : ({a,b} : Finset (Fin k)) ⊆ L := eq ▸ (sdiff_subset : L \ insert t K ⊆ L)
  have choice (X) (xs : X ⊆ S) (rx : Stelle X) (cl : c X ∈ L) : c X = a ∨ c X = b := by
    have hx : c X ∈ L \ insert t K := mem_sdiff.mpr ⟨cl, fun m => by
      obtain ⟨e, he, ex⟩ := cover X (xs.trans SV) rx m
      exact frei e he (ex.trans xs)⟩
    simpa [eq] using hx
  obtain ⟨Y,ys,y9⟩ := exists_subset_card_eq (by omega : 9 ≤ S.card)
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < Y.card)
  obtain ⟨y,hy,yx⟩ := exists_mem_ne (s := Y) (by omega) x
  have swap (i) (il : i ∈ L) (Q) (qy : Q ⊆ Y) (q4 : Q.card = 4)
      (all : ∀ U ⊆ Q, U.card = 2 → c U = i) : (c Q = a ∨ c Q = b) ∧ c Q ≠ i := by
    have z := h.vierer gc q4 il (by
      refine sechs_ebene (r := 2) (F := powersetCard 2 Q)
        (by rw [card_powersetCard,q4]; decide) ?_ (fun _ m => (mem_powersetCard.mp m).2)
      intro U hu
      obtain ⟨us,u2⟩ := mem_powersetCard.mp hu
      exact ⟨all U us u2,offen_iff.mpr (by omega),echt us (by omega)⟩)
    exact ⟨choice Q (qy.trans ys) (.inr (.inl q4)) z.1,z.2⟩
  have la : a ∈ L := sub (by simp)
  have lb : b ∈ L := sub (by simp)
  obtain ⟨Z,zy,z6,ra,rb⟩ := schluss_sechser c (a := a) (b := b) y9 hx hy yx.symm
    (fun U uy u2 _ => choice U (uy.trans ys) (.inl u2) (h.old _ (offen_iff.mpr (by omega)) u2.le))
    (fun Q qy q4 _ all => let z := swap _ la Q qy q4 all; z.1.resolve_left z.2)
    (fun Q qy q4 _ all => let z := swap _ lb Q qy q4 all; z.1.resolve_right z.2)
  have help (i) (z : Sechs c i (fun T => T ⊂ Z ∧ (T.card = 2 ∨ T.card = 4))) :
      Sechs c i fun T => Offen T ∧ T ⊂ Z :=
    z.mono fun T m => ⟨offen_iff.mpr (by rcases m.2 with r|r <;> omega),m.1⟩
  obtain ⟨l,na,nb⟩ := h.sechser gc z6 la lb ab (help a ra) (help b rb)
  exact nb ((choice Z (zy.trans ys) (.inr (.inr z6)) l).resolve_left na)
end Kern.ZN.G26
