/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNV28Oben

open Finset
namespace Kern.ZN.V28

theorem cover (V : Finset (Fin 28)) (v : V.card = 21) (F : Finset (Finset (Fin 28)))
    (f : F.card ≤ 5) (hits : ∀ X ∈ F, (X ∩ V).card = 9) :
    ∃ B : Finset (Fin 28), B.card ≤ 3 ∧ ∀ X ∈ F, ∃ a ∈ X ∩ V, a ∈ B := by
  let I (a : Fin 28) := F.filter fun X => a ∈ X
  have simple (D : Finset (Finset (Fin 28))) (sub : D ⊆ F) :
      ∃ B : Finset (Fin 28), B.card ≤ D.card ∧ ∀ X ∈ D, ∃ a ∈ X ∩ V, a ∈ B := by
    have ch (X) : ∃ a : Fin 28, X ∈ D → a ∈ X ∩ V := by
      by_cases m : X ∈ D
      · obtain ⟨a,m⟩ := card_pos.mp (show 0 < (X ∩ V).card by rw [hits X (sub m)];decide)
        exact ⟨a,fun _ => m⟩
      exact ⟨0,fun h => False.elim (m h)⟩
    choose g h using ch
    exact ⟨D.image g,card_image_le,fun X m => ⟨g X,h X m,mem_image_of_mem g m⟩⟩
  by_cases small : F.card ≤ 3
  · obtain ⟨B,b,h⟩ := simple F Subset.rfl
    exact ⟨B,b.trans small,h⟩
  have sum : (∑ a ∈ V, (I a).card) = F.card * 9 := by
    simp_rw [I,card_filter]
    rw [sum_comm]
    have eq (X) (m : X ∈ F) : (∑ a ∈ V, if a ∈ X then 1 else 0 : ℕ) = 9 := by
      rw [← card_filter,show V.filter (· ∈ X) = X ∩ V by ext; simp [and_comm],hits X m]
    exact (sum_congr rfl eq).trans (by simp)
  have ex : ∃ a ∈ V, F.card ≤ (I a).card + 2 := by
    by_contra! no
    have b := sum_le_sum (s := V) (f := fun a => (I a).card) (g := fun _ => F.card - 3)
      (fun a m => by have := no a m;omega)
    rw [sum,sum_const,nsmul_eq_mul,v] at b
    omega
  obtain ⟨a,m,ha⟩ := ex
  obtain ⟨B,b,h⟩ := simple (F \ I a) sdiff_subset
  rw [card_sdiff_of_subset (filter_subset _ _)] at b
  unfold I at ha
  refine ⟨insert a B,(card_insert_le _ _).trans (by omega),fun X n => ?_⟩
  by_cases p : a ∈ X
  · exact ⟨a,mem_inter.mpr ⟨p,m⟩,mem_insert_self _ _⟩
  obtain ⟨z,x,y⟩ := h X (mem_sdiff.mpr ⟨n,fun r => p (mem_filter.mp r).2⟩)
  exact ⟨z,x,mem_insert_of_mem y⟩

variable {k : ℕ} {c : Finset (Fin 28) → Fin k} {P L H : Finset (Fin k)} {t : Fin k}

theorem Data.pick (h : Data c P L H) (hT : L ∩ H = {t}) :
    ∃ V : Finset (Fin 28), 18 ≤ V.card ∧ (∀ x ⊆ V, 2 ≤ x.card → Offen x → c x ≠ t) ∧
      ∀ X ⊆ V, X.card = 9 → ¬ Block c L H X := by
  let D := (univ : Finset (Finset (Fin 28))).filter fun x => (Offen x ∧ c x = t) ∧ 2 ≤ x.card
  have memD {x} : x ∈ D ↔ (Offen x ∧ c x = t) ∧ 2 ≤ x.card := by
    simp only [D, mem_filter, mem_univ, true_and]
  let W := D.filter fun x => x.card = 9 + 1
  let M := D.filter fun x => (∀ y ∈ D, y ⊆ x → y = x) ∧ x.card ≠ 9 + 1 ∧ ∀ w ∈ W, ¬ w ⊆ x
  have MD {x} (hx : x ∈ M) := mem_filter.mp hx
  have WD {x} (hx : x ∈ W) := mem_filter.mp hx
  obtain ⟨Z, Z5, ZM, ZW, _⟩ := eins8_loeschen (j := 9) (n := 5) (by omega) M W
    (fun m hm => (memD.mp (MD hm).1).2) (fun w hw => (WD hw).2) (fun F sub anti => by
      have := h.st.antikette F (fun x hx => by
        have xD : x ∈ D := (mem_union.mp (sub hx)).elim (fun m => (MD m).1) fun m => (WD m).1
        exact ⟨(memD.mp xD).1.1, by rw [hT, mem_singleton]; exact (memD.mp xD).1.2⟩) anti
      rwa [h.s1] at this)
    (fun x hx y hy s => (MD hy).2.1 x (MD hx).1 s) (fun m hm w hw => (MD hm).2.2.2 w hw)
  have treff {x} (xZ : x ⊆ Zᶜ) (ox : Offen x) (x2 : 2 ≤ x.card) : c x ≠ t := by
    intro cx
    obtain ⟨y, hy, min⟩ := exists_min_image (D.filter fun y => y ⊆ x) card
      ⟨x, mem_filter.mpr ⟨memD.mpr ⟨⟨ox, cx⟩, x2⟩, Subset.refl _⟩⟩
    obtain ⟨yD, yx⟩ := mem_filter.mp hy
    have : ∃ a ∈ y, a ∈ Z := by
      by_cases y10 : y.card = 9 + 1
      · exact ZW y (mem_filter.mpr ⟨yD, y10⟩)
      have klein (z) (zD : z ∈ D) (zy : z ⊆ y) : z = y := eq_of_subset_of_card_le zy
        (min z (mem_filter.mpr ⟨zD, zy.trans yx⟩))
      exact ZM y (mem_filter.mpr ⟨yD, klein, y10, fun w hw s =>
        y10 (klein w (WD hw).1 s ▸ (WD hw).2)⟩)
    obtain ⟨a, ay, aZ⟩ := this
    exact mem_compl.mp (xZ (yx ay)) aZ
  obtain ⟨V,vz,v⟩ := exists_subset_card_eq (s := Zᶜ) (n := 21)
    (by rw [card_compl,Fintype.card_fin];omega)
  have W5 := h.st.antikette W (fun x hx =>
    ⟨(memD.mp (WD hx).1).1.1,by rw [hT,mem_singleton]; exact (memD.mp (WD hx).1).1.2⟩)
    (fun x hx y hy s => eq_of_subset_of_card_le s (by rw [(WD hx).2,(WD hy).2]))
  rw [h.s1] at W5
  let F := W.filter fun x => (x ∩ V).card = 9
  obtain ⟨B,b,g⟩ := cover V v F ((card_filter_le _ _).trans W5) (fun _ m => (mem_filter.mp m).2)
  refine ⟨V \ B,?_,fun x m a o => treff ((m.trans sdiff_subset).trans vz) o a, fun X m x sp => ?_⟩
  · have := le_card_sdiff B V
    omega
  have xv := m.trans sdiff_subset
  refine h.bad hT x sp (treff (xv.trans vz) (offen_iff.mpr (by omega)) (by omega)) ?_
  intro Y xy y tY
  have yw : Y ∈ W := mem_filter.mpr ⟨memD.mpr ⟨⟨offen_iff.mpr (by omega),tY⟩,by omega⟩,y⟩
  have eq : X = Y ∩ V := by
    refine eq_of_subset_of_card_le (subset_inter xy xv) ?_
    have gt : (Y ∩ V).card < Y.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨inter_subset_left,fun e => treff ((show Y ⊆ V by nth_rw 1 [← e];exact inter_subset_right).trans vz)
        (offen_iff.mpr (by omega)) (by omega) tY⟩)
    omega
  obtain ⟨a,ax,ab⟩ := g Y (mem_filter.mpr ⟨yw,by rw [← eq,x]⟩)
  rw [← eq] at ax
  exact (mem_sdiff.mp (m ax)).2 ab
end Kern.ZN.V28
