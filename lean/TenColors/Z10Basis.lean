/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.L21Ende

open Finset
namespace Kern.ZN.Z10
set_option maxHeartbeats 6000000
theorem p94 : ∀ i, Aus 9 26 4 4 i := by
  have g26 := G26.from21 lokal21
  have p12_0_1_2_6 : Aus 9 12 7 8 6 :=
    zwoelfA
  have p12_1_0_1_7 : Aus 9 12 7 8 7 :=
    zwoelfB
  have p14_1_1_1_6 : Aus 9 14 7 7 6 :=
    innen (d := 12)
      ⟨fun _ => p12_1_0_1_7.dual, fun _ => p12_0_1_2_6.dual⟩
      G14.result
  have p16_1_1_2_5 : Aus 9 16 6 7 5 :=
    g16 p14_1_1_1_6
  have p16_2_0_1_6 : Aus 9 16 6 7 6 :=
    D0 (d := 14) (by decide) (by decide) (by decide) (by decide)
      ⟨fun _ => p14_2_0_0_7, fun _ => p14_1_1_1_6⟩
  have p18_1_1_3_2 : Aus 7 18 3 5 2 :=
    D1 (d := 16) (by decide) (by decide) (by decide)
      ⟨fun _ => (pad (pad p16_1_1_2_5)), fun _ => p16_0_2_3_2⟩
      ⟨fun _ => p14_1_0_2_3, fun _ => p14_0_1_3_2⟩
  have p18_1_2_2_4 : Aus 9 18 6 6 4 :=
    innen (d := 16)
      ⟨fun _ => p16_1_1_2_5.dual, fun _ => p16_0_2_3_4.dual⟩
      (R18.result ⟨fun _ => pad p14_1_1_1_6,fun _ => pad k14⟩)
  have p18_2_0_2_3 : Aus 7 18 3 5 3 :=
    D0 (d := 16) (by decide) (by decide) (by decide) (by decide)
      ⟨fun _ => (pad (pad p16_2_0_1_6)), fun _ => (pad (pad p16_1_1_2_5))⟩
  have p18_2_1_1_5 : Aus 9 18 6 6 5 :=
    D1 (d := 16) (by decide) (by decide) (by decide)
      ⟨fun _ => p16_2_0_1_6.dual, fun _ => p16_1_1_2_5.dual⟩
      ⟨fun _ => p14_2_0_0_6, fun _ => (pad p14_1_1_1_6)⟩
  have p18_3_0_0_6 : Aus 9 18 6 6 6 :=
    D0 (d := 16) (by decide) (by decide) (by decide) (by decide)
      ⟨fun h => by omega, fun _ => p16_2_0_1_6.dual⟩
  have p20_1_2_3_3 : Aus 9 20 5 6 3 :=
    D2 (d := 18) (by decide) (by decide) 2 (by decide)
      ⟨fun _ => p18_1_2_2_4, fun _ => p18_0_3_3_3⟩
      ⟨fun _ => (pad p16_1_1_2_5), fun _ => p16_0_2_3_3⟩
      ⟨fun _ => p14_1_0_2_4, fun _ => p14_0_1_3_3⟩
  have p20_2_1_2_4 : Aus 9 20 5 6 4 :=
    D1 (d := 18) (by decide) (by decide) (by decide)
      ⟨fun _ => p18_2_1_1_5, fun _ => p18_1_2_2_4⟩
      ⟨fun _ => (pad p16_2_0_1_6), fun _ => (pad p16_1_1_2_5)⟩
  have p20_3_0_1_5 : Aus 9 20 5 6 5 :=
    D0 (d := 18) (by decide) (by decide) (by decide) (by decide)
      ⟨fun _ => p18_3_0_0_6, fun _ => p18_2_1_1_5⟩
  have p22_1_3_3_2 : Aus 9 22 5 5 2 :=
    innen (d := 20)
      ⟨fun _ => p20_1_2_3_3.dual, fun _ => p20_0_3_4_2.dual⟩
      (R22.result
        ⟨fun _ => (pad p18_1_2_2_4), fun _ => p18_0_3_3_2⟩
        ⟨fun _ => (pad (pad p16_1_1_2_5)), fun _ => p16_0_2_3_2⟩)
  have p22_2_2_2_3 : Aus 9 22 5 5 3 :=
    D2 (d := 20) (by decide) (by decide) 2 (by decide)
      ⟨fun _ => p20_2_1_2_4.dual, fun _ => p20_1_2_3_3.dual⟩
      ⟨fun _ => (pad p18_2_1_1_5), fun _ => (pad p18_1_2_2_4)⟩
      ⟨fun _ => (pad (pad p16_2_0_1_6)), fun _ => (pad (pad p16_1_1_2_5))⟩
  have p22_3_1_1_4 : Aus 9 22 5 5 4 :=
    D1 (d := 20) (by decide) (by decide) (by decide)
      ⟨fun _ => p20_3_0_1_5.dual, fun _ => p20_2_1_2_4.dual⟩
      ⟨fun _ => (pad p18_3_0_0_6), fun _ => (pad p18_2_1_1_5)⟩
  have p22_4_0_0_5 : Aus 9 22 5 5 5 :=
    D0 (d := 20) (by decide) (by decide) (by decide) (by decide)
      ⟨fun h => by omega, fun _ => p20_3_0_1_5.dual⟩
  have p24_1_3_4_1 : Aus 9 24 4 5 1 :=
    k24
  have p24_2_2_3_2 : Aus 9 24 4 5 2 :=
    D2 (d := 22) (by decide) (by decide) 2 (by decide)
      ⟨fun _ => p22_2_2_2_3, fun _ => p22_1_3_3_2⟩
      ⟨fun _ => (pad p20_2_1_2_4), fun _ => (pad p20_1_2_3_3)⟩
      ⟨fun _ => p18_2_0_2_3, fun _ => p18_1_1_3_2⟩
  have p24_3_1_2_3 : Aus 9 24 4 5 3 :=
    D1 (d := 22) (by decide) (by decide) (by decide)
      ⟨fun _ => p22_3_1_1_4, fun _ => p22_2_2_2_3⟩
      ⟨fun _ => (pad p20_3_0_1_5), fun _ => (pad p20_2_1_2_4)⟩
  have p24_4_0_1_4 : Aus 9 24 4 5 4 :=
    D0 (d := 22) (by decide) (by decide) (by decide) (by decide)
      ⟨fun _ => p22_4_0_0_5, fun _ => p22_3_1_1_4⟩
  have p26_2_3_3_1 : Aus 9 26 4 4 1 :=
    innen (d := 24)
      ⟨fun _ => p24_2_2_3_2.dual, fun _ => p24_1_3_4_1.dual⟩
      (g26
        ⟨fun _ => p22_2_2_2_2, fun _ => p22_1_3_3_1⟩
        ⟨fun _ => p20_2_1_2_2, fun _ => p20_1_2_3_1⟩)
  have p26_3_2_2_2 : Aus 9 26 4 4 2 :=
    D2 (d := 24) (by decide) (by decide) 2 (by decide)
      ⟨fun _ => p24_3_1_2_3.dual, fun _ => p24_2_2_3_2.dual⟩
      ⟨fun _ => p22_3_1_1_3, fun _ => p22_2_2_2_2⟩
      ⟨fun _ => p20_3_0_1_3, fun _ => p20_2_1_2_2⟩
  have p26_4_1_1_3 : Aus 9 26 4 4 3 :=
    D1 (d := 24) (by decide) (by decide) (by decide)
      ⟨fun _ => p24_4_0_1_4.dual, fun _ => p24_3_1_2_3.dual⟩
      ⟨fun _ => p22_4_0_0_4, fun _ => p22_3_1_1_3⟩
  have p94 (i : ℕ) : Aus 9 26 4 4 i := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ 4 < i) with rfl|rfl|rfl|rfl|rfl|big
    · exact p26_1_4_4_0
    · exact p26_2_3_3_1
    · exact p26_3_2_2_2
    · exact p26_4_1_1_3
    · exact p94_vier p24_4_0_1_4
    · exact .leer (by omega)
  exact p94

theorem p83 : ∀ s, Aus 8 24 4 3 s :=
  paar_drei (r := 3) lokalB_vierundzwanzig le_rfl acht22 sieben20voll sechs18 anker64 anker54

variable {k d n : ℕ} {c : Finset (Fin d) → Fin k} {P L H : Finset (Fin k)}

theorem alt (st : System c P L H) {D : Finset (Fin k)} {X : Finset (Fin d)}
    (sub : D ⊆ L) (off : Offen X) (size : d = X.card + n)
    (six : ∀ i ∈ D, Sechs c i fun y => Offen y ∧ y ⊂ X)
    (step : Stufe (P.card-D.card) n (L.card-D.card) H.card (L ∩ H).card) : c X ∈ L := by
  by_contra neu
  obtain ⟨dis,ex,e,_,_,z⟩ := st.sperren sub off size six
  have eq : L \ D ∩ H = L ∩ H := by
    ext x
    simp only [mem_sdiff,mem_inter]
    exact ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,disjoint_right.mp dis a.2⟩,a.2⟩⟩
  have dp := sub.trans st.teilL
  obtain ⟨a,b⟩ := neuer_anker (sdiff_subset_sdiff st.teilL (Subset.refl D))
    (show H ⊆ P \ D from fun t ht => mem_sdiff.mpr ⟨st.teilH ht,disjoint_right.mp dis ht⟩)
    (mem_sdiff.mpr ⟨st.farben X off,ex⟩) (fun m => neu (mem_sdiff.mp m).1)
  rw [eq,card_sdiff_of_subset sub,card_sdiff_of_subset dp] at b
  rw [card_sdiff_of_subset sub] at a
  rcases b with ⟨b,lt⟩ | ⟨b,lt⟩
  · exact step.1 lt k _ _ _ _ z (card_sdiff_of_subset dp) a rfl b
  · exact step.2 lt k _ _ _ _ z (card_sdiff_of_subset dp) a rfl b

theorem vier (st : System c P L H)
    (step : Stufe (P.card-1) (d-4) (L.card-1) H.card (L ∩ H).card)
    (big : 4 < d) {X : Finset (Fin d)} (sz : X.card = 4) {s} (sL : s ∈ L)
    (a : Sechs c s fun y => Offen y ∧ y ⊂ X) : c X ∈ L ∧ c X ≠ s := by
  have o := offen_iff.mpr (show 0 < X.card ∧ X.card < d by omega)
  refine ⟨alt (n := d-4) st (singleton_subset_iff.mpr sL) o (by omega) ?_
    (by rw [card_singleton];exact step),st.gesperrt sL a o Subset.rfl⟩
  intro i m
  rw [mem_singleton.mp m]
  exact a

theorem sechs (st : System c P L H)
    (step : Stufe (P.card-2) (d-6) (L.card-2) H.card (L ∩ H).card)
    (big : 6 < d) {X : Finset (Fin d)} (sz : X.card = 6) {s r} (sL : s ∈ L)
    (rL : r ∈ L) (sr : s ≠ r) (a : Sechs c s fun y => Offen y ∧ y ⊂ X)
    (b : Sechs c r fun y => Offen y ∧ y ⊂ X) : c X ∈ L ∧ c X ≠ s ∧ c X ≠ r := by
  have o := offen_iff.mpr (show 0 < X.card ∧ X.card < d by omega)
  refine ⟨alt (n := d-6) st (insert_subset sL (singleton_subset_iff.mpr rL)) o (by omega) ?_
    (by rw [card_pair sr];exact step),st.gesperrt sL a o Subset.rfl,st.gesperrt rL b o Subset.rfl⟩
  intro i m
  rcases mem_insert.mp m with rfl | m
  · exact a
  rw [mem_singleton.mp m]
  exact b

end Kern.ZN.Z10
