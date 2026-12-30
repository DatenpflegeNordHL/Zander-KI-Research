/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNBlatt

open Finset
namespace Kern.ZN
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def Innen (p n l t : ℕ) := ∀ k (c : Finset (Fin n) → Fin k) P L H,
  System c P L H → P.card = p → L.card = l → H.card = l → (L ∩ H).card = t →
  (∀ X, Offen X → X.card ≤ 2 → c X ∈ L) →
  (∀ X, Offen X → X.card ≤ 2 → dual c X ∈ H) → False

theorem innen {p d l t : ℕ} (stufe : Stufe p d l l t)
    (test : Innen p (d+2) l t) : Aus p (d+2) l l t := by
  intro k c P L H st cp cl ch cs
  exact test k c P L H st cp cl ch cs
    (st.schutz (by rw [cp,cl,ch,cs]; exact stufe))
    (st.spiegel.schutz (by rw [cp,cl,ch,inter_comm,cs]; exact stufe))

theorem g16 (g14 : Aus 9 14 7 7 6) : Aus 9 16 6 7 5 :=
  D1 (d := 14) (by decide) (by decide) (by decide)
    ⟨fun _ => g14,fun _ => k14⟩ ⟨fun _ => p12_1_0_1_6,fun _ => p12_0_1_2_5⟩

theorem neun_baum
    (r12a : Aus 9 12 7 8 6)
    (r12b : Aus 9 12 7 8 7)
    (g14 : Innen 9 14 7 6)
    (r18 : Innen 9 18 6 4)
    (r22 : Stufe 8 18 4 5 2 → Stufe 7 16 3 5 2 → Innen 9 22 5 2)
    (g26 : Stufe 8 22 3 4 1 → Stufe 7 20 2 4 1 → Innen 9 26 4 1) :
    ∀ s, Aus 9 30 3 3 s := by
  have p12_0_1_2_6 : Aus 9 12 7 8 6 :=
    r12a
  have p12_1_0_1_7 : Aus 9 12 7 8 7 :=
    r12b
  have p14_1_1_1_6 : Aus 9 14 7 7 6 :=
    innen (d := 12)
      ⟨fun _ => p12_1_0_1_7.dual, fun _ => p12_0_1_2_6.dual⟩
      g14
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
      r18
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
      (r22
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
  refine q9_baum ?_ p24_4_0_1_4
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · exact p26_1_4_4_0
  · exact p26_2_3_3_1
  · exact p26_3_2_2_2
  · exact p26_4_1_1_3
end Kern.ZN
