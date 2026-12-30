/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.Z10U1B0
import TenColors.Z10U2
import TenColors.Z10U0B0
import TenColors.Z10DreiOben

open Finset
namespace Kern.ZN.Z10
theorem p72 : ∀ s, Aus 7 22 4 2 s :=
  paar_zwei (q := 3) le_rfl sieben20voll sechs18 anker54
theorem p93 : ∀ s, Aus 9 28 4 3 s :=
  paar_drei (r := 4) lokalB_vierundzwanzig (by decide) p94 p83 p72 anker74voll anker64
theorem p82 : ∀ s, Aus 8 26 4 2 s :=
  paar_zwei (q := 4) (by decide) p83 p72 anker64

open Kind in
theorem p29_451 : Aus 10 29 4 5 1 :=
  D3 (d := 27) (s := 1) (by decide) (by decide) (by decide)
    ⟨fun _ => p27_552,fun _ => p27_551⟩
    ⟨fun _ => p24_2_2_3_2,fun _ => p24_1_3_4_1⟩
    ⟨fun _ => v2,fun _ => v1⟩
    ⟨fun _ => Kind.w2,fun _ => Kind.w1⟩

theorem p31_441 : Aus 10 31 4 4 1 :=
  D3 (d := 29) (s := 1) (by decide) (by decide) (by decide)
    ⟨fun _ => p29_452.dual,fun _ => p29_451.dual⟩
    ⟨fun _ => p94 2,fun _ => p94 1⟩
    ⟨fun _ => (p83 2).dual,fun _ => (p83 1).dual⟩
    ⟨fun _ => (p72 2).dual,fun _ => (p72 1).dual⟩

theorem p31 (s : ℕ) : Aus 10 31 4 4 s := by
  rcases (by omega : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ 4<s) with rfl|rfl|rfl|rfl|rfl|h
  · exact p31_440
  · exact p31_441
  · exact p31_442
  · exact p31_443
  · exact p31_444
  exact .leer (by omega)

theorem alle_einer {k} {c : Finset (Fin 32) → Fin k} {P L H : Finset (Fin k)}
    (st : System c P L H) (cp : P.card = 10) (cl : L.card = 3)
    (ch : H.card = 4) (X : Finset (Fin 32)) (one : X.card = 1) : c X ∈ L :=
  erste st cp cl ch rfl (p31 _) (p31 _) X one
end Kern.ZN.Z10
