/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLGebiet
import ExplicitBound.ZLFolgen0
import ExplicitBound.ZLSechsMittel

open Finset
namespace ZL.Zahl
variable {d k B : ℕ} {c : Finset (Fin d) → Fin k} {P L K : Finset (Fin k)}
  {U W : Finset (Fin d)} {u : Fin k → Fin d} {p : Parameter} {t : Tafel} {r : ℚ}

theorem zwei_zahl (n : ℕ) (hn : n = 76000 ∨ n = 120000) :
    (101/2500 : ℚ) * n^2 < 2 * (41/1000) * (n.choose 2 : ℚ) := by
  rw [bin_eq]
  rcases hn with rfl|rfl <;> decide +kernel

theorem Gebiet.dach (g : Gebiet p c L U) (m : Minimal B c P L)
    (test : t.Sechser p.K) (tn : t.n = p.D + 1)
    (num : TestP p.K t.n p.H t47 p.w r (101/2500)) : Dach 2 p.D c U := by
  intro K u W k2 sw sub
  by_contra fail
  obtain ⟨V,vw,nv⟩ := exists_subset_card_eq (show t.n ≤ W.card by omega)
  have s := sw.teil vw
  have su : K.image u ∪ V ⊆ U := (union_subset_union (Subset.refl _) vw).trans sub
  have low := m.sechsMittel s k2 g.null.arm su nv test
  have z := g.zwei k2 s su
  have dcap := g.drei.innen s su (by omega)
  have hi := m.p_profil (E := fremd c K V) Subset.rfl z
    (fun b _ => dcap.fach_grad b) nv.ge num
  have choice := test.2.2.2.2.1
  have np : 0 < (V.card.choose 2 : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : 2 ≤ V.card)
  have lo := (le_div_iff₀ np).mp low
  have comp := zwei_zahl V.card (by omega)
  linarith only [lo,hi,comp]

theorem testKlein : TestP 32 76000 16 t47 (113/50) (3082207/10000) (101/2500) := by
  decide +kernel
theorem testGross : TestP 65 120000 18 t47 5 (3651483/10000) (101/2500) := by
  decide +kernel

theorem dachKlein (m : Minimal B c P L) (arm : Karg 32 c L U) : Dach 2 75999 c U :=
  (gebietKlein m arm).dach m Tafel.zweiKleinOk rfl testKlein
theorem dachGross (m : Minimal B c P L) (arm : Karg 65 c L U) : Dach 2 119999 c U :=
  (gebietGross m arm).dach m Tafel.zweiGrossOk rfl testGross

end ZL.Zahl
