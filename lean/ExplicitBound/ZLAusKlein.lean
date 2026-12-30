/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLGrenzeKlein
import ExplicitBound.ZLZweiDach
import ExplicitBound.ZLSchnitt

open Finset
namespace ZL.Zahl
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
variable {d k B : ℕ} {c : Finset (Fin d) → Fin k} {P L : Finset (Fin k)}
  {U W : Finset (Fin d)} {x : Fin d} {a : Fin k}

theorem endeKlein : ∀ t, 722143 ≤ t → t < 4112550 → Schnitt klein 4997078 t := by
  intro t lo hi
  by_cases q0 : t ≤ 2484564
  · exact ⟨722143, 2484564, 6305, 66374, (37671447317/125000000000), (217387029543/500000000000), by omega, by omega,
      by decide, by decide, ⟨t81, 501973/10000, by decide +kernel⟩,
      ⟨t129, 385869/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩
  by_cases q1 : t ≤ 3832102
  · exact ⟨2484565, 3832102, 7831, 46571, (21020959921/125000000000), (140217173853/500000000000), by omega, by omega,
      by decide, by decide, ⟨t78, 835464/10000, by decide +kernel⟩,
      ⟨t156, 666469/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩
  by_cases q2 : t ≤ 4102059
  · exact ⟨3832103, 4102059, 8102, 27899, (135189549721/1000000000000), (56161870311/250000000000), by omega, by omega,
      by decide, by decide, ⟨t77, 1020079/10000, by decide +kernel⟩,
      ⟨t86, 721031/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩
  exact ⟨4102060, 4112549, 8112, 23403, (8118057621/62500000000), (212058251197/1000000000000), by omega, by omega,
      by decide, by decide, ⟨t53, 1005661/10000, by decide +kernel⟩,
      ⟨t155, 841397/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩

theorem ausKlein (m : Minimal B c P L) (arm : Karg 32 c L U)
    (gross : 4997078 ≤ U.card) : False := by
  obtain ⟨V,vu,nv⟩ := exists_subset_card_eq gross
  have rest := arm.teil vu
  have g := gebietKlein m rest
  have dach := dachKlein m rest
  exact keinVorrat m g dach nv (by decide) (b := 73652) (ρ := (421947337317/1000000000000)) (r := 722143) (t := 4112550)
    (by decide) ⟨t82, 386346/10000, by decide +kernel⟩ (by decide +kernel)
    (fun red => grenzeKlein m g dach (m.rot_extra rest) red) endeKlein

end ZL.Zahl
