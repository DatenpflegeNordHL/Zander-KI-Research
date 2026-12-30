/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLGrenzeGross
import ExplicitBound.ZLZweiDach
import ExplicitBound.ZLSchnitt

open Finset
namespace ZL.Zahl
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
variable {d k B : ℕ} {c : Finset (Fin d) → Fin k} {P L : Finset (Fin k)}
  {U W : Finset (Fin d)} {x : Fin d} {a : Fin k}

theorem endeGross : ∀ t, 6082102 ≤ t → t < 16278678 → Schnitt gross 35000000 t := by
  intro t lo hi
  exact ⟨6082102, 16278677, 17118, 246909, (164807045833/1000000000000), (238914833243/1000000000000), by omega, by omega,
      by decide, by decide, ⟨t101, 923434/10000, by decide +kernel⟩,
      ⟨t128, 679629/10000, Or.inl (by decide +kernel)⟩, by decide +kernel⟩

theorem ausGross (m : Minimal B c P L) (arm : Karg 65 c L U)
    (gross : 35000000 ≤ U.card) : False := by
  obtain ⟨V,vu,nv⟩ := exists_subset_card_eq gross
  have rest := arm.teil vu
  have g := gebietGross m rest
  have dach := dachGross m rest
  exact keinVorrat m g dach nv (by decide) (b := 280417) (ρ := (152451285963/500000000000)) (r := 6082102) (t := 16278678)
    (by decide) ⟨t104, 547315/10000, by decide +kernel⟩ (by decide +kernel)
    (fun red => grenzeGross m g dach (m.rot_gross rest) red) endeGross

end ZL.Zahl
