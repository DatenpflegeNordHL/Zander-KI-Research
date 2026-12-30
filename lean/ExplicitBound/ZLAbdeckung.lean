/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLTausch
import ExplicitBound.ZLForm6

open Finset
namespace ZL.Acht
variable {d k : ℕ} {c : Finset (Fin d) → Fin k} {K : Finset (Fin k)}
  {T : Finset (Fin d)} {u : Fin k → Fin d}

theorem formen (h : K.card = 2) (t : T.card = 6)
    (col : ∀ e ∈ T.powersetCard 2, c e ∈ K) :
    Form c K u T (innen.powersetCard 2) rep6 := by
  have a : Form c K u T frei3 rep3 := anfang h t
  have b := tausch (dazu t a col neu4 form4.1) form4.2
  have v := tausch (dazu t b col neu5 form5.1) form5.2
  rw [show innen.powersetCard 2 = frei6 by decide +kernel]
  exact tausch (dazu t v col neu6 form6.1) form6.2

end ZL.Acht
