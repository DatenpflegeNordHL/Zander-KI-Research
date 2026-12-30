/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLM1P4
import ExplicitBound.ZLM1P5
import ExplicitBound.ZLM1P6
import ExplicitBound.ZLM1Z
import ExplicitBound.ZLM1F0
import ExplicitBound.ZLM1F16384
import ExplicitBound.ZLM1F24576
import ExplicitBound.ZLM1F256
import ExplicitBound.ZLM1F16640
import ExplicitBound.ZLM1F272
import ExplicitBound.ZLM1F28672
import ExplicitBound.ZLM1F6144
import ExplicitBound.ZLM1F4352
import ExplicitBound.ZLM1F384
import ExplicitBound.ZLM1F16768
import ExplicitBound.ZLM1F144
import ExplicitBound.ZLM1F16784
import ExplicitBound.ZLM1F656

open Finset
namespace ZL.Acht.Mehr.G1
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
theorem ausnahmen : ∀ g ∈ eng, Stark e6 11 g := by
  intro g h
  simp only [eng,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact F0.stark
  · exact F16384.stark
  · exact F24576.stark
  · exact F256.stark
  · exact F16640.stark
  · exact F272.stark
  · exact F28672.stark
  · exact F6144.stark
  · exact F4352.stark
  · exact F384.stark
  · exact F16768.stark
  · exact F144.stark
  · exact F16784.stark
  · exact F656.stark

theorem beleg {d k b : ℕ} {c : Finset (Fin d) → Fin k} {K L P : Finset (Fin k)}
    {T : Finset (Fin d)} {u : Fin k → Fin d}
    (m : Minimal b c P L) (s : Sterne c K u T) (t : T.card = 6)
    (ein : Bereit c K u T (innen.powersetCard 2 \ {{0,1}})) :
    Breit c L K u T 11 := by
  rw [← e6_ok.1, ← e6_ok.2] at ein
  have a : Weg c K u T q3 e3 rep3 := ein.weg
  have d4 : Weg c K u T q4 e4 rep4 := Weg.tausch (Weg.dazu neu4 a) form4
  have d5 : Weg c K u T q5 e5 rep5 := Weg.tausch (Weg.dazu neu5 d4) form5
  have d6 : Weg c K u T q6 e6 rep6 := Weg.tausch (Weg.dazu neu6 d5) form6
  exact breit m s t (by rw [e6_ok.1]; exact sdiff_subset) d6 (rest fest ausnahmen)

end ZL.Acht.Mehr.G1
