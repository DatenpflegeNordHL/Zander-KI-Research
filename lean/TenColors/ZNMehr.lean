/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNRechnung

open Finset
namespace Kern.ZN
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
open M14 in
theorem k10_14 : Aus 10 14 8 8 6 := by
  intro k c P L H st cp cl ch cs
  have a := price_bound (G := univ) (w := gew w) st (S := L \ H) sdiff_subset M14.z0 2 0
    (by rw [Diff,cl,cs]) le_rfl (fun _ _ q _ => mem_univ q)
  have b := price_bound (G := univ) (w := fun i => gew w (14-i)) st.spiegel (S := H \ L)
    sdiff_subset M14.z1 2 0 (by rw [Diff,ch,inter_comm,cs]) le_rfl (fun _ _ q _ => mem_univ q)
  rw [M14.tab0,← m_pay] at a
  rw [M14.tab1,← m_pay,flip_mass] at b
  exact ordinary st w rfl a b (by rw [cp,cl,ch,cs]; decide +kernel)

open M24 in
theorem k10_24 : Aus 10 24 5 6 2 := by
  intro k c P L H st cp cl ch cs
  have a := price_bound (G := univ) (w := gew w) st (S := L \ H) sdiff_subset M24.z0 3 0
    (by rw [Diff,cl,cs]) le_rfl (fun _ _ q _ => mem_univ q)
  have b := deep_bound (G := univ) (w := fun i => gew w (24-i)) st.spiegel (S := H \ L)
    sdiff_subset M24.z1 4 0 (by rw [Diff,ch,inter_comm,cs]) le_rfl (fun _ _ q _ => mem_univ q)
  rw [M24.tab0,← m_pay] at a
  rw [M24.tab1,← m_pay,flip_mass] at b
  exact ordinary st w rfl a b (by rw [cp,cl,ch,cs]; decide +kernel)
end Kern.ZN
