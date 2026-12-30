/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNStamm

open Finset
namespace Kern.ZN.Z16
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def ws : List ℕ := [0, 281750, 1736279, 46958, 962056, 672676, 986653, 928487, 939673, 626449, 939673, 0, 1879346, 0, 0]
def z0 : ℕ → W
  | 2 => gew ws
  | k => fun i => (([[0, 0, 281750, 1736279, 46958, 962056, 672676, 986653, 928487, 939673, 626449, 939673, 0, 0, 0, 0, 0], [0, 0, 281750, 1736279, 46958, 962056, 672676, 986653, 928487, 939673, 626449, 939673, 0, 0, 0, 0, 0]] : List (List ℕ)).getD k []).getD i 0
def x0 (k i : ℕ) := (([[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 281750, 2018029, 2018029, 2018029, 2018030, 2018030, 2018030, 2018030, 2018030, 2018030, 2018030, 2018030, 2018030, 2018030], [0, 0, 0, 281750, 2299779, 4036058, 4036058, 4036059, 4036060, 4036060, 4036060, 4036060, 4036060, 4036060, 4036063, 4036063, 4036063]] : List (List ℕ)).getD k []).getD i 0
theorem tab0 : good z0 x0 16 2 = true := by decide +kernel
def z1 : ℕ → W
  | 3 => fun i => gew ws (16-i)
  | k => fun i => (([[0, 0, 0, 1879346, 0, 939673, 626449, 939673, 928487, 986653, 126557, 0, 46958, 0, 0, 0, 0], [0, 0, 0, 1879346, 0, 939673, 626449, 939673, 928487, 986653, 126557, 0, 46958, 0, 0, 0, 0], [0, 0, 0, 1879346, 0, 939673, 626449, 939673, 928487, 986653, 672676, 962056, 46958, 299322, 0, 0, 0]] : List (List ℕ)).getD k []).getD i 0
def x1 (k i : ℕ) := (([[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1879346, 1879346, 1879346, 1879347, 1879347, 1879348, 1879348, 1879348, 1879348, 1879348, 1879348, 1879348, 1879348], [0, 0, 0, 0, 1879346, 3758692, 3758692, 3758693, 3758694, 3758695, 3758695, 3758695, 3758695, 3758695, 3758698, 3758698, 3758698], [0, 0, 0, 0, 1879346, 3758692, 5638038, 5638039, 5638040, 5638042, 5638042, 5638042, 5638042, 5638042, 5638046, 5638051, 5638051]] : List (List ℕ)).getD k []).getD i 0
theorem tab1 : good z1 x1 16 3 = true := by decide +kernel
theorem result : Aus 10 16 7 8 5 := by
  intro k c P L H st cp cl ch cs
  have a := dp_bound (G := univ) (n := 16) st (S := L \ H) sdiff_subset z0 x0 2
    (by rw [Diff,cl,cs]) le_rfl (fun _ _ q _ => mem_univ q) tab0
  have b := dp_bound (G := univ) (n := 16) st.spiegel (S := H \ L)
    sdiff_subset z1 x1 3 (by rw [Diff,ch,inter_comm,cs]) le_rfl (fun _ _ q _ => mem_univ q) tab1
  change pay univ _ (gew ws) 16 ≤ x0 2 16 * _ at a
  change pay univ _ (fun i => gew ws (16-i)) 16 ≤ x1 3 16 * _ at b
  rw [← m_pay] at a
  rw [← m_pay,flip_mass] at b
  exact ordinary st ws rfl a b (by rw [cp,cl,ch,cs]; decide +kernel)
end Kern.ZN.Z16
