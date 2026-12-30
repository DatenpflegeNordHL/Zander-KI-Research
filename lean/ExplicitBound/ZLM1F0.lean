/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLMehrStark
import ExplicitBound.ZLM1D
import ExplicitBound.ZLM1F0R

namespace ZL.Acht.Mehr.G1.F0
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private def x0 : List X := [
  {0,2,3,4}, {0,2,3,5}, {0,2,4,5}, {0,3,4,5}]

private def x1 : List X := [
  {0,2,3,6}, {0,2,4,6}, {0,2,5,6}, {0,3,4,6}, {0,3,5,6},
  {0,4,5,6}]

private def x2 : List X := [
  {1,2,3,4}, {1,2,3,5}, {1,2,4,5}, {1,3,4,5}]

private def x3 : List X := [
  {1,2,3,6}, {1,2,4,6}, {1,2,5,6}, {1,3,4,6}, {1,3,5,6},
  {1,4,5,6}]

private def x4 : List X := [
  {2,3,4,5}]

private def x5 : List X := [
  {2,3,4,6}, {2,3,5,6}, {2,4,5,6}, {3,4,5,6}]

private def y0 : List X := [
  {0,1,2,3,4,5}]

private def y1 : List X := [
  {0,1,2,3,4,6}, {0,1,2,3,5,6}, {0,1,2,4,5,6}, {0,1,3,4,5,6}]

private def y2 : List X := [
  {0,1,2,3,4,7}, {0,1,2,3,5,7}, {0,1,2,4,5,7}, {0,1,3,4,5,7}]

private def y3 : List X := [
  {0,1,2,3,6,7}, {0,1,2,4,6,7}, {0,1,2,5,6,7}, {0,1,3,4,6,7}, {0,1,3,5,6,7},
  {0,1,4,5,6,7}]

private def y4 : List X := [
  {0,2,3,4,5,6}]

private def y5 : List X := [
  {0,2,3,4,5,7}]

private def y6 : List X := [
  {0,2,3,4,6,7}, {0,2,3,5,6,7}, {0,2,4,5,6,7}, {0,3,4,5,6,7}]

private def y7 : List X := [
  {1,2,3,4,5,6}]

private def y8 : List X := [
  {1,2,3,4,5,7}]

private def y9 : List X := [
  {1,2,3,4,6,7}, {1,2,3,5,6,7}, {1,2,4,5,6,7}, {1,3,4,5,6,7}]

private def y10 : List X := [
  {2,3,4,5,6,7}]

private def r2_0 : Reihe := [
  ({0,1,2,3,4,7},[
  {1,2,3,4}]),
  ({0,1,2,3,5,7},[
  {1,2,3,5}]),
  ({0,1,2,4,5,7},[
  {1,2,4,5}]),
  ({0,1,3,4,5,7},[
  {1,3,4,5}])]

private def r2_2 : Reihe := [
  ({0,1,2,3,4,7},[
  {0,2,3,4}]),
  ({0,1,2,3,5,7},[
  {0,2,3,5}]),
  ({0,1,2,4,5,7},[
  {0,2,4,5}]),
  ({0,1,3,4,5,7},[
  {0,3,4,5}])]

private def r3 : Reihe := [
  ({0,1,2,3,6,7},[
  {0,2,3,6}, {1,2,3,6}]),
  ({0,1,2,4,6,7},[
  {0,2,4,6}, {1,2,4,6}]),
  ({0,1,2,5,6,7},[
  {0,2,5,6}, {1,2,5,6}]),
  ({0,1,3,4,6,7},[
  {0,3,4,6}, {1,3,4,6}]),
  ({0,1,3,5,6,7},[
  {0,3,5,6}, {1,3,5,6}]),
  ({0,1,4,5,6,7},[
  {0,4,5,6}, {1,4,5,6}])]

private def r4 : Reihe := [
  ({0,2,3,4,5,6},[
  {0,2,3,4}, {0,2,3,5}, {0,2,3,6}, {0,2,4,5}, {0,2,4,6}, {0,2,5,6}, {0,3,4,5}, {0,3,4,6}, {0,3,5,6}, {0,4,5,6},
  {2,3,4,5}, {2,3,4,6}, {2,3,5,6}, {2,4,5,6}, {3,4,5,6}])]

private def r4_4 : Reihe := [
  ({0,2,3,4,5,6},[
  {0,2,3,4}, {0,2,3,5}, {0,2,3,6}, {0,2,4,5}, {0,2,4,6}, {0,2,5,6}, {0,3,4,5}, {0,3,4,6}, {0,3,5,6}, {0,4,5,6},
  {2,3,4,6}, {2,3,5,6}, {2,4,5,6}, {3,4,5,6}])]

private def r5 : Reihe := [
  ({0,2,3,4,5,7},[
  {0,2,3,4}, {0,2,3,5}, {0,2,4,5}, {0,3,4,5}, {2,3,4,5}])]

private def r5_0 : Reihe := [
  ({0,2,3,4,5,7},[
  {2,3,4,5}])]

private def r5_4 : Reihe := [
  ({0,2,3,4,5,7},[
  {0,2,3,4}, {0,2,3,5}, {0,2,4,5}, {0,3,4,5}])]

private def r6 : Reihe := [
  ({0,2,3,4,6,7},[
  {0,2,3,4}, {0,2,3,6}, {0,2,4,6}, {0,3,4,6}, {2,3,4,6}]),
  ({0,2,3,5,6,7},[
  {0,2,3,5}, {0,2,3,6}, {0,2,5,6}, {0,3,5,6}, {2,3,5,6}]),
  ({0,2,4,5,6,7},[
  {0,2,4,5}, {0,2,4,6}, {0,2,5,6}, {0,4,5,6}, {2,4,5,6}]),
  ({0,3,4,5,6,7},[
  {0,3,4,5}, {0,3,4,6}, {0,3,5,6}, {0,4,5,6}, {3,4,5,6}])]

private def r6_0 : Reihe := [
  ({0,2,3,4,6,7},[
  {0,2,3,6}, {0,2,4,6}, {0,3,4,6}, {2,3,4,6}]),
  ({0,2,3,5,6,7},[
  {0,2,3,6}, {0,2,5,6}, {0,3,5,6}, {2,3,5,6}]),
  ({0,2,4,5,6,7},[
  {0,2,4,6}, {0,2,5,6}, {0,4,5,6}, {2,4,5,6}]),
  ({0,3,4,5,6,7},[
  {0,3,4,6}, {0,3,5,6}, {0,4,5,6}, {3,4,5,6}])]

private def r6_5 : Reihe := [
  ({0,2,3,4,6,7},[
  {0,2,3,4}, {0,2,3,6}, {0,2,4,6}, {0,3,4,6}]),
  ({0,2,3,5,6,7},[
  {0,2,3,5}, {0,2,3,6}, {0,2,5,6}, {0,3,5,6}]),
  ({0,2,4,5,6,7},[
  {0,2,4,5}, {0,2,4,6}, {0,2,5,6}, {0,4,5,6}]),
  ({0,3,4,5,6,7},[
  {0,3,4,5}, {0,3,4,6}, {0,3,5,6}, {0,4,5,6}])]

private def r7 : Reihe := [
  ({1,2,3,4,5,6},[
  {1,2,3,4}, {1,2,3,5}, {1,2,3,6}, {1,2,4,5}, {1,2,4,6}, {1,2,5,6}, {1,3,4,5}, {1,3,4,6}, {1,3,5,6}, {1,4,5,6},
  {2,3,4,5}, {2,3,4,6}, {2,3,5,6}, {2,4,5,6}, {3,4,5,6}])]

private def r7_2_4 : Reihe := [
  ({1,2,3,4,5,6},[
  {1,2,3,6}, {1,2,4,6}, {1,2,5,6}, {1,3,4,6}, {1,3,5,6}, {1,4,5,6}, {2,3,4,6}, {2,3,5,6}, {2,4,5,6}, {3,4,5,6}])]

private def r8_2 : Reihe := [
  ({1,2,3,4,5,7},[
  {2,3,4,5}])]

private def r8_4 : Reihe := [
  ({1,2,3,4,5,7},[
  {1,2,3,4}, {1,2,3,5}, {1,2,4,5}, {1,3,4,5}])]

private def r9 : Reihe := [
  ({1,2,3,4,6,7},[
  {1,2,3,4}, {1,2,3,6}, {1,2,4,6}, {1,3,4,6}, {2,3,4,6}]),
  ({1,2,3,5,6,7},[
  {1,2,3,5}, {1,2,3,6}, {1,2,5,6}, {1,3,5,6}, {2,3,5,6}]),
  ({1,2,4,5,6,7},[
  {1,2,4,5}, {1,2,4,6}, {1,2,5,6}, {1,4,5,6}, {2,4,5,6}]),
  ({1,3,4,5,6,7},[
  {1,3,4,5}, {1,3,4,6}, {1,3,5,6}, {1,4,5,6}, {3,4,5,6}])]

private def r9_2 : Reihe := [
  ({1,2,3,4,6,7},[
  {1,2,3,6}, {1,2,4,6}, {1,3,4,6}, {2,3,4,6}]),
  ({1,2,3,5,6,7},[
  {1,2,3,6}, {1,2,5,6}, {1,3,5,6}, {2,3,5,6}]),
  ({1,2,4,5,6,7},[
  {1,2,4,6}, {1,2,5,6}, {1,4,5,6}, {2,4,5,6}]),
  ({1,3,4,5,6,7},[
  {1,3,4,6}, {1,3,5,6}, {1,4,5,6}, {3,4,5,6}])]

private def r9_5 : Reihe := [
  ({1,2,3,4,6,7},[
  {1,2,3,4}, {1,2,3,6}, {1,2,4,6}, {1,3,4,6}]),
  ({1,2,3,5,6,7},[
  {1,2,3,5}, {1,2,3,6}, {1,2,5,6}, {1,3,5,6}]),
  ({1,2,4,5,6,7},[
  {1,2,4,5}, {1,2,4,6}, {1,2,5,6}, {1,4,5,6}]),
  ({1,3,4,5,6,7},[
  {1,3,4,5}, {1,3,4,6}, {1,3,5,6}, {1,4,5,6}])]

private def r10 : Reihe := [
  ({2,3,4,5,6,7},[
  {2,3,4,5}, {2,3,4,6}, {2,3,5,6}, {2,4,5,6}, {3,4,5,6}])]

private def r10_4 : Reihe := [
  ({2,3,4,5,6,7},[
  {2,3,4,6}, {2,3,5,6}, {2,4,5,6}, {3,4,5,6}])]

theorem stark : Stark e6 11 (∅ : G) := by
  intro m u v _ pf wu wv
  have f2_0 : 4 ≤ 1 * wert m y2 + (wert m x2 + (0)) :=
    reihen pf 1 r2_0 [
  x2] (by decide +kernel)
  have f2_2 : 4 ≤ 1 * wert m y2 + (wert m x0 + (0)) :=
    reihen pf 1 r2_2 [
  x0] (by decide +kernel)
  have f3 : 6 ≤ 1 * wert m y3 + (wert m x1 + (wert m x3 + (0))) :=
    reihen pf 1 r3 [
  x1, x3] (by decide +kernel)
  have f4 : 10 ≤ 10 * wert m y4 + (wert m x0 + (wert m x1 + (wert m x4 + (wert m x5 + (0))))) :=
    reihen pf 10 r4 [
  x0, x1, x4, x5] (by decide +kernel)
  have f4_4 : 9 ≤ 9 * wert m y4 + (wert m x0 + (wert m x1 + (wert m x5 + (0)))) :=
    reihen pf 9 r4_4 [
  x0, x1, x5] (by decide +kernel)
  have f5 : 5 ≤ 5 * wert m y5 + (wert m x0 + (wert m x4 + (0))) :=
    reihen pf 5 r5 [
  x0, x4] (by decide +kernel)
  have f5_0 : 1 ≤ 1 * wert m y5 + (wert m x4 + (0)) :=
    reihen pf 1 r5_0 [
  x4] (by decide +kernel)
  have f5_4 : 4 ≤ 4 * wert m y5 + (wert m x0 + (0)) :=
    reihen pf 4 r5_4 [
  x0] (by decide +kernel)
  have f6 : 16 ≤ 4 * wert m y6 + (wert m x0 + (wert m x1 + (wert m x1 + (wert m x5 + (0))))) :=
    reihen pf 4 r6 [
  x0, x1, x1, x5] (by decide +kernel)
  have f6_0 : 12 ≤ 3 * wert m y6 + (wert m x1 + (wert m x1 + (wert m x5 + (0)))) :=
    reihen pf 3 r6_0 [
  x1, x1, x5] (by decide +kernel)
  have f6_5 : 12 ≤ 3 * wert m y6 + (wert m x0 + (wert m x1 + (wert m x1 + (0)))) :=
    reihen pf 3 r6_5 [
  x0, x1, x1] (by decide +kernel)
  have f7 : 10 ≤ 10 * wert m y7 + (wert m x2 + (wert m x3 + (wert m x4 + (wert m x5 + (0))))) :=
    reihen pf 10 r7 [
  x2, x3, x4, x5] (by decide +kernel)
  have f7_2_4 : 5 ≤ 5 * wert m y7 + (wert m x3 + (wert m x5 + (0))) :=
    reihen pf 5 r7_2_4 [
  x3, x5] (by decide +kernel)
  have f8_2 : 1 ≤ 1 * wert m y8 + (wert m x4 + (0)) :=
    reihen pf 1 r8_2 [
  x4] (by decide +kernel)
  have f8_4 : 4 ≤ 4 * wert m y8 + (wert m x2 + (0)) :=
    reihen pf 4 r8_4 [
  x2] (by decide +kernel)
  have f9 : 16 ≤ 4 * wert m y9 + (wert m x2 + (wert m x3 + (wert m x3 + (wert m x5 + (0))))) :=
    reihen pf 4 r9 [
  x2, x3, x3, x5] (by decide +kernel)
  have f9_2 : 12 ≤ 3 * wert m y9 + (wert m x3 + (wert m x3 + (wert m x5 + (0)))) :=
    reihen pf 3 r9_2 [
  x3, x3, x5] (by decide +kernel)
  have f9_5 : 12 ≤ 3 * wert m y9 + (wert m x2 + (wert m x3 + (wert m x3 + (0)))) :=
    reihen pf 3 r9_5 [
  x2, x3, x3] (by decide +kernel)
  have f10 : 4 ≤ 4 * wert m y10 + (wert m x4 + (wert m x5 + (0))) :=
    reihen pf 4 r10 [
  x4, x5] (by decide +kernel)
  have f10_4 : 3 ≤ 3 * wert m y10 + (wert m x5 + (0)) :=
    reihen pf 3 r10_4 [
  x5] (by decide +kernel)
  have a3_10 : wert m x1 + (wert m x3 + (wert m y0 + (wert m y2 + (wert m y5 + (wert m y8 + (wert m y10 + (0))))))) ≤ u :=
    breite wu [
  x1, x3, y0, y2, y5, y8, y10] (by decide +kernel)
  have a3_15 : wert m x0 + (wert m x1 + (wert m x2 + (wert m x3 + (wert m y10 + (0))))) ≤ u :=
    breite wu [
  x0, x1, x2, x3, y10] (by decide +kernel)
  have a3_63 : wert m x0 + (wert m x1 + (wert m x2 + (wert m x3 + (wert m x4 + (wert m x5 + (0)))))) ≤ u :=
    breite wu [
  x0, x1, x2, x3, x4, x5] (by decide +kernel)
  have a4_0 : wert m y0 + (wert m y1 + (wert m y2 + (wert m y3 + (wert m y4 + (wert m y5 + (wert m y6 + (wert m y7 + (wert m y8 + (wert m y9 + (wert m y10 + (0))))))))))) ≤ v :=
    breite wv [
  y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10] (by decide +kernel)
  have a4_4 : wert m x2 + (wert m y3 + (wert m y4 + (wert m y5 + (wert m y6 + (wert m y10 + (0)))))) ≤ v :=
    breite wv [
  x2, y3, y4, y5, y6, y10] (by decide +kernel)
  have a4_21 : wert m x0 + (wert m x2 + (wert m x4 + (wert m y3 + (0)))) ≤ v :=
    breite wv [
  x0, x2, x4, y3] (by decide +kernel)
  exact zahlen f2_0 f2_2 f3 f4 f4_4 f5 f5_0 f5_4 f6 f6_0 f6_5 f7 f7_2_4 f8_2 f8_4 f9 f9_2 f9_5 f10 f10_4 a3_10 a3_15 a3_63 a4_0 a4_4 a4_21 wu.1 wv.1

end ZL.Acht.Mehr.G1.F0
