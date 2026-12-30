/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLMehrStark
import ExplicitBound.ZLM5D
import ExplicitBound.ZLM5F0R

namespace ZL.Acht.Mehr.G5.F0
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private def x0 : List X := [
  {0,3,4,5}]

private def x1 : List X := [
  {0,3,4,6}, {0,3,5,6}, {0,4,5,6}]

private def x2 : List X := [
  {1,3,4,5}]

private def x3 : List X := [
  {1,3,4,6}, {1,3,5,6}, {1,4,5,6}]

private def x4 : List X := [
  {2,3,4,5}]

private def x5 : List X := [
  {2,3,4,6}, {2,3,5,6}, {2,4,5,6}]

private def x6 : List X := [
  {3,4,5,6}]

private def y0 : List X := [
  {0,1,3,4,5,6}]

private def y1 : List X := [
  {0,1,3,4,5,7}]

private def y2 : List X := [
  {0,1,3,4,6,7}, {0,1,3,5,6,7}, {0,1,4,5,6,7}]

private def y3 : List X := [
  {0,2,3,4,5,6}]

private def y4 : List X := [
  {0,2,3,4,5,7}]

private def y5 : List X := [
  {0,2,3,4,6,7}, {0,2,3,5,6,7}, {0,2,4,5,6,7}]

private def y6 : List X := [
  {0,3,4,5,6,7}]

private def y7 : List X := [
  {1,2,3,4,5,6}]

private def y8 : List X := [
  {1,2,3,4,5,7}]

private def y9 : List X := [
  {1,2,3,4,6,7}, {1,2,3,5,6,7}, {1,2,4,5,6,7}]

private def y10 : List X := [
  {1,3,4,5,6,7}]

private def y11 : List X := [
  {2,3,4,5,6,7}]

private def r0 : Reihe := [
  ({0,1,3,4,5,6},[
  {0,3,4,5}, {0,3,4,6}, {0,3,5,6}, {0,4,5,6}, {1,3,4,5}, {1,3,4,6}, {1,3,5,6}, {1,4,5,6}, {3,4,5,6}])]

private def r0_0 : Reihe := [
  ({0,1,3,4,5,6},[
  {0,3,4,6}, {0,3,5,6}, {0,4,5,6}, {1,3,4,5}, {1,3,4,6}, {1,3,5,6}, {1,4,5,6}, {3,4,5,6}])]

private def r0_2 : Reihe := [
  ({0,1,3,4,5,6},[
  {0,3,4,5}, {0,3,4,6}, {0,3,5,6}, {0,4,5,6}, {1,3,4,6}, {1,3,5,6}, {1,4,5,6}, {3,4,5,6}])]

private def r1 : Reihe := [
  ({0,1,3,4,5,7},[
  {0,3,4,5}, {1,3,4,5}])]

private def r1_0 : Reihe := [
  ({0,1,3,4,5,7},[
  {1,3,4,5}])]

private def r1_2 : Reihe := [
  ({0,1,3,4,5,7},[
  {0,3,4,5}])]

private def r2 : Reihe := [
  ({0,1,3,4,6,7},[
  {0,3,4,6}, {1,3,4,6}]),
  ({0,1,3,5,6,7},[
  {0,3,5,6}, {1,3,5,6}]),
  ({0,1,4,5,6,7},[
  {0,4,5,6}, {1,4,5,6}])]

private def r3 : Reihe := [
  ({0,2,3,4,5,6},[
  {0,3,4,5}, {0,3,4,6}, {0,3,5,6}, {0,4,5,6}, {2,3,4,5}, {2,3,4,6}, {2,3,5,6}, {2,4,5,6}, {3,4,5,6}])]

private def r3_0_6 : Reihe := [
  ({0,2,3,4,5,6},[
  {0,3,4,6}, {0,3,5,6}, {0,4,5,6}, {2,3,4,5}, {2,3,4,6}, {2,3,5,6}, {2,4,5,6}])]

private def r3_4 : Reihe := [
  ({0,2,3,4,5,6},[
  {0,3,4,5}, {0,3,4,6}, {0,3,5,6}, {0,4,5,6}, {2,3,4,6}, {2,3,5,6}, {2,4,5,6}, {3,4,5,6}])]

private def r4 : Reihe := [
  ({0,2,3,4,5,7},[
  {0,3,4,5}, {2,3,4,5}])]

private def r4_0 : Reihe := [
  ({0,2,3,4,5,7},[
  {2,3,4,5}])]

private def r4_4 : Reihe := [
  ({0,2,3,4,5,7},[
  {0,3,4,5}])]

private def r5 : Reihe := [
  ({0,2,3,4,6,7},[
  {0,3,4,6}, {2,3,4,6}]),
  ({0,2,3,5,6,7},[
  {0,3,5,6}, {2,3,5,6}]),
  ({0,2,4,5,6,7},[
  {0,4,5,6}, {2,4,5,6}])]

private def r6_0 : Reihe := [
  ({0,3,4,5,6,7},[
  {0,3,4,6}, {0,3,5,6}, {0,4,5,6}, {3,4,5,6}])]

private def r6_0_6 : Reihe := [
  ({0,3,4,5,6,7},[
  {0,3,4,6}, {0,3,5,6}, {0,4,5,6}])]

private def r6_1 : Reihe := [
  ({0,3,4,5,6,7},[
  {0,3,4,5}, {3,4,5,6}])]

private def r7 : Reihe := [
  ({1,2,3,4,5,6},[
  {1,3,4,5}, {1,3,4,6}, {1,3,5,6}, {1,4,5,6}, {2,3,4,5}, {2,3,4,6}, {2,3,5,6}, {2,4,5,6}, {3,4,5,6}])]

private def r7_2 : Reihe := [
  ({1,2,3,4,5,6},[
  {1,3,4,6}, {1,3,5,6}, {1,4,5,6}, {2,3,4,5}, {2,3,4,6}, {2,3,5,6}, {2,4,5,6}, {3,4,5,6}])]

private def r7_4 : Reihe := [
  ({1,2,3,4,5,6},[
  {1,3,4,5}, {1,3,4,6}, {1,3,5,6}, {1,4,5,6}, {2,3,4,6}, {2,3,5,6}, {2,4,5,6}, {3,4,5,6}])]

private def r8 : Reihe := [
  ({1,2,3,4,5,7},[
  {1,3,4,5}, {2,3,4,5}])]

private def r8_2 : Reihe := [
  ({1,2,3,4,5,7},[
  {2,3,4,5}])]

private def r8_4 : Reihe := [
  ({1,2,3,4,5,7},[
  {1,3,4,5}])]

private def r9 : Reihe := [
  ({1,2,3,4,6,7},[
  {1,3,4,6}, {2,3,4,6}]),
  ({1,2,3,5,6,7},[
  {1,3,5,6}, {2,3,5,6}]),
  ({1,2,4,5,6,7},[
  {1,4,5,6}, {2,4,5,6}])]

private def r10 : Reihe := [
  ({1,3,4,5,6,7},[
  {1,3,4,5}, {1,3,4,6}, {1,3,5,6}, {1,4,5,6}, {3,4,5,6}])]

private def r10_2 : Reihe := [
  ({1,3,4,5,6,7},[
  {1,3,4,6}, {1,3,5,6}, {1,4,5,6}, {3,4,5,6}])]

private def r10_3 : Reihe := [
  ({1,3,4,5,6,7},[
  {1,3,4,5}, {3,4,5,6}])]

private def r11 : Reihe := [
  ({2,3,4,5,6,7},[
  {2,3,4,5}, {2,3,4,6}, {2,3,5,6}, {2,4,5,6}, {3,4,5,6}])]

private def r11_4 : Reihe := [
  ({2,3,4,5,6,7},[
  {2,3,4,6}, {2,3,5,6}, {2,4,5,6}, {3,4,5,6}])]

private def r11_6 : Reihe := [
  ({2,3,4,5,6,7},[
  {2,3,4,5}, {2,3,4,6}, {2,3,5,6}, {2,4,5,6}])]

theorem stark : Stark e6 2 (∅ : G) := by
  intro m u v cap pf wu wv
  have cy4 : wert m y4 ≤ 1 :=
    deckel cap y4
  have f0 : 4 ≤ 4 * wert m y0 + (wert m x0 + (wert m x1 + (wert m x2 + (wert m x3 + (wert m x6 + (0)))))) :=
    reihen pf 4 r0 [
  x0, x1, x2, x3, x6] (by decide +kernel)
  have f0_0 : 3 ≤ 3 * wert m y0 + (wert m x1 + (wert m x2 + (wert m x3 + (wert m x6 + (0))))) :=
    reihen pf 3 r0_0 [
  x1, x2, x3, x6] (by decide +kernel)
  have f0_2 : 3 ≤ 3 * wert m y0 + (wert m x0 + (wert m x1 + (wert m x3 + (wert m x6 + (0))))) :=
    reihen pf 3 r0_2 [
  x0, x1, x3, x6] (by decide +kernel)
  have f1 : 2 ≤ 2 * wert m y1 + (wert m x0 + (wert m x2 + (0))) :=
    reihen pf 2 r1 [
  x0, x2] (by decide +kernel)
  have f1_0 : 1 ≤ 1 * wert m y1 + (wert m x2 + (0)) :=
    reihen pf 1 r1_0 [
  x2] (by decide +kernel)
  have f1_2 : 1 ≤ 1 * wert m y1 + (wert m x0 + (0)) :=
    reihen pf 1 r1_2 [
  x0] (by decide +kernel)
  have f2 : 3 ≤ 1 * wert m y2 + (wert m x1 + (wert m x3 + (0))) :=
    reihen pf 1 r2 [
  x1, x3] (by decide +kernel)
  have f3 : 4 ≤ 4 * wert m y3 + (wert m x0 + (wert m x1 + (wert m x4 + (wert m x5 + (wert m x6 + (0)))))) :=
    reihen pf 4 r3 [
  x0, x1, x4, x5, x6] (by decide +kernel)
  have f3_0_6 : 2 ≤ 2 * wert m y3 + (wert m x1 + (wert m x4 + (wert m x5 + (0)))) :=
    reihen pf 2 r3_0_6 [
  x1, x4, x5] (by decide +kernel)
  have f3_4 : 3 ≤ 3 * wert m y3 + (wert m x0 + (wert m x1 + (wert m x5 + (wert m x6 + (0))))) :=
    reihen pf 3 r3_4 [
  x0, x1, x5, x6] (by decide +kernel)
  have f4 : 2 ≤ 2 * wert m y4 + (wert m x0 + (wert m x4 + (0))) :=
    reihen pf 2 r4 [
  x0, x4] (by decide +kernel)
  have f4_0 : 1 ≤ 1 * wert m y4 + (wert m x4 + (0)) :=
    reihen pf 1 r4_0 [
  x4] (by decide +kernel)
  have f4_4 : 1 ≤ 1 * wert m y4 + (wert m x0 + (0)) :=
    reihen pf 1 r4_4 [
  x0] (by decide +kernel)
  have f5 : 3 ≤ 1 * wert m y5 + (wert m x1 + (wert m x5 + (0))) :=
    reihen pf 1 r5 [
  x1, x5] (by decide +kernel)
  have f6_0 : 3 ≤ 3 * wert m y6 + (wert m x1 + (wert m x6 + (0))) :=
    reihen pf 3 r6_0 [
  x1, x6] (by decide +kernel)
  have f6_0_6 : 2 ≤ 2 * wert m y6 + (wert m x1 + (0)) :=
    reihen pf 2 r6_0_6 [
  x1] (by decide +kernel)
  have f6_1 : 1 ≤ 1 * wert m y6 + (wert m x0 + (wert m x6 + (0))) :=
    reihen pf 1 r6_1 [
  x0, x6] (by decide +kernel)
  have f7 : 4 ≤ 4 * wert m y7 + (wert m x2 + (wert m x3 + (wert m x4 + (wert m x5 + (wert m x6 + (0)))))) :=
    reihen pf 4 r7 [
  x2, x3, x4, x5, x6] (by decide +kernel)
  have f7_2 : 3 ≤ 3 * wert m y7 + (wert m x3 + (wert m x4 + (wert m x5 + (wert m x6 + (0))))) :=
    reihen pf 3 r7_2 [
  x3, x4, x5, x6] (by decide +kernel)
  have f7_4 : 3 ≤ 3 * wert m y7 + (wert m x2 + (wert m x3 + (wert m x5 + (wert m x6 + (0))))) :=
    reihen pf 3 r7_4 [
  x2, x3, x5, x6] (by decide +kernel)
  have f8 : 2 ≤ 2 * wert m y8 + (wert m x2 + (wert m x4 + (0))) :=
    reihen pf 2 r8 [
  x2, x4] (by decide +kernel)
  have f8_2 : 1 ≤ 1 * wert m y8 + (wert m x4 + (0)) :=
    reihen pf 1 r8_2 [
  x4] (by decide +kernel)
  have f8_4 : 1 ≤ 1 * wert m y8 + (wert m x2 + (0)) :=
    reihen pf 1 r8_4 [
  x2] (by decide +kernel)
  have f9 : 3 ≤ 1 * wert m y9 + (wert m x3 + (wert m x5 + (0))) :=
    reihen pf 1 r9 [
  x3, x5] (by decide +kernel)
  have f10 : 4 ≤ 4 * wert m y10 + (wert m x2 + (wert m x3 + (wert m x6 + (0)))) :=
    reihen pf 4 r10 [
  x2, x3, x6] (by decide +kernel)
  have f10_2 : 3 ≤ 3 * wert m y10 + (wert m x3 + (wert m x6 + (0))) :=
    reihen pf 3 r10_2 [
  x3, x6] (by decide +kernel)
  have f10_3 : 1 ≤ 1 * wert m y10 + (wert m x2 + (wert m x6 + (0))) :=
    reihen pf 1 r10_3 [
  x2, x6] (by decide +kernel)
  have f11 : 4 ≤ 4 * wert m y11 + (wert m x4 + (wert m x5 + (wert m x6 + (0)))) :=
    reihen pf 4 r11 [
  x4, x5, x6] (by decide +kernel)
  have f11_4 : 3 ≤ 3 * wert m y11 + (wert m x5 + (wert m x6 + (0))) :=
    reihen pf 3 r11_4 [
  x5, x6] (by decide +kernel)
  have f11_6 : 3 ≤ 3 * wert m y11 + (wert m x4 + (wert m x5 + (0))) :=
    reihen pf 3 r11_6 [
  x4, x5] (by decide +kernel)
  have a3_0 : wert m y0 + (wert m y1 + (wert m y2 + (wert m y3 + (wert m y4 + (wert m y5 + (wert m y6 + (wert m y7 + (wert m y8 + (wert m y9 + (wert m y10 + (wert m y11 + (0)))))))))))) ≤ u :=
    breite wu [
  y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11] (by decide +kernel)
  have a3_12 : wert m x2 + (wert m x3 + (wert m y3 + (wert m y4 + (wert m y5 + (wert m y6 + (wert m y11 + (0))))))) ≤ u :=
    breite wu [
  x2, x3, y3, y4, y5, y6, y11] (by decide +kernel)
  have a3_106 : wert m x1 + (wert m x3 + (wert m x5 + (wert m x6 + (wert m y1 + (wert m y4 + (wert m y8 + (0))))))) ≤ u :=
    breite wu [
  x1, x3, x5, x6, y1, y4, y8] (by decide +kernel)
  have a3_127 : wert m x0 + (wert m x1 + (wert m x2 + (wert m x3 + (wert m x4 + (wert m x5 + (wert m x6 + (0))))))) ≤ u :=
    breite wu [
  x0, x1, x2, x3, x4, x5, x6] (by decide +kernel)
  have a4_0 : wert m y0 + (wert m y1 + (wert m y2 + (wert m y3 + (wert m y4 + (wert m y5 + (wert m y6 + (wert m y7 + (wert m y8 + (wert m y9 + (wert m y10 + (wert m y11 + (0)))))))))))) ≤ v :=
    breite wv [
  y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11] (by decide +kernel)
  have a4_4 : wert m x2 + (wert m y2 + (wert m y3 + (wert m y4 + (wert m y5 + (wert m y6 + (wert m y9 + (wert m y11 + (0)))))))) ≤ v :=
    breite wv [
  x2, y2, y3, y4, y5, y6, y9, y11] (by decide +kernel)
  exact zahlen cy4 f0 f0_0 f0_2 f1 f1_0 f1_2 f2 f3 f3_0_6 f3_4 f4 f4_0 f4_4 f5 f6_0 f6_0_6 f6_1 f7 f7_2 f7_4 f8 f8_2 f8_4 f9 f10 f10_2 f10_3 f11 f11_4 f11_6 a3_0 a3_12 a3_106 a3_127 a4_0 a4_4 wu.1 wv.1

end ZL.Acht.Mehr.G5.F0
