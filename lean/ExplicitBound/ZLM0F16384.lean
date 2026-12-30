/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLMehrStark
import ExplicitBound.ZLM0D
import ExplicitBound.ZLM0F16384R

namespace ZL.Acht.Mehr.G0.F16384
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private def x0 : List X := [
  {0,1,2,3}]

private def x1 : List X := [
  {0,1,2,4}, {0,1,3,4}, {0,2,3,4}, {1,2,3,4}]

private def x2 : List X := [
  {0,1,2,5}, {0,1,3,5}, {0,2,3,5}, {1,2,3,5}]

private def x3 : List X := [
  {0,1,2,6}, {0,1,3,6}, {0,2,3,6}, {1,2,3,6}]

private def x4 : List X := [
  {0,1,4,6}, {0,2,4,6}, {0,3,4,6}, {1,2,4,6}, {1,3,4,6},
  {2,3,4,6}]

private def x5 : List X := [
  {0,1,5,6}, {0,2,5,6}, {0,3,5,6}, {1,2,5,6}, {1,3,5,6},
  {2,3,5,6}]

private def y0 : List X := [
  {0,1,2,3,4,5}]

private def y1 : List X := [
  {0,1,2,3,4,6}]

private def y2 : List X := [
  {0,1,2,3,4,7}]

private def y3 : List X := [
  {0,1,2,3,5,6}]

private def y4 : List X := [
  {0,1,2,3,5,7}]

private def y5 : List X := [
  {0,1,2,3,6,7}]

private def y6 : List X := [
  {0,1,2,4,5,6}, {0,1,3,4,5,6}, {0,2,3,4,5,6}, {1,2,3,4,5,6}]

private def y7 : List X := [
  {0,1,2,4,6,7}, {0,1,3,4,6,7}, {0,2,3,4,6,7}, {1,2,3,4,6,7}]

private def y8 : List X := [
  {0,1,2,5,6,7}, {0,1,3,5,6,7}, {0,2,3,5,6,7}, {1,2,3,5,6,7}]

private def y9 : List X := [
  {0,1,4,5,6,7}, {0,2,4,5,6,7}, {0,3,4,5,6,7}, {1,2,4,5,6,7}, {1,3,4,5,6,7},
  {2,3,4,5,6,7}]

private def z0 : List X := [
  {0,1,2,4,5,7}, {0,1,3,4,5,7}, {0,2,3,4,5,7}, {1,2,3,4,5,7}]

private def r1 : Reihe := [
  ({0,1,2,3,4,6},[
  {0,1,2,3}, {0,1,2,4}, {0,1,2,6}, {0,1,3,4}, {0,1,3,6}, {0,1,4,6}, {0,2,3,4}, {0,2,3,6}, {0,2,4,6}, {0,3,4,6},
  {1,2,3,4}, {1,2,3,6}, {1,2,4,6}, {1,3,4,6}, {2,3,4,6}])]

private def r1_4 : Reihe := [
  ({0,1,2,3,4,6},[
  {0,1,2,3}, {0,1,2,4}, {0,1,2,6}, {0,1,3,4}, {0,1,3,6}, {0,2,3,4}, {0,2,3,6}, {1,2,3,4}, {1,2,3,6}])]

private def r2_0 : Reihe := [
  ({0,1,2,3,4,7},[
  {0,1,2,4}, {0,1,3,4}, {0,2,3,4}, {1,2,3,4}])]

private def r2_1 : Reihe := [
  ({0,1,2,3,4,7},[
  {0,1,2,3}])]

private def r3 : Reihe := [
  ({0,1,2,3,5,6},[
  {0,1,2,3}, {0,1,2,5}, {0,1,2,6}, {0,1,3,5}, {0,1,3,6}, {0,1,5,6}, {0,2,3,5}, {0,2,3,6}, {0,2,5,6}, {0,3,5,6},
  {1,2,3,5}, {1,2,3,6}, {1,2,5,6}, {1,3,5,6}, {2,3,5,6}])]

private def r4_0 : Reihe := [
  ({0,1,2,3,5,7},[
  {0,1,2,5}, {0,1,3,5}, {0,2,3,5}, {1,2,3,5}])]

private def r4_2 : Reihe := [
  ({0,1,2,3,5,7},[
  {0,1,2,3}])]

private def r5 : Reihe := [
  ({0,1,2,3,6,7},[
  {0,1,2,3}, {0,1,2,6}, {0,1,3,6}, {0,2,3,6}, {1,2,3,6}])]

private def r5_0 : Reihe := [
  ({0,1,2,3,6,7},[
  {0,1,2,6}, {0,1,3,6}, {0,2,3,6}, {1,2,3,6}])]

private def r7 : Reihe := [
  ({0,1,2,4,6,7},[
  {0,1,2,4}, {0,1,2,6}, {0,1,4,6}, {0,2,4,6}, {1,2,4,6}]),
  ({0,1,3,4,6,7},[
  {0,1,3,4}, {0,1,3,6}, {0,1,4,6}, {0,3,4,6}, {1,3,4,6}]),
  ({0,2,3,4,6,7},[
  {0,2,3,4}, {0,2,3,6}, {0,2,4,6}, {0,3,4,6}, {2,3,4,6}]),
  ({1,2,3,4,6,7},[
  {1,2,3,4}, {1,2,3,6}, {1,2,4,6}, {1,3,4,6}, {2,3,4,6}])]

private def r7_1 : Reihe := [
  ({0,1,2,4,6,7},[
  {0,1,2,6}, {0,1,4,6}, {0,2,4,6}, {1,2,4,6}]),
  ({0,1,3,4,6,7},[
  {0,1,3,6}, {0,1,4,6}, {0,3,4,6}, {1,3,4,6}]),
  ({0,2,3,4,6,7},[
  {0,2,3,6}, {0,2,4,6}, {0,3,4,6}, {2,3,4,6}]),
  ({1,2,3,4,6,7},[
  {1,2,3,6}, {1,2,4,6}, {1,3,4,6}, {2,3,4,6}])]

private def r7_4 : Reihe := [
  ({0,1,2,4,6,7},[
  {0,1,2,4}, {0,1,2,6}]),
  ({0,1,3,4,6,7},[
  {0,1,3,4}, {0,1,3,6}]),
  ({0,2,3,4,6,7},[
  {0,2,3,4}, {0,2,3,6}]),
  ({1,2,3,4,6,7},[
  {1,2,3,4}, {1,2,3,6}])]

private def r8 : Reihe := [
  ({0,1,2,5,6,7},[
  {0,1,2,5}, {0,1,2,6}, {0,1,5,6}, {0,2,5,6}, {1,2,5,6}]),
  ({0,1,3,5,6,7},[
  {0,1,3,5}, {0,1,3,6}, {0,1,5,6}, {0,3,5,6}, {1,3,5,6}]),
  ({0,2,3,5,6,7},[
  {0,2,3,5}, {0,2,3,6}, {0,2,5,6}, {0,3,5,6}, {2,3,5,6}]),
  ({1,2,3,5,6,7},[
  {1,2,3,5}, {1,2,3,6}, {1,2,5,6}, {1,3,5,6}, {2,3,5,6}])]

private def r8_2 : Reihe := [
  ({0,1,2,5,6,7},[
  {0,1,2,6}, {0,1,5,6}, {0,2,5,6}, {1,2,5,6}]),
  ({0,1,3,5,6,7},[
  {0,1,3,6}, {0,1,5,6}, {0,3,5,6}, {1,3,5,6}]),
  ({0,2,3,5,6,7},[
  {0,2,3,6}, {0,2,5,6}, {0,3,5,6}, {2,3,5,6}]),
  ({1,2,3,5,6,7},[
  {1,2,3,6}, {1,2,5,6}, {1,3,5,6}, {2,3,5,6}])]

private def r8_5 : Reihe := [
  ({0,1,2,5,6,7},[
  {0,1,2,5}, {0,1,2,6}]),
  ({0,1,3,5,6,7},[
  {0,1,3,5}, {0,1,3,6}]),
  ({0,2,3,5,6,7},[
  {0,2,3,5}, {0,2,3,6}]),
  ({1,2,3,5,6,7},[
  {1,2,3,5}, {1,2,3,6}])]

private def r9 : Reihe := [
  ({0,1,4,5,6,7},[
  {0,1,4,6}, {0,1,5,6}]),
  ({0,2,4,5,6,7},[
  {0,2,4,6}, {0,2,5,6}]),
  ({0,3,4,5,6,7},[
  {0,3,4,6}, {0,3,5,6}]),
  ({1,2,4,5,6,7},[
  {1,2,4,6}, {1,2,5,6}]),
  ({1,3,4,5,6,7},[
  {1,3,4,6}, {1,3,5,6}]),
  ({2,3,4,5,6,7},[
  {2,3,4,6}, {2,3,5,6}])]

private def r9_4 : Reihe := [
  ({0,1,4,5,6,7},[
  {0,1,5,6}]),
  ({0,2,4,5,6,7},[
  {0,2,5,6}]),
  ({0,3,4,5,6,7},[
  {0,3,5,6}]),
  ({1,2,4,5,6,7},[
  {1,2,5,6}]),
  ({1,3,4,5,6,7},[
  {1,3,5,6}]),
  ({2,3,4,5,6,7},[
  {2,3,5,6}])]

private def r9_5 : Reihe := [
  ({0,1,4,5,6,7},[
  {0,1,4,6}]),
  ({0,2,4,5,6,7},[
  {0,2,4,6}]),
  ({0,3,4,5,6,7},[
  {0,3,4,6}]),
  ({1,2,4,5,6,7},[
  {1,2,4,6}]),
  ({1,3,4,5,6,7},[
  {1,3,4,6}]),
  ({2,3,4,5,6,7},[
  {2,3,4,6}])]

private def t0 : Reihe := [
  ({0,1,2,4,5,7},[
  ]),
  ({0,1,3,4,5,7},[
  ]),
  ({0,2,3,4,5,7},[
  ]),
  ({1,2,3,4,5,7},[
  ])]

theorem stark : Stark e6 16 ({{4,5}} : G) := by
  intro m u v cap pf wu wv
  have cx4 : wert m x4 ≤ 6 :=
    deckel cap x4
  have f1 : 10 ≤ 10 * wert m y1 + (wert m x0 + (wert m x1 + (wert m x3 + (wert m x4 + (0))))) :=
    reihen pf 10 r1 [
  x0, x1, x3, x4] (by decide +kernel)
  have f1_4 : 4 ≤ 4 * wert m y1 + (wert m x0 + (wert m x1 + (wert m x3 + (0)))) :=
    reihen pf 4 r1_4 [
  x0, x1, x3] (by decide +kernel)
  have f2_0 : 4 ≤ 4 * wert m y2 + (wert m x1 + (0)) :=
    reihen pf 4 r2_0 [
  x1] (by decide +kernel)
  have f2_1 : 1 ≤ 1 * wert m y2 + (wert m x0 + (0)) :=
    reihen pf 1 r2_1 [
  x0] (by decide +kernel)
  have f3 : 10 ≤ 10 * wert m y3 + (wert m x0 + (wert m x2 + (wert m x3 + (wert m x5 + (0))))) :=
    reihen pf 10 r3 [
  x0, x2, x3, x5] (by decide +kernel)
  have f4_0 : 4 ≤ 4 * wert m y4 + (wert m x2 + (0)) :=
    reihen pf 4 r4_0 [
  x2] (by decide +kernel)
  have f4_2 : 1 ≤ 1 * wert m y4 + (wert m x0 + (0)) :=
    reihen pf 1 r4_2 [
  x0] (by decide +kernel)
  have f5 : 4 ≤ 4 * wert m y5 + (wert m x0 + (wert m x3 + (0))) :=
    reihen pf 4 r5 [
  x0, x3] (by decide +kernel)
  have f5_0 : 3 ≤ 3 * wert m y5 + (wert m x3 + (0)) :=
    reihen pf 3 r5_0 [
  x3] (by decide +kernel)
  have f7 : 16 ≤ 4 * wert m y7 + (wert m x1 + (wert m x3 + (wert m x4 + (wert m x4 + (0))))) :=
    reihen pf 4 r7 [
  x1, x3, x4, x4] (by decide +kernel)
  have f7_1 : 12 ≤ 3 * wert m y7 + (wert m x3 + (wert m x4 + (wert m x4 + (0)))) :=
    reihen pf 3 r7_1 [
  x3, x4, x4] (by decide +kernel)
  have f7_4 : 4 ≤ 1 * wert m y7 + (wert m x1 + (wert m x3 + (0))) :=
    reihen pf 1 r7_4 [
  x1, x3] (by decide +kernel)
  have f8 : 16 ≤ 4 * wert m y8 + (wert m x2 + (wert m x3 + (wert m x5 + (wert m x5 + (0))))) :=
    reihen pf 4 r8 [
  x2, x3, x5, x5] (by decide +kernel)
  have f8_2 : 12 ≤ 3 * wert m y8 + (wert m x3 + (wert m x5 + (wert m x5 + (0)))) :=
    reihen pf 3 r8_2 [
  x3, x5, x5] (by decide +kernel)
  have f8_5 : 4 ≤ 1 * wert m y8 + (wert m x2 + (wert m x3 + (0))) :=
    reihen pf 1 r8_5 [
  x2, x3] (by decide +kernel)
  have f9 : 12 ≤ 2 * wert m y9 + (wert m x4 + (wert m x5 + (0))) :=
    reihen pf 2 r9 [
  x4, x5] (by decide +kernel)
  have f9_4 : 6 ≤ 1 * wert m y9 + (wert m x5 + (0)) :=
    reihen pf 1 r9_4 [
  x5] (by decide +kernel)
  have f9_5 : 6 ≤ 1 * wert m y9 + (wert m x4 + (0)) :=
    reihen pf 1 r9_5 [
  x4] (by decide +kernel)
  have a3_56 : wert m x3 + (wert m x4 + (wert m x5 + (wert m y0 + (wert m y2 + (wert m y4 + (wert m z0 + (0))))))) ≤ u :=
    breite wu [
  x3, x4, x5, y0, y2, y4, z0] (by decide +kernel)
  have a3_63 : wert m x0 + (wert m x1 + (wert m x2 + (wert m x3 + (wert m x4 + (wert m x5 + (0)))))) ≤ u :=
    breite wu [
  x0, x1, x2, x3, x4, x5] (by decide +kernel)
  have a4_0 : wert m y0 + (wert m y1 + (wert m y2 + (wert m y3 + (wert m y4 + (wert m y5 + (wert m y6 + (wert m y7 + (wert m y8 + (wert m y9 + (wert m z0 + (0))))))))))) ≤ v :=
    breite wv [
  y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, z0] (by decide +kernel)
  have a4_1 : wert m x0 + (wert m y6 + (wert m y7 + (wert m y8 + (wert m y9 + (wert m z0 + (0)))))) ≤ v :=
    breite wv [
  x0, y6, y7, y8, y9, z0] (by decide +kernel)
  have d0 : 4 ≤ 1 * wert m z0 + 0 :=
    reihen pf 1 t0 [] (by decide +kernel)
  exact zahlen cx4 f1 f1_4 f2_0 f2_1 f3 f4_0 f4_2 f5 f5_0 f7 f7_1 f7_4 f8 f8_2 f8_5 f9 f9_4 f9_5 a3_56 a3_63 a4_0 a4_1 d0 wu.1 wv.1

end ZL.Acht.Mehr.G0.F16384
