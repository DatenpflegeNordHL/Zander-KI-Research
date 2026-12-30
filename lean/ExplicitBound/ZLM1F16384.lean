/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLMehrStark
import ExplicitBound.ZLM1D
import ExplicitBound.ZLM1F16384R

namespace ZL.Acht.Mehr.G1.F16384
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private def x0 : List X := [
  {0,2,3,4}, {1,2,3,4}]

private def x1 : List X := [
  {0,2,3,5}, {1,2,3,5}]

private def x2 : List X := [
  {0,2,3,6}, {1,2,3,6}]

private def x3 : List X := [
  {0,2,4,6}, {0,3,4,6}, {1,2,4,6}, {1,3,4,6}]

private def x4 : List X := [
  {0,2,5,6}, {0,3,5,6}, {1,2,5,6}, {1,3,5,6}]

private def x5 : List X := [
  {2,3,4,6}]

private def x6 : List X := [
  {2,3,5,6}]

private def y0 : List X := [
  {0,1,2,3,4,6}]

private def y1 : List X := [
  {0,1,2,3,4,7}]

private def y2 : List X := [
  {0,1,2,3,5,6}]

private def y3 : List X := [
  {0,1,2,3,5,7}]

private def y4 : List X := [
  {0,1,2,3,6,7}]

private def y5 : List X := [
  {0,1,2,4,6,7}, {0,1,3,4,6,7}]

private def y6 : List X := [
  {0,1,2,5,6,7}, {0,1,3,5,6,7}]

private def y7 : List X := [
  {0,2,3,4,5,6}, {1,2,3,4,5,6}]

private def y8 : List X := [
  {0,2,3,4,6,7}, {1,2,3,4,6,7}]

private def y9 : List X := [
  {0,2,3,5,6,7}, {1,2,3,5,6,7}]

private def y10 : List X := [
  {0,2,4,5,6,7}, {0,3,4,5,6,7}, {1,2,4,5,6,7}, {1,3,4,5,6,7}]

private def y11 : List X := [
  {2,3,4,5,6,7}]

private def z0 : List X := [
  {0,1,2,4,5,7}, {0,1,3,4,5,7}]

private def z1 : List X := [
  {0,2,3,4,5,7}, {1,2,3,4,5,7}]

private def r1 : Reihe := [
  ({0,1,2,3,4,7},[
  {0,2,3,4}, {1,2,3,4}])]

private def r3 : Reihe := [
  ({0,1,2,3,5,7},[
  {0,2,3,5}, {1,2,3,5}])]

private def r4 : Reihe := [
  ({0,1,2,3,6,7},[
  {0,2,3,6}, {1,2,3,6}])]

private def r5 : Reihe := [
  ({0,1,2,4,6,7},[
  {0,2,4,6}, {1,2,4,6}]),
  ({0,1,3,4,6,7},[
  {0,3,4,6}, {1,3,4,6}])]

private def r6 : Reihe := [
  ({0,1,2,5,6,7},[
  {0,2,5,6}, {1,2,5,6}]),
  ({0,1,3,5,6,7},[
  {0,3,5,6}, {1,3,5,6}])]

private def r7_6 : Reihe := [
  ({0,2,3,4,5,6},[
  {0,2,3,4}, {0,2,3,5}, {0,2,3,6}, {0,2,4,6}, {0,2,5,6}, {0,3,4,6}, {0,3,5,6}, {2,3,4,6}]),
  ({1,2,3,4,5,6},[
  {1,2,3,4}, {1,2,3,5}, {1,2,3,6}, {1,2,4,6}, {1,2,5,6}, {1,3,4,6}, {1,3,5,6}, {2,3,4,6}])]

private def r8 : Reihe := [
  ({0,2,3,4,6,7},[
  {0,2,3,4}, {0,2,3,6}, {0,2,4,6}, {0,3,4,6}, {2,3,4,6}]),
  ({1,2,3,4,6,7},[
  {1,2,3,4}, {1,2,3,6}, {1,2,4,6}, {1,3,4,6}, {2,3,4,6}])]

private def r8_0 : Reihe := [
  ({0,2,3,4,6,7},[
  {0,2,3,6}, {0,2,4,6}, {0,3,4,6}, {2,3,4,6}]),
  ({1,2,3,4,6,7},[
  {1,2,3,6}, {1,2,4,6}, {1,3,4,6}, {2,3,4,6}])]

private def r8_0_5 : Reihe := [
  ({0,2,3,4,6,7},[
  {0,2,3,6}, {0,2,4,6}, {0,3,4,6}]),
  ({1,2,3,4,6,7},[
  {1,2,3,6}, {1,2,4,6}, {1,3,4,6}])]

private def r9 : Reihe := [
  ({0,2,3,5,6,7},[
  {0,2,3,5}, {0,2,3,6}, {0,2,5,6}, {0,3,5,6}, {2,3,5,6}]),
  ({1,2,3,5,6,7},[
  {1,2,3,5}, {1,2,3,6}, {1,2,5,6}, {1,3,5,6}, {2,3,5,6}])]

private def r9_6 : Reihe := [
  ({0,2,3,5,6,7},[
  {0,2,3,5}, {0,2,3,6}, {0,2,5,6}, {0,3,5,6}]),
  ({1,2,3,5,6,7},[
  {1,2,3,5}, {1,2,3,6}, {1,2,5,6}, {1,3,5,6}])]

private def r10 : Reihe := [
  ({0,2,4,5,6,7},[
  {0,2,4,6}, {0,2,5,6}]),
  ({0,3,4,5,6,7},[
  {0,3,4,6}, {0,3,5,6}]),
  ({1,2,4,5,6,7},[
  {1,2,4,6}, {1,2,5,6}]),
  ({1,3,4,5,6,7},[
  {1,3,4,6}, {1,3,5,6}])]

private def r10_3 : Reihe := [
  ({0,2,4,5,6,7},[
  {0,2,5,6}]),
  ({0,3,4,5,6,7},[
  {0,3,5,6}]),
  ({1,2,4,5,6,7},[
  {1,2,5,6}]),
  ({1,3,4,5,6,7},[
  {1,3,5,6}])]

private def r10_4 : Reihe := [
  ({0,2,4,5,6,7},[
  {0,2,4,6}]),
  ({0,3,4,5,6,7},[
  {0,3,4,6}]),
  ({1,2,4,5,6,7},[
  {1,2,4,6}]),
  ({1,3,4,5,6,7},[
  {1,3,4,6}])]

private def r11_5 : Reihe := [
  ({2,3,4,5,6,7},[
  {2,3,5,6}])]

private def r11_6 : Reihe := [
  ({2,3,4,5,6,7},[
  {2,3,4,6}])]

private def t0 : Reihe := [
  ({0,1,2,4,5,7},[
  ]),
  ({0,1,3,4,5,7},[
  ])]

private def t1 : Reihe := [
  ({0,2,3,4,5,7},[
  ]),
  ({1,2,3,4,5,7},[
  ])]

theorem stark : Stark e6 11 ({{4,5}} : G) := by
  intro m u v cap pf wu wv
  have cx5 : wert m x5 ≤ 1 :=
    deckel cap x5
  have cx6 : wert m x6 ≤ 1 :=
    deckel cap x6
  have f1 : 2 ≤ 2 * wert m y1 + (wert m x0 + (0)) :=
    reihen pf 2 r1 [
  x0] (by decide +kernel)
  have f3 : 2 ≤ 2 * wert m y3 + (wert m x1 + (0)) :=
    reihen pf 2 r3 [
  x1] (by decide +kernel)
  have f4 : 1 ≤ 1 * wert m y4 + (wert m x2 + (0)) :=
    reihen pf 1 r4 [
  x2] (by decide +kernel)
  have f5 : 2 ≤ 1 * wert m y5 + (wert m x3 + (0)) :=
    reihen pf 1 r5 [
  x3] (by decide +kernel)
  have f6 : 2 ≤ 1 * wert m y6 + (wert m x4 + (0)) :=
    reihen pf 1 r6 [
  x4] (by decide +kernel)
  have f7_6 : 8 ≤ 4 * wert m y7 + (wert m x0 + (wert m x1 + (wert m x2 + (wert m x3 + (wert m x4 + (wert m x5 + (wert m x5 + (0)))))))) :=
    reihen pf 4 r7_6 [
  x0, x1, x2, x3, x4, x5, x5] (by decide +kernel)
  have f8 : 8 ≤ 4 * wert m y8 + (wert m x0 + (wert m x2 + (wert m x3 + (wert m x5 + (wert m x5 + (0)))))) :=
    reihen pf 4 r8 [
  x0, x2, x3, x5, x5] (by decide +kernel)
  have f8_0 : 6 ≤ 3 * wert m y8 + (wert m x2 + (wert m x3 + (wert m x5 + (wert m x5 + (0))))) :=
    reihen pf 3 r8_0 [
  x2, x3, x5, x5] (by decide +kernel)
  have f8_0_5 : 4 ≤ 2 * wert m y8 + (wert m x2 + (wert m x3 + (0))) :=
    reihen pf 2 r8_0_5 [
  x2, x3] (by decide +kernel)
  have f9 : 8 ≤ 4 * wert m y9 + (wert m x1 + (wert m x2 + (wert m x4 + (wert m x6 + (wert m x6 + (0)))))) :=
    reihen pf 4 r9 [
  x1, x2, x4, x6, x6] (by decide +kernel)
  have f9_6 : 6 ≤ 3 * wert m y9 + (wert m x1 + (wert m x2 + (wert m x4 + (0)))) :=
    reihen pf 3 r9_6 [
  x1, x2, x4] (by decide +kernel)
  have f10 : 8 ≤ 2 * wert m y10 + (wert m x3 + (wert m x4 + (0))) :=
    reihen pf 2 r10 [
  x3, x4] (by decide +kernel)
  have f10_3 : 4 ≤ 1 * wert m y10 + (wert m x4 + (0)) :=
    reihen pf 1 r10_3 [
  x4] (by decide +kernel)
  have f10_4 : 4 ≤ 1 * wert m y10 + (wert m x3 + (0)) :=
    reihen pf 1 r10_4 [
  x3] (by decide +kernel)
  have f11_5 : 1 ≤ 1 * wert m y11 + (wert m x6 + (0)) :=
    reihen pf 1 r11_5 [
  x6] (by decide +kernel)
  have f11_6 : 1 ≤ 1 * wert m y11 + (wert m x5 + (0)) :=
    reihen pf 1 r11_6 [
  x5] (by decide +kernel)
  have a3_28 : wert m x2 + (wert m x3 + (wert m x4 + (wert m y1 + (wert m y3 + (wert m y11 + (wert m z0 + (wert m z1 + (0)))))))) ≤ u :=
    breite wu [
  x2, x3, x4, y1, y3, y11, z0, z1] (by decide +kernel)
  have a3_31 : wert m x0 + (wert m x1 + (wert m x2 + (wert m x3 + (wert m x4 + (wert m y11 + (wert m z0 + (0))))))) ≤ u :=
    breite wu [
  x0, x1, x2, x3, x4, y11, z0] (by decide +kernel)
  have a3_124 : wert m x2 + (wert m x3 + (wert m x4 + (wert m x5 + (wert m x6 + (wert m y1 + (wert m y3 + (wert m z0 + (wert m z1 + (0))))))))) ≤ u :=
    breite wu [
  x2, x3, x4, x5, x6, y1, y3, z0, z1] (by decide +kernel)
  have a3_126 : wert m x1 + (wert m x2 + (wert m x3 + (wert m x4 + (wert m x5 + (wert m x6 + (wert m y1 + (wert m z0 + (0)))))))) ≤ u :=
    breite wu [
  x1, x2, x3, x4, x5, x6, y1, z0] (by decide +kernel)
  have a3_127 : wert m x0 + (wert m x1 + (wert m x2 + (wert m x3 + (wert m x4 + (wert m x5 + (wert m x6 + (wert m z0 + (0)))))))) ≤ u :=
    breite wu [
  x0, x1, x2, x3, x4, x5, x6, z0] (by decide +kernel)
  have a4_0 : wert m y0 + (wert m y1 + (wert m y2 + (wert m y3 + (wert m y4 + (wert m y5 + (wert m y6 + (wert m y7 + (wert m y8 + (wert m y9 + (wert m y10 + (wert m y11 + (wert m z0 + (wert m z1 + (0)))))))))))))) ≤ v :=
    breite wv [
  y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, z0, z1] (by decide +kernel)
  have a4_2 : wert m x1 + (wert m y0 + (wert m y1 + (wert m y4 + (wert m y5 + (wert m y6 + (wert m y8 + (wert m y10 + (wert m y11 + (wert m z0 + (0)))))))))) ≤ v :=
    breite wv [
  x1, y0, y1, y4, y5, y6, y8, y10, y11, z0] (by decide +kernel)
  have a4_3 : wert m x0 + (wert m x1 + (wert m y4 + (wert m y5 + (wert m y6 + (wert m y10 + (wert m y11 + (wert m z0 + (0)))))))) ≤ v :=
    breite wv [
  x0, x1, y4, y5, y6, y10, y11, z0] (by decide +kernel)
  have d0 : 2 ≤ 1 * wert m z0 + 0 :=
    reihen pf 1 t0 [] (by decide +kernel)
  have d1 : 2 ≤ 1 * wert m z1 + 0 :=
    reihen pf 1 t1 [] (by decide +kernel)
  exact zahlen cx5 cx6 f1 f3 f4 f5 f6 f7_6 f8 f8_0 f8_0_5 f9 f9_6 f10 f10_3 f10_4 f11_5 f11_6 a3_28 a3_31 a3_124 a3_126 a3_127 a4_0 a4_2 a4_3 d0 d1 wu.1 wv.1

end ZL.Acht.Mehr.G1.F16384
