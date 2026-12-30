/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLMehrStark
import ExplicitBound.ZLM1D
import ExplicitBound.ZLM1F256R

namespace ZL.Acht.Mehr.G1.F256
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private def x0 : List X := [
  {0,2,3,4}]

private def x2 : List X := [
  {0,2,3,6}, {0,2,4,6}, {0,3,4,6}]

private def x3 : List X := [
  {0,2,5,6}, {0,3,5,6}, {0,4,5,6}]

private def x4 : List X := [
  {1,2,3,4}]

private def x5 : List X := [
  {1,2,3,6}, {1,2,4,6}, {1,3,4,6}]

private def x6 : List X := [
  {2,3,4,5}]

private def x7 : List X := [
  {2,3,4,6}]

private def x8 : List X := [
  {2,3,5,6}, {2,4,5,6}, {3,4,5,6}]

private def y0 : List X := [
  {0,1,2,3,4,5}]

private def y1 : List X := [
  {0,1,2,3,4,6}]

private def y2 : List X := [
  {0,1,2,3,4,7}]

private def y3 : List X := [
  {0,1,2,3,5,6}, {0,1,2,4,5,6}, {0,1,3,4,5,6}]

private def y4 : List X := [
  {0,1,2,3,6,7}, {0,1,2,4,6,7}, {0,1,3,4,6,7}]

private def y5 : List X := [
  {0,1,2,5,6,7}, {0,1,3,5,6,7}, {0,1,4,5,6,7}]

private def y6 : List X := [
  {0,2,3,4,5,6}]

private def y7 : List X := [
  {0,2,3,4,5,7}]

private def y8 : List X := [
  {0,2,3,4,6,7}]

private def y9 : List X := [
  {0,2,3,5,6,7}, {0,2,4,5,6,7}, {0,3,4,5,6,7}]

private def y10 : List X := [
  {1,2,3,4,5,6}]

private def y11 : List X := [
  {1,2,3,4,6,7}]

private def y12 : List X := [
  {1,2,3,5,6,7}, {1,2,4,5,6,7}, {1,3,4,5,6,7}]

private def y13 : List X := [
  {2,3,4,5,6,7}]

private def z0 : List X := [
  {0,1,2,3,5,7}, {0,1,2,4,5,7}, {0,1,3,4,5,7}]

private def z1 : List X := [
  {1,2,3,4,5,7}]

private def r2_0 : Reihe := [
  ({0,1,2,3,4,7},[
  {1,2,3,4}])]

private def r2_4 : Reihe := [
  ({0,1,2,3,4,7},[
  {0,2,3,4}])]

private def r4 : Reihe := [
  ({0,1,2,3,6,7},[
  {0,2,3,6}, {1,2,3,6}]),
  ({0,1,2,4,6,7},[
  {0,2,4,6}, {1,2,4,6}]),
  ({0,1,3,4,6,7},[
  {0,3,4,6}, {1,3,4,6}])]

private def r5 : Reihe := [
  ({0,1,2,5,6,7},[
  {0,2,5,6}]),
  ({0,1,3,5,6,7},[
  {0,3,5,6}]),
  ({0,1,4,5,6,7},[
  {0,4,5,6}])]

private def r7_0_1 : Reihe := [
  ({0,2,3,4,5,7},[
  {2,3,4,5}])]

private def r7_1_6 : Reihe := [
  ({0,2,3,4,5,7},[
  {0,2,3,4}])]

private def r8 : Reihe := [
  ({0,2,3,4,6,7},[
  {0,2,3,4}, {0,2,3,6}, {0,2,4,6}, {0,3,4,6}, {2,3,4,6}])]

private def r8_0 : Reihe := [
  ({0,2,3,4,6,7},[
  {0,2,3,6}, {0,2,4,6}, {0,3,4,6}, {2,3,4,6}])]

private def r8_0_7 : Reihe := [
  ({0,2,3,4,6,7},[
  {0,2,3,6}, {0,2,4,6}, {0,3,4,6}])]

private def r8_7 : Reihe := [
  ({0,2,3,4,6,7},[
  {0,2,3,4}, {0,2,3,6}, {0,2,4,6}, {0,3,4,6}])]

private def r9_1 : Reihe := [
  ({0,2,3,5,6,7},[
  {0,2,3,6}, {0,2,5,6}, {0,3,5,6}, {2,3,5,6}]),
  ({0,2,4,5,6,7},[
  {0,2,4,6}, {0,2,5,6}, {0,4,5,6}, {2,4,5,6}]),
  ({0,3,4,5,6,7},[
  {0,3,4,6}, {0,3,5,6}, {0,4,5,6}, {3,4,5,6}])]

private def r11 : Reihe := [
  ({1,2,3,4,6,7},[
  {1,2,3,4}, {1,2,3,6}, {1,2,4,6}, {1,3,4,6}, {2,3,4,6}])]

private def r11_4 : Reihe := [
  ({1,2,3,4,6,7},[
  {1,2,3,6}, {1,2,4,6}, {1,3,4,6}, {2,3,4,6}])]

private def r11_5 : Reihe := [
  ({1,2,3,4,6,7},[
  {1,2,3,4}, {2,3,4,6}])]

private def r12_5 : Reihe := [
  ({1,2,3,5,6,7},[
  {2,3,5,6}]),
  ({1,2,4,5,6,7},[
  {2,4,5,6}]),
  ({1,3,4,5,6,7},[
  {3,4,5,6}])]

private def r12_8 : Reihe := [
  ({1,2,3,5,6,7},[
  {1,2,3,6}]),
  ({1,2,4,5,6,7},[
  {1,2,4,6}]),
  ({1,3,4,5,6,7},[
  {1,3,4,6}])]

private def r13 : Reihe := [
  ({2,3,4,5,6,7},[
  {2,3,4,5}, {2,3,4,6}, {2,3,5,6}, {2,4,5,6}, {3,4,5,6}])]

private def r13_6 : Reihe := [
  ({2,3,4,5,6,7},[
  {2,3,4,6}, {2,3,5,6}, {2,4,5,6}, {3,4,5,6}])]

private def r13_8 : Reihe := [
  ({2,3,4,5,6,7},[
  {2,3,4,5}, {2,3,4,6}])]

private def t0 : Reihe := [
  ({0,1,2,3,5,7},[
  ]),
  ({0,1,2,4,5,7},[
  ]),
  ({0,1,3,4,5,7},[
  ])]

private def t1 : Reihe := [
  ({1,2,3,4,5,7},[
  ])]

theorem stark : Stark e6 11 ({{1,5}} : G) := by
  intro m u v _ pf wu wv
  have f2_0 : 1 ≤ 1 * wert m y2 + (wert m x4 + (0)) :=
    reihen pf 1 r2_0 [
  x4] (by decide +kernel)
  have f2_4 : 1 ≤ 1 * wert m y2 + (wert m x0 + (0)) :=
    reihen pf 1 r2_4 [
  x0] (by decide +kernel)
  have f4 : 3 ≤ 1 * wert m y4 + (wert m x2 + (wert m x5 + (0))) :=
    reihen pf 1 r4 [
  x2, x5] (by decide +kernel)
  have f5 : 3 ≤ 1 * wert m y5 + (wert m x3 + (0)) :=
    reihen pf 1 r5 [
  x3] (by decide +kernel)
  have f7_0_1 : 1 ≤ 1 * wert m y7 + (wert m x6 + (0)) :=
    reihen pf 1 r7_0_1 [
  x6] (by decide +kernel)
  have f7_1_6 : 1 ≤ 1 * wert m y7 + (wert m x0 + (0)) :=
    reihen pf 1 r7_1_6 [
  x0] (by decide +kernel)
  have f8 : 4 ≤ 4 * wert m y8 + (wert m x0 + (wert m x2 + (wert m x7 + (0)))) :=
    reihen pf 4 r8 [
  x0, x2, x7] (by decide +kernel)
  have f8_0 : 3 ≤ 3 * wert m y8 + (wert m x2 + (wert m x7 + (0))) :=
    reihen pf 3 r8_0 [
  x2, x7] (by decide +kernel)
  have f8_0_7 : 2 ≤ 2 * wert m y8 + (wert m x2 + (0)) :=
    reihen pf 2 r8_0_7 [
  x2] (by decide +kernel)
  have f8_7 : 3 ≤ 3 * wert m y8 + (wert m x0 + (wert m x2 + (0))) :=
    reihen pf 3 r8_7 [
  x0, x2] (by decide +kernel)
  have f9_1 : 9 ≤ 3 * wert m y9 + (wert m x2 + (wert m x3 + (wert m x3 + (wert m x8 + (0))))) :=
    reihen pf 3 r9_1 [
  x2, x3, x3, x8] (by decide +kernel)
  have f11 : 4 ≤ 4 * wert m y11 + (wert m x4 + (wert m x5 + (wert m x7 + (0)))) :=
    reihen pf 4 r11 [
  x4, x5, x7] (by decide +kernel)
  have f11_4 : 3 ≤ 3 * wert m y11 + (wert m x5 + (wert m x7 + (0))) :=
    reihen pf 3 r11_4 [
  x5, x7] (by decide +kernel)
  have f11_5 : 1 ≤ 1 * wert m y11 + (wert m x4 + (wert m x7 + (0))) :=
    reihen pf 1 r11_5 [
  x4, x7] (by decide +kernel)
  have f12_5 : 3 ≤ 1 * wert m y12 + (wert m x8 + (0)) :=
    reihen pf 1 r12_5 [
  x8] (by decide +kernel)
  have f12_8 : 3 ≤ 1 * wert m y12 + (wert m x5 + (0)) :=
    reihen pf 1 r12_8 [
  x5] (by decide +kernel)
  have f13 : 4 ≤ 4 * wert m y13 + (wert m x6 + (wert m x7 + (wert m x8 + (0)))) :=
    reihen pf 4 r13 [
  x6, x7, x8] (by decide +kernel)
  have f13_6 : 3 ≤ 3 * wert m y13 + (wert m x7 + (wert m x8 + (0))) :=
    reihen pf 3 r13_6 [
  x7, x8] (by decide +kernel)
  have f13_8 : 1 ≤ 1 * wert m y13 + (wert m x6 + (wert m x7 + (0))) :=
    reihen pf 1 r13_8 [
  x6, x7] (by decide +kernel)
  have a3_296 : wert m x3 + (wert m x5 + (wert m x8 + (wert m y0 + (wert m y2 + (wert m y7 + (wert m y8 + (wert m z0 + (wert m z1 + (0))))))))) ≤ u :=
    breite wu [
  x3, x5, x8, y0, y2, y7, y8, z0, z1] (by decide +kernel)
  have a3_428 : wert m x2 + (wert m x3 + (wert m x5 + (wert m x7 + (wert m x8 + (wert m y0 + (wert m y2 + (wert m y7 + (wert m z0 + (wert m z1 + (0)))))))))) ≤ u :=
    breite wu [
  x2, x3, x5, x7, x8, y0, y2, y7, z0, z1] (by decide +kernel)
  have a3_509 : wert m x0 + (wert m x2 + (wert m x3 + (wert m x4 + (wert m x5 + (wert m x6 + (wert m x7 + (wert m x8 + (wert m z0 + (0))))))))) ≤ u :=
    breite wu [
  x0, x2, x3, x4, x5, x6, x7, x8, z0] (by decide +kernel)
  have a4_0 : wert m y0 + (wert m y1 + (wert m y2 + (wert m y3 + (wert m y4 + (wert m y5 + (wert m y6 + (wert m y7 + (wert m y8 + (wert m y9 + (wert m y10 + (wert m y11 + (wert m y12 + (wert m y13 + (wert m z0 + (wert m z1 + (0)))))))))))))))) ≤ v :=
    breite wv [
  y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, z0, z1] (by decide +kernel)
  have a4_81 : wert m x0 + (wert m x4 + (wert m x6 + (wert m y3 + (wert m y4 + (wert m y5 + (wert m y9 + (wert m y12 + (wert m z0 + (0))))))))) ≤ v :=
    breite wv [
  x0, x4, x6, y3, y4, y5, y9, y12, z0] (by decide +kernel)
  have d0 : 3 ≤ 1 * wert m z0 + 0 :=
    reihen pf 1 t0 [] (by decide +kernel)
  have d1 : 1 ≤ 1 * wert m z1 + 0 :=
    reihen pf 1 t1 [] (by decide +kernel)
  exact zahlen f2_0 f2_4 f4 f5 f7_0_1 f7_1_6 f8 f8_0 f8_0_7 f8_7 f9_1 f11 f11_4 f11_5 f12_5 f12_8 f13 f13_6 f13_8 a3_296 a3_428 a3_509 a4_0 a4_81 d0 d1 wu.1 wv.1

end ZL.Acht.Mehr.G1.F256
