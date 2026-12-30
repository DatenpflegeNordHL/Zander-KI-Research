/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLMehrStark
import ExplicitBound.ZLM0D
import ExplicitBound.ZLM0F24576R

namespace ZL.Acht.Mehr.G0.F24576
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private def x0 : List X := [
  {0,1,2,3}, {0,1,2,4}]

private def x1 : List X := [
  {0,1,2,5}]

private def x2 : List X := [
  {0,1,2,6}]

private def x3 : List X := [
  {0,1,3,4}, {0,2,3,4}, {1,2,3,4}]

private def x4 : List X := [
  {0,1,3,6}, {0,1,4,6}, {0,2,3,6}, {0,2,4,6}, {1,2,3,6},
  {1,2,4,6}]

private def x5 : List X := [
  {0,1,5,6}, {0,2,5,6}, {1,2,5,6}]

private def y0 : List X := [
  {0,1,2,3,4,5}]

private def y1 : List X := [
  {0,1,2,3,4,6}]

private def y2 : List X := [
  {0,1,2,3,4,7}]

private def y3 : List X := [
  {0,1,2,3,5,6}, {0,1,2,4,5,6}]

private def y4 : List X := [
  {0,1,2,3,6,7}, {0,1,2,4,6,7}]

private def y5 : List X := [
  {0,1,2,5,6,7}]

private def y6 : List X := [
  {0,1,3,4,5,6}, {0,2,3,4,5,6}, {1,2,3,4,5,6}]

private def y7 : List X := [
  {0,1,3,4,6,7}, {0,2,3,4,6,7}, {1,2,3,4,6,7}]

private def y8 : List X := [
  {0,1,3,5,6,7}, {0,1,4,5,6,7}, {0,2,3,5,6,7}, {0,2,4,5,6,7}, {1,2,3,5,6,7},
  {1,2,4,5,6,7}]

private def z0 : List X := [
  {0,1,2,3,5,7}, {0,1,2,4,5,7}]

private def z1 : List X := [
  {0,1,3,4,5,7}, {0,2,3,4,5,7}, {1,2,3,4,5,7}]

private def z2 : List X := [
  {0,3,4,5,6,7}, {1,3,4,5,6,7}, {2,3,4,5,6,7}]

private def r2 : Reihe := [
  ({0,1,2,3,4,7},[
  {0,1,2,3}, {0,1,2,4}, {0,1,3,4}, {0,2,3,4}, {1,2,3,4}])]

private def r3_0 : Reihe := [
  ({0,1,2,3,5,6},[
  {0,1,2,5}, {0,1,2,6}, {0,1,3,6}, {0,1,5,6}, {0,2,3,6}, {0,2,5,6}, {1,2,3,6}, {1,2,5,6}]),
  ({0,1,2,4,5,6},[
  {0,1,2,5}, {0,1,2,6}, {0,1,4,6}, {0,1,5,6}, {0,2,4,6}, {0,2,5,6}, {1,2,4,6}, {1,2,5,6}])]

private def r4_0 : Reihe := [
  ({0,1,2,3,6,7},[
  {0,1,2,6}, {0,1,3,6}, {0,2,3,6}, {1,2,3,6}]),
  ({0,1,2,4,6,7},[
  {0,1,2,6}, {0,1,4,6}, {0,2,4,6}, {1,2,4,6}])]

private def r5 : Reihe := [
  ({0,1,2,5,6,7},[
  {0,1,2,5}, {0,1,2,6}, {0,1,5,6}, {0,2,5,6}, {1,2,5,6}])]

private def r5_5 : Reihe := [
  ({0,1,2,5,6,7},[
  {0,1,2,5}, {0,1,2,6}])]

private def r8 : Reihe := [
  ({0,1,3,5,6,7},[
  {0,1,3,6}, {0,1,5,6}]),
  ({0,1,4,5,6,7},[
  {0,1,4,6}, {0,1,5,6}]),
  ({0,2,3,5,6,7},[
  {0,2,3,6}, {0,2,5,6}]),
  ({0,2,4,5,6,7},[
  {0,2,4,6}, {0,2,5,6}]),
  ({1,2,3,5,6,7},[
  {1,2,3,6}, {1,2,5,6}]),
  ({1,2,4,5,6,7},[
  {1,2,4,6}, {1,2,5,6}])]

private def r8_5 : Reihe := [
  ({0,1,3,5,6,7},[
  {0,1,3,6}]),
  ({0,1,4,5,6,7},[
  {0,1,4,6}]),
  ({0,2,3,5,6,7},[
  {0,2,3,6}]),
  ({0,2,4,5,6,7},[
  {0,2,4,6}]),
  ({1,2,3,5,6,7},[
  {1,2,3,6}]),
  ({1,2,4,5,6,7},[
  {1,2,4,6}])]

private def t0 : Reihe := [
  ({0,1,2,3,5,7},[
  ]),
  ({0,1,2,4,5,7},[
  ])]

private def t1 : Reihe := [
  ({0,1,3,4,5,7},[
  ]),
  ({0,2,3,4,5,7},[
  ]),
  ({1,2,3,4,5,7},[
  ])]

private def t2 : Reihe := [
  ({0,3,4,5,6,7},[
  ]),
  ({1,3,4,5,6,7},[
  ]),
  ({2,3,4,5,6,7},[
  ])]

theorem stark : Stark e6 16 ({{3,5},{4,5}} : G) := by
  intro m u v _ pf wu wv
  have f2 : 5 ≤ 5 * wert m y2 + (wert m x0 + (wert m x3 + (0))) :=
    reihen pf 5 r2 [
  x0, x3] (by decide +kernel)
  have f3_0 : 8 ≤ 4 * wert m y3 + (wert m x1 + (wert m x1 + (wert m x2 + (wert m x2 + (wert m x4 + (wert m x5 + (wert m x5 + (0)))))))) :=
    reihen pf 4 r3_0 [
  x1, x1, x2, x2, x4, x5, x5] (by decide +kernel)
  have f4_0 : 6 ≤ 3 * wert m y4 + (wert m x2 + (wert m x2 + (wert m x4 + (0)))) :=
    reihen pf 3 r4_0 [
  x2, x2, x4] (by decide +kernel)
  have f5 : 4 ≤ 4 * wert m y5 + (wert m x1 + (wert m x2 + (wert m x5 + (0)))) :=
    reihen pf 4 r5 [
  x1, x2, x5] (by decide +kernel)
  have f5_5 : 1 ≤ 1 * wert m y5 + (wert m x1 + (wert m x2 + (0))) :=
    reihen pf 1 r5_5 [
  x1, x2] (by decide +kernel)
  have f8 : 12 ≤ 2 * wert m y8 + (wert m x4 + (wert m x5 + (wert m x5 + (0)))) :=
    reihen pf 2 r8 [
  x4, x5, x5] (by decide +kernel)
  have f8_5 : 6 ≤ 1 * wert m y8 + (wert m x4 + (0)) :=
    reihen pf 1 r8_5 [
  x4] (by decide +kernel)
  have a3_52 : wert m x2 + (wert m x4 + (wert m x5 + (wert m y0 + (wert m y2 + (wert m z0 + (wert m z1 + (wert m z2 + (0)))))))) ≤ u :=
    breite wu [
  x2, x4, x5, y0, y2, z0, z1, z2] (by decide +kernel)
  have a3_63 : wert m x0 + (wert m x1 + (wert m x2 + (wert m x3 + (wert m x4 + (wert m x5 + (wert m z2 + (0))))))) ≤ u :=
    breite wu [
  x0, x1, x2, x3, x4, x5, z2] (by decide +kernel)
  have a4_0 : wert m y0 + (wert m y1 + (wert m y2 + (wert m y3 + (wert m y4 + (wert m y5 + (wert m y6 + (wert m y7 + (wert m y8 + (wert m z0 + (wert m z1 + (wert m z2 + (0)))))))))))) ≤ v :=
    breite wv [
  y0, y1, y2, y3, y4, y5, y6, y7, y8, z0, z1, z2] (by decide +kernel)
  have d0 : 2 ≤ 1 * wert m z0 + 0 :=
    reihen pf 1 t0 [] (by decide +kernel)
  have d1 : 3 ≤ 1 * wert m z1 + 0 :=
    reihen pf 1 t1 [] (by decide +kernel)
  have d2 : 3 ≤ 1 * wert m z2 + 0 :=
    reihen pf 1 t2 [] (by decide +kernel)
  exact zahlen f2 f3_0 f4_0 f5 f5_5 f8 f8_5 a3_52 a3_63 a4_0 d0 d1 d2 wu.1 wv.1

end ZL.Acht.Mehr.G0.F24576
