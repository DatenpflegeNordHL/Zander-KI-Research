/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLMehrStark
import ExplicitBound.ZLM1D
import ExplicitBound.ZLM1F384R

namespace ZL.Acht.Mehr.G1.F384
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private def x0 : List X := [
  {0,2,3,4}, {0,2,3,5}]

private def x1 : List X := [
  {0,2,3,6}]

private def x3 : List X := [
  {0,2,4,6}, {0,2,5,6}, {0,3,4,6}, {0,3,5,6}]

private def x5 : List X := [
  {1,2,3,6}]

private def x6 : List X := [
  {2,3,4,5}]

private def x7 : List X := [
  {2,3,4,6}, {2,3,5,6}]

private def x8 : List X := [
  {2,4,5,6}, {3,4,5,6}]

private def y0 : List X := [
  {0,1,2,3,4,5}]

private def y1 : List X := [
  {0,1,2,3,4,6}, {0,1,2,3,5,6}]

private def y2 : List X := [
  {0,1,2,3,6,7}]

private def y3 : List X := [
  {0,1,2,4,5,6}, {0,1,3,4,5,6}]

private def y4 : List X := [
  {0,1,2,4,6,7}, {0,1,2,5,6,7}, {0,1,3,4,6,7}, {0,1,3,5,6,7}]

private def y5 : List X := [
  {0,2,3,4,5,6}]

private def y6 : List X := [
  {0,2,3,4,5,7}]

private def y7 : List X := [
  {0,2,3,4,6,7}, {0,2,3,5,6,7}]

private def y8 : List X := [
  {0,2,4,5,6,7}, {0,3,4,5,6,7}]

private def y9 : List X := [
  {1,2,3,4,5,6}]

private def y10 : List X := [
  {1,2,3,4,6,7}, {1,2,3,5,6,7}]

private def y11 : List X := [
  {2,3,4,5,6,7}]

private def z0 : List X := [
  {0,1,2,3,4,7}, {0,1,2,3,5,7}]

private def z1 : List X := [
  {0,1,2,4,5,7}, {0,1,3,4,5,7}]

private def z2 : List X := [
  {0,1,4,5,6,7}]

private def z3 : List X := [
  {1,2,3,4,5,7}]

private def z4 : List X := [
  {1,2,4,5,6,7}, {1,3,4,5,6,7}]

private def r4 : Reihe := [
  ({0,1,2,4,6,7},[
  {0,2,4,6}]),
  ({0,1,2,5,6,7},[
  {0,2,5,6}]),
  ({0,1,3,4,6,7},[
  {0,3,4,6}]),
  ({0,1,3,5,6,7},[
  {0,3,5,6}])]

private def r7 : Reihe := [
  ({0,2,3,4,6,7},[
  {0,2,3,4}, {0,2,3,6}, {0,2,4,6}, {0,3,4,6}, {2,3,4,6}]),
  ({0,2,3,5,6,7},[
  {0,2,3,5}, {0,2,3,6}, {0,2,5,6}, {0,3,5,6}, {2,3,5,6}])]

private def r10 : Reihe := [
  ({1,2,3,4,6,7},[
  {1,2,3,6}, {2,3,4,6}]),
  ({1,2,3,5,6,7},[
  {1,2,3,6}, {2,3,5,6}])]

private def r11 : Reihe := [
  ({2,3,4,5,6,7},[
  {2,3,4,5}, {2,3,4,6}, {2,3,5,6}, {2,4,5,6}, {3,4,5,6}])]

private def t0 : Reihe := [
  ({0,1,2,3,4,7},[
  ]),
  ({0,1,2,3,5,7},[
  ])]

private def t1 : Reihe := [
  ({0,1,2,4,5,7},[
  ]),
  ({0,1,3,4,5,7},[
  ])]

private def t2 : Reihe := [
  ({0,1,4,5,6,7},[
  ])]

private def t3 : Reihe := [
  ({1,2,3,4,5,7},[
  ])]

private def t4 : Reihe := [
  ({1,2,4,5,6,7},[
  ]),
  ({1,3,4,5,6,7},[
  ])]

theorem stark : Stark e6 11 ({{1,4},{1,5}} : G) := by
  intro m u v cap pf wu wv
  have cx0 : wert m x0 ≤ 2 :=
    deckel cap x0
  have cx6 : wert m x6 ≤ 1 :=
    deckel cap x6
  have cx8 : wert m x8 ≤ 2 :=
    deckel cap x8
  have f4 : 4 ≤ 1 * wert m y4 + (wert m x3 + (0)) :=
    reihen pf 1 r4 [
  x3] (by decide +kernel)
  have f7 : 8 ≤ 4 * wert m y7 + (wert m x0 + (wert m x1 + (wert m x1 + (wert m x3 + (wert m x7 + (0)))))) :=
    reihen pf 4 r7 [
  x0, x1, x1, x3, x7] (by decide +kernel)
  have f10 : 4 ≤ 2 * wert m y10 + (wert m x5 + (wert m x5 + (wert m x7 + (0)))) :=
    reihen pf 2 r10 [
  x5, x5, x7] (by decide +kernel)
  have f11 : 4 ≤ 4 * wert m y11 + (wert m x6 + (wert m x7 + (wert m x8 + (0)))) :=
    reihen pf 4 r11 [
  x6, x7, x8] (by decide +kernel)
  have a3_170 : wert m x1 + (wert m x3 + (wert m x5 + (wert m x7 + (wert m y0 + (wert m y6 + (wert m z0 + (wert m z1 + (wert m z2 + (wert m z3 + (wert m z4 + (0))))))))))) ≤ u :=
    breite wu [
  x1, x3, x5, x7, y0, y6, z0, z1, z2, z3, z4] (by decide +kernel)
  have a4_0 : wert m y0 + (wert m y1 + (wert m y2 + (wert m y3 + (wert m y4 + (wert m y5 + (wert m y6 + (wert m y7 + (wert m y8 + (wert m y9 + (wert m y10 + (wert m y11 + (wert m z0 + (wert m z1 + (wert m z2 + (wert m z3 + (wert m z4 + (0))))))))))))))))) ≤ v :=
    breite wv [
  y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, z0, z1, z2, z3, z4] (by decide +kernel)
  have d0 : 2 ≤ 1 * wert m z0 + 0 :=
    reihen pf 1 t0 [] (by decide +kernel)
  have d1 : 2 ≤ 1 * wert m z1 + 0 :=
    reihen pf 1 t1 [] (by decide +kernel)
  have d2 : 1 ≤ 1 * wert m z2 + 0 :=
    reihen pf 1 t2 [] (by decide +kernel)
  have d3 : 1 ≤ 1 * wert m z3 + 0 :=
    reihen pf 1 t3 [] (by decide +kernel)
  have d4 : 2 ≤ 1 * wert m z4 + 0 :=
    reihen pf 1 t4 [] (by decide +kernel)
  exact zahlen cx0 cx6 cx8 f4 f7 f10 f11 a3_170 a4_0 d0 d1 d2 d3 d4 wu.1 wv.1

end ZL.Acht.Mehr.G1.F384
