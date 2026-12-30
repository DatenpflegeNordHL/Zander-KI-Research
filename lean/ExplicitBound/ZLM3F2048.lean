/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLMehrStark
import ExplicitBound.ZLM3D
import ExplicitBound.ZLM3F2048R

namespace ZL.Acht.Mehr.G3.F2048
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private def x0 : List X := [
  {0,3,4,5}]

private def x1 : List X := [
  {0,3,4,6}]

private def x2 : List X := [
  {0,3,5,6}, {0,4,5,6}]

private def x3 : List X := [
  {1,2,3,4}]

private def x4 : List X := [
  {1,2,3,6}, {1,2,4,6}]

private def x5 : List X := [
  {1,3,4,5}]

private def x6 : List X := [
  {1,3,4,6}]

private def x7 : List X := [
  {1,3,5,6}, {1,4,5,6}]

private def x8 : List X := [
  {2,3,4,6}]

private def x9 : List X := [
  {3,4,5,6}]

private def y0 : List X := [
  {0,1,2,3,4,6}]

private def y1 : List X := [
  {0,1,2,3,4,7}]

private def y2 : List X := [
  {0,1,3,4,5,6}]

private def y3 : List X := [
  {0,1,3,4,5,7}]

private def y4 : List X := [
  {0,1,3,4,6,7}]

private def y5 : List X := [
  {0,1,3,5,6,7}, {0,1,4,5,6,7}]

private def y6 : List X := [
  {0,2,3,4,5,6}]

private def y7 : List X := [
  {0,2,3,4,6,7}]

private def y8 : List X := [
  {0,2,3,5,6,7}, {0,2,4,5,6,7}]

private def y9 : List X := [
  {0,3,4,5,6,7}]

private def y10 : List X := [
  {1,2,3,4,5,6}]

private def y11 : List X := [
  {1,2,3,4,6,7}]

private def y12 : List X := [
  {1,2,3,5,6,7}, {1,2,4,5,6,7}]

private def y13 : List X := [
  {1,3,4,5,6,7}]

private def y14 : List X := [
  {2,3,4,5,6,7}]

private def z0 : List X := [
  {0,1,2,3,5,7}, {0,1,2,4,5,7}]

private def z1 : List X := [
  {0,2,3,4,5,7}]

private def z2 : List X := [
  {1,2,3,4,5,7}]

private def r1 : Reihe := [
  ({0,1,2,3,4,7},[
  {1,2,3,4}])]

private def r3 : Reihe := [
  ({0,1,3,4,5,7},[
  {0,3,4,5}, {1,3,4,5}])]

private def r4 : Reihe := [
  ({0,1,3,4,6,7},[
  {0,3,4,6}, {1,3,4,6}])]

private def r7 : Reihe := [
  ({0,2,3,4,6,7},[
  {0,3,4,6}, {2,3,4,6}])]

private def r8 : Reihe := [
  ({0,2,3,5,6,7},[
  {0,3,5,6}]),
  ({0,2,4,5,6,7},[
  {0,4,5,6}])]

private def r9 : Reihe := [
  ({0,3,4,5,6,7},[
  {0,3,4,5}, {0,3,4,6}, {0,3,5,6}, {0,4,5,6}, {3,4,5,6}])]

private def r11 : Reihe := [
  ({1,2,3,4,6,7},[
  {1,2,3,4}, {1,2,3,6}, {1,2,4,6}, {1,3,4,6}, {2,3,4,6}])]

private def r12 : Reihe := [
  ({1,2,3,5,6,7},[
  {1,2,3,6}, {1,3,5,6}]),
  ({1,2,4,5,6,7},[
  {1,2,4,6}, {1,4,5,6}])]

private def r13 : Reihe := [
  ({1,3,4,5,6,7},[
  {1,3,4,5}, {1,3,4,6}, {1,3,5,6}, {1,4,5,6}, {3,4,5,6}])]

private def r14 : Reihe := [
  ({2,3,4,5,6,7},[
  {2,3,4,6}, {3,4,5,6}])]

private def t0 : Reihe := [
  ({0,1,2,3,5,7},[
  ]),
  ({0,1,2,4,5,7},[
  ])]

private def t1 : Reihe := [
  ({0,2,3,4,5,7},[
  ])]

private def t2 : Reihe := [
  ({1,2,3,4,5,7},[
  ])]

theorem stark : Stark e6 6 ({{2,5}} : G) := by
  intro m u v cap pf wu wv
  have cx0 : wert m x0 ≤ 1 :=
    deckel cap x0
  have f1 : 1 ≤ 1 * wert m y1 + (wert m x3 + (0)) :=
    reihen pf 1 r1 [
  x3] (by decide +kernel)
  have f3 : 2 ≤ 2 * wert m y3 + (wert m x0 + (wert m x5 + (0))) :=
    reihen pf 2 r3 [
  x0, x5] (by decide +kernel)
  have f4 : 1 ≤ 1 * wert m y4 + (wert m x1 + (wert m x6 + (0))) :=
    reihen pf 1 r4 [
  x1, x6] (by decide +kernel)
  have f7 : 1 ≤ 1 * wert m y7 + (wert m x1 + (wert m x8 + (0))) :=
    reihen pf 1 r7 [
  x1, x8] (by decide +kernel)
  have f8 : 2 ≤ 1 * wert m y8 + (wert m x2 + (0)) :=
    reihen pf 1 r8 [
  x2] (by decide +kernel)
  have f9 : 4 ≤ 4 * wert m y9 + (wert m x0 + (wert m x1 + (wert m x2 + (wert m x9 + (0))))) :=
    reihen pf 4 r9 [
  x0, x1, x2, x9] (by decide +kernel)
  have f11 : 4 ≤ 4 * wert m y11 + (wert m x3 + (wert m x4 + (wert m x6 + (wert m x8 + (0))))) :=
    reihen pf 4 r11 [
  x3, x4, x6, x8] (by decide +kernel)
  have f12 : 4 ≤ 2 * wert m y12 + (wert m x4 + (wert m x7 + (0))) :=
    reihen pf 2 r12 [
  x4, x7] (by decide +kernel)
  have f13 : 4 ≤ 4 * wert m y13 + (wert m x5 + (wert m x6 + (wert m x7 + (wert m x9 + (0))))) :=
    reihen pf 4 r13 [
  x5, x6, x7, x9] (by decide +kernel)
  have f14 : 2 ≤ 2 * wert m y14 + (wert m x8 + (wert m x9 + (0))) :=
    reihen pf 2 r14 [
  x8, x9] (by decide +kernel)
  have a3_846 : wert m x1 + (wert m x2 + (wert m x3 + (wert m x6 + (wert m x8 + (wert m x9 + (wert m y3 + (wert m y12 + (wert m z0 + (wert m z1 + (0)))))))))) ≤ u :=
    breite wu [
  x1, x2, x3, x6, x8, x9, y3, y12, z0, z1] (by decide +kernel)
  have a3_1022 : wert m x1 + (wert m x2 + (wert m x3 + (wert m x4 + (wert m x5 + (wert m x6 + (wert m x7 + (wert m x8 + (wert m x9 + (wert m z0 + (wert m z1 + (0))))))))))) ≤ u :=
    breite wu [
  x1, x2, x3, x4, x5, x6, x7, x8, x9, z0, z1] (by decide +kernel)
  have a4_0 : wert m y0 + (wert m y1 + (wert m y2 + (wert m y3 + (wert m y4 + (wert m y5 + (wert m y6 + (wert m y7 + (wert m y8 + (wert m y9 + (wert m y10 + (wert m y11 + (wert m y12 + (wert m y13 + (wert m y14 + (wert m z0 + (wert m z1 + (wert m z2 + (0)))))))))))))))))) ≤ v :=
    breite wv [
  y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, z0, z1, z2] (by decide +kernel)
  have d0 : 2 ≤ 1 * wert m z0 + 0 :=
    reihen pf 1 t0 [] (by decide +kernel)
  have d1 : 1 ≤ 1 * wert m z1 + 0 :=
    reihen pf 1 t1 [] (by decide +kernel)
  have d2 : 1 ≤ 1 * wert m z2 + 0 :=
    reihen pf 1 t2 [] (by decide +kernel)
  exact zahlen cx0 f1 f3 f4 f7 f8 f9 f11 f12 f13 f14 a3_846 a3_1022 a4_0 d0 d1 d2 wu.1 wv.1

end ZL.Acht.Mehr.G3.F2048
