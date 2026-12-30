/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLMehrStark
import ExplicitBound.ZLM3D
import ExplicitBound.ZLM3F16R

namespace ZL.Acht.Mehr.G3.F16
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private def x0 : List X := [
  {0,3,4,6}]

private def x1 : List X := [
  {1,2,3,4}]

private def x2 : List X := [
  {1,2,3,5}, {1,2,4,5}]

private def x3 : List X := [
  {1,2,3,6}, {1,2,4,6}]

private def x4 : List X := [
  {1,2,5,6}]

private def x5 : List X := [
  {1,3,4,5}, {2,3,4,5}]

private def x6 : List X := [
  {1,3,4,6}, {2,3,4,6}]

private def x7 : List X := [
  {1,3,5,6}, {1,4,5,6}, {2,3,5,6}, {2,4,5,6}]

private def x8 : List X := [
  {3,4,5,6}]

private def y0 : List X := [
  {0,1,2,3,4,5}]

private def y1 : List X := [
  {0,1,2,3,4,6}]

private def y2 : List X := [
  {0,1,2,3,4,7}]

private def y3 : List X := [
  {0,1,2,3,5,6}, {0,1,2,4,5,6}]

private def y4 : List X := [
  {0,1,2,5,6,7}]

private def y5 : List X := [
  {0,1,3,4,5,6}, {0,2,3,4,5,6}]

private def y6 : List X := [
  {0,1,3,4,6,7}, {0,2,3,4,6,7}]

private def y7 : List X := [
  {0,1,3,5,6,7}, {0,1,4,5,6,7}, {0,2,3,5,6,7}, {0,2,4,5,6,7}]

private def y8 : List X := [
  {0,3,4,5,6,7}]

private def y9 : List X := [
  {1,2,3,4,5,6}]

private def y10 : List X := [
  {1,2,3,4,5,7}]

private def y11 : List X := [
  {1,2,3,4,6,7}]

private def y12 : List X := [
  {1,2,3,5,6,7}, {1,2,4,5,6,7}]

private def y13 : List X := [
  {1,3,4,5,6,7}, {2,3,4,5,6,7}]

private def z0 : List X := [
  {0,1,2,3,5,7}, {0,1,2,4,5,7}]

private def z1 : List X := [
  {0,1,3,4,5,7}, {0,2,3,4,5,7}]

private def r2 : Reihe := [
  ({0,1,2,3,4,7},[
  {1,2,3,4}])]

private def r4 : Reihe := [
  ({0,1,2,5,6,7},[
  {1,2,5,6}])]

private def r6 : Reihe := [
  ({0,1,3,4,6,7},[
  {0,3,4,6}, {1,3,4,6}]),
  ({0,2,3,4,6,7},[
  {0,3,4,6}, {2,3,4,6}])]

private def r7 : Reihe := [
  ({0,1,3,5,6,7},[
  {1,3,5,6}]),
  ({0,1,4,5,6,7},[
  {1,4,5,6}]),
  ({0,2,3,5,6,7},[
  {2,3,5,6}]),
  ({0,2,4,5,6,7},[
  {2,4,5,6}])]

private def r8 : Reihe := [
  ({0,3,4,5,6,7},[
  {0,3,4,6}, {3,4,5,6}])]

private def r10 : Reihe := [
  ({1,2,3,4,5,7},[
  {1,2,3,4}, {1,2,3,5}, {1,2,4,5}, {1,3,4,5}, {2,3,4,5}])]

private def r11 : Reihe := [
  ({1,2,3,4,6,7},[
  {1,2,3,4}, {1,2,3,6}, {1,2,4,6}, {1,3,4,6}, {2,3,4,6}])]

private def r12 : Reihe := [
  ({1,2,3,5,6,7},[
  {1,2,3,5}, {1,2,3,6}, {1,2,5,6}, {1,3,5,6}, {2,3,5,6}]),
  ({1,2,4,5,6,7},[
  {1,2,4,5}, {1,2,4,6}, {1,2,5,6}, {1,4,5,6}, {2,4,5,6}])]

private def r13 : Reihe := [
  ({1,3,4,5,6,7},[
  {1,3,4,5}, {1,3,4,6}, {1,3,5,6}, {1,4,5,6}, {3,4,5,6}]),
  ({2,3,4,5,6,7},[
  {2,3,4,5}, {2,3,4,6}, {2,3,5,6}, {2,4,5,6}, {3,4,5,6}])]

private def t0 : Reihe := [
  ({0,1,2,3,5,7},[
  ]),
  ({0,1,2,4,5,7},[
  ])]

private def t1 : Reihe := [
  ({0,1,3,4,5,7},[
  ]),
  ({0,2,3,4,5,7},[
  ])]

theorem stark : Stark e6 6 ({{0,5}} : G) := by
  intro m u v cap pf wu wv
  have cx5 : wert m x5 ≤ 2 :=
    deckel cap x5
  have f2 : 1 ≤ 1 * wert m y2 + (wert m x1 + (0)) :=
    reihen pf 1 r2 [
  x1] (by decide +kernel)
  have f4 : 1 ≤ 1 * wert m y4 + (wert m x4 + (0)) :=
    reihen pf 1 r4 [
  x4] (by decide +kernel)
  have f6 : 2 ≤ 1 * wert m y6 + (wert m x0 + (wert m x0 + (wert m x6 + (0)))) :=
    reihen pf 1 r6 [
  x0, x0, x6] (by decide +kernel)
  have f7 : 4 ≤ 1 * wert m y7 + (wert m x7 + (0)) :=
    reihen pf 1 r7 [
  x7] (by decide +kernel)
  have f8 : 2 ≤ 2 * wert m y8 + (wert m x0 + (wert m x8 + (0))) :=
    reihen pf 2 r8 [
  x0, x8] (by decide +kernel)
  have f10 : 5 ≤ 5 * wert m y10 + (wert m x1 + (wert m x2 + (wert m x5 + (0)))) :=
    reihen pf 5 r10 [
  x1, x2, x5] (by decide +kernel)
  have f11 : 4 ≤ 4 * wert m y11 + (wert m x1 + (wert m x3 + (wert m x6 + (0)))) :=
    reihen pf 4 r11 [
  x1, x3, x6] (by decide +kernel)
  have f12 : 8 ≤ 4 * wert m y12 + (wert m x2 + (wert m x3 + (wert m x4 + (wert m x4 + (wert m x7 + (0)))))) :=
    reihen pf 4 r12 [
  x2, x3, x4, x4, x7] (by decide +kernel)
  have f13 : 8 ≤ 4 * wert m y13 + (wert m x5 + (wert m x6 + (wert m x7 + (wert m x8 + (wert m x8 + (0)))))) :=
    reihen pf 4 r13 [
  x5, x6, x7, x8, x8] (by decide +kernel)
  have a3_401 : wert m x0 + (wert m x4 + (wert m x7 + (wert m x8 + (wert m y0 + (wert m y2 + (wert m y10 + (wert m y11 + (wert m z0 + (wert m z1 + (0)))))))))) ≤ u :=
    breite wu [
  x0, x4, x7, x8, y0, y2, y10, y11, z0, z1] (by decide +kernel)
  have a3_479 : wert m x0 + (wert m x1 + (wert m x2 + (wert m x3 + (wert m x4 + (wert m x6 + (wert m x7 + (wert m x8 + (wert m z1 + (0))))))))) ≤ u :=
    breite wu [
  x0, x1, x2, x3, x4, x6, x7, x8, z1] (by decide +kernel)
  have a3_507 : wert m x0 + (wert m x1 + (wert m x3 + (wert m x4 + (wert m x5 + (wert m x6 + (wert m x7 + (wert m x8 + (wert m z0 + (0))))))))) ≤ u :=
    breite wu [
  x0, x1, x3, x4, x5, x6, x7, x8, z0] (by decide +kernel)
  have a4_0 : wert m y0 + (wert m y1 + (wert m y2 + (wert m y3 + (wert m y4 + (wert m y5 + (wert m y6 + (wert m y7 + (wert m y8 + (wert m y9 + (wert m y10 + (wert m y11 + (wert m y12 + (wert m y13 + (wert m z0 + (wert m z1 + (0)))))))))))))))) ≤ v :=
    breite wv [
  y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, z0, z1] (by decide +kernel)
  have a4_2 : wert m x1 + (wert m y3 + (wert m y4 + (wert m y5 + (wert m y6 + (wert m y7 + (wert m y8 + (wert m y12 + (wert m y13 + (wert m z0 + (wert m z1 + (0))))))))))) ≤ v :=
    breite wv [
  x1, y3, y4, y5, y6, y7, y8, y12, y13, z0, z1] (by decide +kernel)
  have d0 : 2 ≤ 1 * wert m z0 + 0 :=
    reihen pf 1 t0 [] (by decide +kernel)
  have d1 : 2 ≤ 1 * wert m z1 + 0 :=
    reihen pf 1 t1 [] (by decide +kernel)
  exact zahlen cx5 f2 f4 f6 f7 f8 f10 f11 f12 f13 a3_401 a3_479 a3_507 a4_0 a4_2 d0 d1 wu.1 wv.1

end ZL.Acht.Mehr.G3.F16
