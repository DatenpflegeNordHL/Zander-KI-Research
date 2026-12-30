/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLMehrStark
import ExplicitBound.ZLM3D
import ExplicitBound.ZLM3F1280R

namespace ZL.Acht.Mehr.G3.F1280
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private def x1 : List X := [
  {0,3,4,6}, {0,3,5,6}]

private def x2 : List X := [
  {0,4,5,6}]

private def x3 : List X := [
  {1,2,3,6}]

private def x4 : List X := [
  {1,3,4,6}, {2,3,5,6}]

private def x5 : List X := [
  {3,4,5,6}]

private def y0 : List X := [
  {0,1,3,4,5,6}, {0,2,3,4,5,6}]

private def y1 : List X := [
  {0,1,3,4,6,7}, {0,2,3,5,6,7}]

private def y2 : List X := [
  {0,1,3,5,6,7}, {0,2,3,4,6,7}]

private def y3 : List X := [
  {0,1,4,5,6,7}, {0,2,4,5,6,7}]

private def y4 : List X := [
  {0,3,4,5,6,7}]

private def y5 : List X := [
  {1,2,3,4,5,6}]

private def y6 : List X := [
  {1,2,3,4,6,7}, {1,2,3,5,6,7}]

private def y7 : List X := [
  {1,3,4,5,6,7}, {2,3,4,5,6,7}]

private def z0 : List X := [
  {0,1,2,3,4,7}, {0,1,2,3,5,7}]

private def z1 : List X := [
  {0,1,2,4,5,7}]

private def z2 : List X := [
  {0,1,3,4,5,7}, {0,2,3,4,5,7}]

private def z3 : List X := [
  {1,2,3,4,5,7}]

private def z4 : List X := [
  {1,2,4,5,6,7}]

private def r2 : Reihe := [
  ({0,1,3,5,6,7},[
  {0,3,5,6}]),
  ({0,2,3,4,6,7},[
  {0,3,4,6}])]

private def r3 : Reihe := [
  ({0,1,4,5,6,7},[
  {0,4,5,6}]),
  ({0,2,4,5,6,7},[
  {0,4,5,6}])]

private def r6 : Reihe := [
  ({1,2,3,4,6,7},[
  {1,2,3,6}, {1,3,4,6}]),
  ({1,2,3,5,6,7},[
  {1,2,3,6}, {2,3,5,6}])]

private def r7 : Reihe := [
  ({1,3,4,5,6,7},[
  {1,3,4,6}, {3,4,5,6}]),
  ({2,3,4,5,6,7},[
  {2,3,5,6}, {3,4,5,6}])]

private def t0 : Reihe := [
  ({0,1,2,3,4,7},[
  ]),
  ({0,1,2,3,5,7},[
  ])]

private def t1 : Reihe := [
  ({0,1,2,4,5,7},[
  ])]

private def t2 : Reihe := [
  ({0,1,3,4,5,7},[
  ]),
  ({0,2,3,4,5,7},[
  ])]

private def t3 : Reihe := [
  ({1,2,3,4,5,7},[
  ])]

private def t4 : Reihe := [
  ({1,2,4,5,6,7},[
  ])]

theorem stark : Stark e6 6 ({{1,5},{2,4}} : G) := by
  intro m u v _ pf wu wv
  have f2 : 2 ≤ 1 * wert m y2 + (wert m x1 + (0)) :=
    reihen pf 1 r2 [
  x1] (by decide +kernel)
  have f3 : 2 ≤ 1 * wert m y3 + (wert m x2 + (wert m x2 + (0))) :=
    reihen pf 1 r3 [
  x2, x2] (by decide +kernel)
  have f6 : 4 ≤ 2 * wert m y6 + (wert m x3 + (wert m x3 + (wert m x4 + (0)))) :=
    reihen pf 2 r6 [
  x3, x3, x4] (by decide +kernel)
  have f7 : 4 ≤ 2 * wert m y7 + (wert m x4 + (wert m x5 + (wert m x5 + (0)))) :=
    reihen pf 2 r7 [
  x4, x5, x5] (by decide +kernel)
  have a3_62 : wert m x1 + (wert m x2 + (wert m x3 + (wert m x4 + (wert m x5 + (wert m z0 + (wert m z1 + (wert m z2 + (wert m z3 + (wert m z4 + (0)))))))))) ≤ u :=
    breite wu [
  x1, x2, x3, x4, x5, z0, z1, z2, z3, z4] (by decide +kernel)
  have a4_0 : wert m y0 + (wert m y1 + (wert m y2 + (wert m y3 + (wert m y4 + (wert m y5 + (wert m y6 + (wert m y7 + (wert m z0 + (wert m z1 + (wert m z2 + (wert m z3 + (wert m z4 + (0))))))))))))) ≤ v :=
    breite wv [
  y0, y1, y2, y3, y4, y5, y6, y7, z0, z1, z2, z3, z4] (by decide +kernel)
  have d0 : 2 ≤ 1 * wert m z0 + 0 :=
    reihen pf 1 t0 [] (by decide +kernel)
  have d1 : 1 ≤ 1 * wert m z1 + 0 :=
    reihen pf 1 t1 [] (by decide +kernel)
  have d2 : 2 ≤ 1 * wert m z2 + 0 :=
    reihen pf 1 t2 [] (by decide +kernel)
  have d3 : 1 ≤ 1 * wert m z3 + 0 :=
    reihen pf 1 t3 [] (by decide +kernel)
  have d4 : 1 ≤ 1 * wert m z4 + 0 :=
    reihen pf 1 t4 [] (by decide +kernel)
  exact zahlen f2 f3 f6 f7 a3_62 a4_0 d0 d1 d2 d3 d4 wu.1 wv.1

end ZL.Acht.Mehr.G3.F1280
