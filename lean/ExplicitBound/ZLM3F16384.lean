/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLMehrStark
import ExplicitBound.ZLM3D
import ExplicitBound.ZLM3F16384R

namespace ZL.Acht.Mehr.G3.F16384
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private def x0 : List X := [
  {0,3,4,6}, {0,3,5,6}]

private def x1 : List X := [
  {1,2,3,4}, {1,2,3,5}]

private def x2 : List X := [
  {1,2,3,6}]

private def x3 : List X := [
  {1,2,4,6}, {1,2,5,6}]

private def x4 : List X := [
  {1,3,4,6}, {1,3,5,6}, {2,3,4,6}, {2,3,5,6}]

private def y0 : List X := [
  {0,1,2,3,4,6}, {0,1,2,3,5,6}]

private def y1 : List X := [
  {0,1,2,3,4,7}, {0,1,2,3,5,7}]

private def y2 : List X := [
  {0,1,3,4,6,7}, {0,1,3,5,6,7}, {0,2,3,4,6,7}, {0,2,3,5,6,7}]

private def y3 : List X := [
  {0,3,4,5,6,7}]

private def y4 : List X := [
  {1,2,3,4,5,6}]

private def y5 : List X := [
  {1,2,3,4,6,7}, {1,2,3,5,6,7}]

private def y6 : List X := [
  {1,2,4,5,6,7}]

private def y7 : List X := [
  {1,3,4,5,6,7}, {2,3,4,5,6,7}]

private def z0 : List X := [
  {0,1,2,4,5,7}]

private def z1 : List X := [
  {0,1,3,4,5,7}, {0,2,3,4,5,7}]

private def z2 : List X := [
  {1,2,3,4,5,7}]

private def r1 : Reihe := [
  ({0,1,2,3,4,7},[
  {1,2,3,4}]),
  ({0,1,2,3,5,7},[
  {1,2,3,5}])]

private def r2 : Reihe := [
  ({0,1,3,4,6,7},[
  {0,3,4,6}, {1,3,4,6}]),
  ({0,1,3,5,6,7},[
  {0,3,5,6}, {1,3,5,6}]),
  ({0,2,3,4,6,7},[
  {0,3,4,6}, {2,3,4,6}]),
  ({0,2,3,5,6,7},[
  {0,3,5,6}, {2,3,5,6}])]

private def r3 : Reihe := [
  ({0,3,4,5,6,7},[
  {0,3,4,6}, {0,3,5,6}])]

private def r4 : Reihe := [
  ({1,2,3,4,5,6},[
  {1,2,3,4}, {1,2,3,5}, {1,2,3,6}, {1,2,4,6}, {1,2,5,6}, {1,3,4,6}, {1,3,5,6}, {2,3,4,6}, {2,3,5,6}])]

private def r5 : Reihe := [
  ({1,2,3,4,6,7},[
  {1,2,3,4}, {1,2,3,6}, {1,2,4,6}, {1,3,4,6}, {2,3,4,6}]),
  ({1,2,3,5,6,7},[
  {1,2,3,5}, {1,2,3,6}, {1,2,5,6}, {1,3,5,6}, {2,3,5,6}])]

private def r6 : Reihe := [
  ({1,2,4,5,6,7},[
  {1,2,4,6}, {1,2,5,6}])]

private def r7 : Reihe := [
  ({1,3,4,5,6,7},[
  {1,3,4,6}, {1,3,5,6}]),
  ({2,3,4,5,6,7},[
  {2,3,4,6}, {2,3,5,6}])]

private def t0 : Reihe := [
  ({0,1,2,4,5,7},[
  ])]

private def t1 : Reihe := [
  ({0,1,3,4,5,7},[
  ]),
  ({0,2,3,4,5,7},[
  ])]

private def t2 : Reihe := [
  ({1,2,3,4,5,7},[
  ])]

theorem stark : Stark e6 6 ({{4,5}} : G) := by
  intro m u v _ pf wu wv
  have f1 : 2 ≤ 1 * wert m y1 + (wert m x1 + (0)) :=
    reihen pf 1 r1 [
  x1] (by decide +kernel)
  have f2 : 4 ≤ 1 * wert m y2 + (wert m x0 + (wert m x0 + (wert m x4 + (0)))) :=
    reihen pf 1 r2 [
  x0, x0, x4] (by decide +kernel)
  have f3 : 2 ≤ 2 * wert m y3 + (wert m x0 + (0)) :=
    reihen pf 2 r3 [
  x0] (by decide +kernel)
  have f4 : 5 ≤ 5 * wert m y4 + (wert m x1 + (wert m x2 + (wert m x3 + (wert m x4 + (0))))) :=
    reihen pf 5 r4 [
  x1, x2, x3, x4] (by decide +kernel)
  have f5 : 8 ≤ 4 * wert m y5 + (wert m x1 + (wert m x2 + (wert m x2 + (wert m x3 + (wert m x4 + (0)))))) :=
    reihen pf 4 r5 [
  x1, x2, x2, x3, x4] (by decide +kernel)
  have f6 : 2 ≤ 2 * wert m y6 + (wert m x3 + (0)) :=
    reihen pf 2 r6 [
  x3] (by decide +kernel)
  have f7 : 4 ≤ 2 * wert m y7 + (wert m x4 + (0)) :=
    reihen pf 2 r7 [
  x4] (by decide +kernel)
  have a3_23 : wert m x0 + (wert m x1 + (wert m x2 + (wert m x4 + (wert m y6 + (wert m z0 + (wert m z1 + (0))))))) ≤ u :=
    breite wu [
  x0, x1, x2, x4, y6, z0, z1] (by decide +kernel)
  have a3_31 : wert m x0 + (wert m x1 + (wert m x2 + (wert m x3 + (wert m x4 + (wert m z0 + (wert m z1 + (0))))))) ≤ u :=
    breite wu [
  x0, x1, x2, x3, x4, z0, z1] (by decide +kernel)
  have a4_0 : wert m y0 + (wert m y1 + (wert m y2 + (wert m y3 + (wert m y4 + (wert m y5 + (wert m y6 + (wert m y7 + (wert m z0 + (wert m z1 + (wert m z2 + (0))))))))))) ≤ v :=
    breite wv [
  y0, y1, y2, y3, y4, y5, y6, y7, z0, z1, z2] (by decide +kernel)
  have a4_2 : wert m x1 + (wert m y2 + (wert m y3 + (wert m y6 + (wert m y7 + (wert m z0 + (wert m z1 + (0))))))) ≤ v :=
    breite wv [
  x1, y2, y3, y6, y7, z0, z1] (by decide +kernel)
  have d0 : 1 ≤ 1 * wert m z0 + 0 :=
    reihen pf 1 t0 [] (by decide +kernel)
  have d1 : 2 ≤ 1 * wert m z1 + 0 :=
    reihen pf 1 t1 [] (by decide +kernel)
  have d2 : 1 ≤ 1 * wert m z2 + 0 :=
    reihen pf 1 t2 [] (by decide +kernel)
  exact zahlen f1 f2 f3 f4 f5 f6 f7 a3_23 a3_31 a4_0 a4_2 d0 d1 d2 wu.1 wv.1

end ZL.Acht.Mehr.G3.F16384
