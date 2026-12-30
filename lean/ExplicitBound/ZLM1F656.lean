/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLMehrStark
import ExplicitBound.ZLM1D
import ExplicitBound.ZLM1F656R

namespace ZL.Acht.Mehr.G1.F656
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private def x0 : List X := [
  {0,2,4,6}, {0,3,4,6}, {1,2,5,6}, {1,3,5,6}]

private def x1 : List X := [
  {2,4,5,6}, {3,4,5,6}]

private def y0 : List X := [
  {0,1,2,4,6,7}, {0,1,2,5,6,7}, {0,1,3,4,6,7}, {0,1,3,5,6,7}]

private def y1 : List X := [
  {0,2,3,4,5,6}, {1,2,3,4,5,6}]

private def y2 : List X := [
  {0,2,3,4,6,7}, {1,2,3,5,6,7}]

private def y3 : List X := [
  {0,2,4,5,6,7}, {0,3,4,5,6,7}, {1,2,4,5,6,7}, {1,3,4,5,6,7}]

private def y4 : List X := [
  {2,3,4,5,6,7}]

private def z0 : List X := [
  {0,1,2,3,4,7}, {0,1,2,3,5,7}]

private def z1 : List X := [
  {0,1,2,4,5,7}, {0,1,3,4,5,7}]

private def z2 : List X := [
  {0,1,4,5,6,7}]

private def z3 : List X := [
  {0,2,3,4,5,7}, {1,2,3,4,5,7}]

private def z4 : List X := [
  {0,2,3,5,6,7}, {1,2,3,4,6,7}]

private def r0 : Reihe := [
  ({0,1,2,4,6,7},[
  {0,2,4,6}]),
  ({0,1,2,5,6,7},[
  {1,2,5,6}]),
  ({0,1,3,4,6,7},[
  {0,3,4,6}]),
  ({0,1,3,5,6,7},[
  {1,3,5,6}])]

private def r3 : Reihe := [
  ({0,2,4,5,6,7},[
  {0,2,4,6}, {2,4,5,6}]),
  ({0,3,4,5,6,7},[
  {0,3,4,6}, {3,4,5,6}]),
  ({1,2,4,5,6,7},[
  {1,2,5,6}, {2,4,5,6}]),
  ({1,3,4,5,6,7},[
  {1,3,5,6}, {3,4,5,6}])]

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
  ({0,2,3,4,5,7},[
  ]),
  ({1,2,3,4,5,7},[
  ])]

private def t4 : Reihe := [
  ({0,2,3,5,6,7},[
  ]),
  ({1,2,3,4,6,7},[
  ])]

theorem stark : Stark e6 11 ({{0,5},{1,4},{2,3}} : G) := by
  intro m u v _ pf wu wv
  have f0 : 4 ≤ 1 * wert m y0 + (wert m x0 + (0)) :=
    reihen pf 1 r0 [
  x0] (by decide +kernel)
  have f3 : 8 ≤ 2 * wert m y3 + (wert m x0 + (wert m x1 + (wert m x1 + (0)))) :=
    reihen pf 2 r3 [
  x0, x1, x1] (by decide +kernel)
  have a3_3 : wert m x0 + (wert m x1 + (wert m z0 + (wert m z1 + (wert m z2 + (wert m z3 + (wert m z4 + (0))))))) ≤ u :=
    breite wu [
  x0, x1, z0, z1, z2, z3, z4] (by decide +kernel)
  have a4_0 : wert m y0 + (wert m y1 + (wert m y2 + (wert m y3 + (wert m y4 + (wert m z0 + (wert m z1 + (wert m z2 + (wert m z3 + (wert m z4 + (0)))))))))) ≤ v :=
    breite wv [
  y0, y1, y2, y3, y4, z0, z1, z2, z3, z4] (by decide +kernel)
  have d0 : 2 ≤ 1 * wert m z0 + 0 :=
    reihen pf 1 t0 [] (by decide +kernel)
  have d1 : 2 ≤ 1 * wert m z1 + 0 :=
    reihen pf 1 t1 [] (by decide +kernel)
  have d2 : 1 ≤ 1 * wert m z2 + 0 :=
    reihen pf 1 t2 [] (by decide +kernel)
  have d3 : 2 ≤ 1 * wert m z3 + 0 :=
    reihen pf 1 t3 [] (by decide +kernel)
  have d4 : 2 ≤ 1 * wert m z4 + 0 :=
    reihen pf 1 t4 [] (by decide +kernel)
  exact zahlen f0 f3 a3_3 a4_0 d0 d1 d2 d3 d4 wu.1 wv.1

end ZL.Acht.Mehr.G1.F656
