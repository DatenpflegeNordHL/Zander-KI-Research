/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLMehrStark
import ExplicitBound.ZLM0D
import ExplicitBound.ZLM0F6400R

namespace ZL.Acht.Mehr.G0.F6400
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private def x2 : List X := [
  {0,1,3,6}, {0,1,4,6}, {0,2,3,6}, {0,2,4,6}]

private def x3 : List X := [
  {0,3,5,6}, {0,4,5,6}]

private def y0 : List X := [
  {0,1,2,3,4,6}]

private def y1 : List X := [
  {0,1,2,3,5,6}, {0,1,2,4,5,6}]

private def y2 : List X := [
  {0,1,2,3,6,7}, {0,1,2,4,6,7}]

private def y3 : List X := [
  {0,1,3,4,5,6}, {0,2,3,4,5,6}]

private def y4 : List X := [
  {0,1,3,4,6,7}, {0,2,3,4,6,7}]

private def y5 : List X := [
  {0,1,3,5,6,7}, {0,1,4,5,6,7}, {0,2,3,5,6,7}, {0,2,4,5,6,7}]

private def y6 : List X := [
  {0,3,4,5,6,7}]

private def y7 : List X := [
  {1,2,3,4,6,7}]

private def z0 : List X := [
  {0,1,2,3,4,7}]

private def z1 : List X := [
  {0,1,2,3,5,7}, {0,1,2,4,5,7}]

private def z2 : List X := [
  {0,1,2,5,6,7}]

private def z3 : List X := [
  {0,1,3,4,5,7}, {0,2,3,4,5,7}]

private def z4 : List X := [
  {1,2,3,4,5,7}]

private def z5 : List X := [
  {1,2,3,5,6,7}, {1,2,4,5,6,7}]

private def z6 : List X := [
  {1,3,4,5,6,7}, {2,3,4,5,6,7}]

private def r4 : Reihe := [
  ({0,1,3,4,6,7},[
  {0,1,3,6}, {0,1,4,6}]),
  ({0,2,3,4,6,7},[
  {0,2,3,6}, {0,2,4,6}])]

private def r5 : Reihe := [
  ({0,1,3,5,6,7},[
  {0,1,3,6}, {0,3,5,6}]),
  ({0,1,4,5,6,7},[
  {0,1,4,6}, {0,4,5,6}]),
  ({0,2,3,5,6,7},[
  {0,2,3,6}, {0,3,5,6}]),
  ({0,2,4,5,6,7},[
  {0,2,4,6}, {0,4,5,6}])]

private def t0 : Reihe := [
  ({0,1,2,3,4,7},[
  ])]

private def t1 : Reihe := [
  ({0,1,2,3,5,7},[
  ]),
  ({0,1,2,4,5,7},[
  ])]

private def t2 : Reihe := [
  ({0,1,2,5,6,7},[
  ])]

private def t3 : Reihe := [
  ({0,1,3,4,5,7},[
  ]),
  ({0,2,3,4,5,7},[
  ])]

private def t4 : Reihe := [
  ({1,2,3,4,5,7},[
  ])]

private def t5 : Reihe := [
  ({1,2,3,5,6,7},[
  ]),
  ({1,2,4,5,6,7},[
  ])]

private def t6 : Reihe := [
  ({1,3,4,5,6,7},[
  ]),
  ({2,3,4,5,6,7},[
  ])]

theorem stark : Stark e6 16 ({{1,5},{2,5},{3,4}} : G) := by
  intro m u v _ pf wu wv
  have f4 : 4 ≤ 2 * wert m y4 + (wert m x2 + (0)) :=
    reihen pf 2 r4 [
  x2] (by decide +kernel)
  have f5 : 8 ≤ 2 * wert m y5 + (wert m x2 + (wert m x3 + (wert m x3 + (0)))) :=
    reihen pf 2 r5 [
  x2, x3, x3] (by decide +kernel)
  have a3_12 : wert m x2 + (wert m x3 + (wert m y7 + (wert m z0 + (wert m z1 + (wert m z2 + (wert m z3 + (wert m z4 + (wert m z5 + (wert m z6 + (0)))))))))) ≤ u :=
    breite wu [
  x2, x3, y7, z0, z1, z2, z3, z4, z5, z6] (by decide +kernel)
  have a4_0 : wert m y0 + (wert m y1 + (wert m y2 + (wert m y3 + (wert m y4 + (wert m y5 + (wert m y6 + (wert m y7 + (wert m z0 + (wert m z1 + (wert m z2 + (wert m z3 + (wert m z4 + (wert m z5 + (wert m z6 + (0))))))))))))))) ≤ v :=
    breite wv [
  y0, y1, y2, y3, y4, y5, y6, y7, z0, z1, z2, z3, z4, z5, z6] (by decide +kernel)
  have d0 : 1 ≤ 1 * wert m z0 + 0 :=
    reihen pf 1 t0 [] (by decide +kernel)
  have d1 : 2 ≤ 1 * wert m z1 + 0 :=
    reihen pf 1 t1 [] (by decide +kernel)
  have d2 : 1 ≤ 1 * wert m z2 + 0 :=
    reihen pf 1 t2 [] (by decide +kernel)
  have d3 : 2 ≤ 1 * wert m z3 + 0 :=
    reihen pf 1 t3 [] (by decide +kernel)
  have d4 : 1 ≤ 1 * wert m z4 + 0 :=
    reihen pf 1 t4 [] (by decide +kernel)
  have d5 : 2 ≤ 1 * wert m z5 + 0 :=
    reihen pf 1 t5 [] (by decide +kernel)
  have d6 : 2 ≤ 1 * wert m z6 + 0 :=
    reihen pf 1 t6 [] (by decide +kernel)
  exact zahlen f4 f5 a3_12 a4_0 d0 d1 d2 d3 d4 d5 d6 wu.1 wv.1

end ZL.Acht.Mehr.G0.F6400
