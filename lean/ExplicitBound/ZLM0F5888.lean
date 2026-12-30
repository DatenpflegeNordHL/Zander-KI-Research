/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLMehrStark
import ExplicitBound.ZLM0D
import ExplicitBound.ZLM0F5888R

namespace ZL.Acht.Mehr.G0.F5888
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private def x0 : List X := [
  {0,1,2,6}, {0,1,3,6}, {0,1,4,6}, {0,2,5,6}, {0,3,5,6},
  {0,4,5,6}]

private def y0 : List X := [
  {0,1,2,3,4,6}, {0,2,3,4,5,6}]

private def y1 : List X := [
  {0,1,2,3,5,6}, {0,1,2,4,5,6}, {0,1,3,4,5,6}]

private def y2 : List X := [
  {0,1,2,3,6,7}, {0,1,2,4,6,7}, {0,1,3,4,6,7}, {0,2,3,5,6,7}, {0,2,4,5,6,7},
  {0,3,4,5,6,7}]

private def y3 : List X := [
  {0,1,2,5,6,7}, {0,1,3,5,6,7}, {0,1,4,5,6,7}]

private def z0 : List X := [
  {0,1,2,3,4,7}, {0,2,3,4,5,7}]

private def z1 : List X := [
  {0,1,2,3,5,7}, {0,1,2,4,5,7}, {0,1,3,4,5,7}]

private def z2 : List X := [
  {0,2,3,4,6,7}]

private def z3 : List X := [
  {1,2,3,4,5,7}]

private def z4 : List X := [
  {1,2,3,4,6,7}, {2,3,4,5,6,7}]

private def z5 : List X := [
  {1,2,3,5,6,7}, {1,2,4,5,6,7}, {1,3,4,5,6,7}]

private def r2 : Reihe := [
  ({0,1,2,3,6,7},[
  {0,1,2,6}, {0,1,3,6}]),
  ({0,1,2,4,6,7},[
  {0,1,2,6}, {0,1,4,6}]),
  ({0,1,3,4,6,7},[
  {0,1,3,6}, {0,1,4,6}]),
  ({0,2,3,5,6,7},[
  {0,2,5,6}, {0,3,5,6}]),
  ({0,2,4,5,6,7},[
  {0,2,5,6}, {0,4,5,6}]),
  ({0,3,4,5,6,7},[
  {0,3,5,6}, {0,4,5,6}])]

private def t0 : Reihe := [
  ({0,1,2,3,4,7},[
  ]),
  ({0,2,3,4,5,7},[
  ])]

private def t1 : Reihe := [
  ({0,1,2,3,5,7},[
  ]),
  ({0,1,2,4,5,7},[
  ]),
  ({0,1,3,4,5,7},[
  ])]

private def t2 : Reihe := [
  ({0,2,3,4,6,7},[
  ])]

private def t3 : Reihe := [
  ({1,2,3,4,5,7},[
  ])]

private def t4 : Reihe := [
  ({1,2,3,4,6,7},[
  ]),
  ({2,3,4,5,6,7},[
  ])]

private def t5 : Reihe := [
  ({1,2,3,5,6,7},[
  ]),
  ({1,2,4,5,6,7},[
  ]),
  ({1,3,4,5,6,7},[
  ])]

theorem stark : Stark e6 16 ({{1,5},{2,3},{2,4},{3,4}} : G) := by
  intro m u v _ pf wu wv
  have f2 : 12 ≤ 2 * wert m y2 + (wert m x0 + (wert m x0 + (0))) :=
    reihen pf 2 r2 [
  x0, x0] (by decide +kernel)
  have a3_1 : wert m x0 + (wert m z0 + (wert m z1 + (wert m z2 + (wert m z3 + (wert m z4 + (wert m z5 + (0))))))) ≤ u :=
    breite wu [
  x0, z0, z1, z2, z3, z4, z5] (by decide +kernel)
  have a4_0 : wert m y0 + (wert m y1 + (wert m y2 + (wert m y3 + (wert m z0 + (wert m z1 + (wert m z2 + (wert m z3 + (wert m z4 + (wert m z5 + (0)))))))))) ≤ v :=
    breite wv [
  y0, y1, y2, y3, z0, z1, z2, z3, z4, z5] (by decide +kernel)
  have d0 : 2 ≤ 1 * wert m z0 + 0 :=
    reihen pf 1 t0 [] (by decide +kernel)
  have d1 : 3 ≤ 1 * wert m z1 + 0 :=
    reihen pf 1 t1 [] (by decide +kernel)
  have d2 : 1 ≤ 1 * wert m z2 + 0 :=
    reihen pf 1 t2 [] (by decide +kernel)
  have d3 : 1 ≤ 1 * wert m z3 + 0 :=
    reihen pf 1 t3 [] (by decide +kernel)
  have d4 : 2 ≤ 1 * wert m z4 + 0 :=
    reihen pf 1 t4 [] (by decide +kernel)
  have d5 : 3 ≤ 1 * wert m z5 + 0 :=
    reihen pf 1 t5 [] (by decide +kernel)
  exact zahlen f2 a3_1 a4_0 d0 d1 d2 d3 d4 d5 wu.1 wv.1

end ZL.Acht.Mehr.G0.F5888
