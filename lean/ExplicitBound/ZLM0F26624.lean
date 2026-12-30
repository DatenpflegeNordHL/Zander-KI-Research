/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLMehrStark
import ExplicitBound.ZLM0D
import ExplicitBound.ZLM0F26624R

namespace ZL.Acht.Mehr.G0.F26624
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private def x0 : List X := [
  {0,1,2,3}, {0,1,2,4}, {0,1,3,4}]

private def x1 : List X := [
  {0,1,2,6}, {0,1,3,6}, {0,1,4,6}]

private def x2 : List X := [
  {0,1,5,6}]

private def x4 : List X := [
  {0,2,3,6}, {0,2,4,6}, {0,3,4,6}, {1,2,3,6}, {1,2,4,6},
  {1,3,4,6}]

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
  {0,2,3,4,5,6}, {1,2,3,4,5,6}]

private def y7 : List X := [
  {0,2,3,4,6,7}, {1,2,3,4,6,7}]

private def z0 : List X := [
  {0,1,2,3,5,7}, {0,1,2,4,5,7}, {0,1,3,4,5,7}]

private def z1 : List X := [
  {0,2,3,4,5,7}, {1,2,3,4,5,7}]

private def z2 : List X := [
  {0,2,3,5,6,7}, {0,2,4,5,6,7}, {0,3,4,5,6,7}, {1,2,3,5,6,7}, {1,2,4,5,6,7},
  {1,3,4,5,6,7}]

private def z3 : List X := [
  {2,3,4,5,6,7}]

private def r4 : Reihe := [
  ({0,1,2,3,6,7},[
  {0,1,2,3}, {0,1,2,6}, {0,1,3,6}, {0,2,3,6}, {1,2,3,6}]),
  ({0,1,2,4,6,7},[
  {0,1,2,4}, {0,1,2,6}, {0,1,4,6}, {0,2,4,6}, {1,2,4,6}]),
  ({0,1,3,4,6,7},[
  {0,1,3,4}, {0,1,3,6}, {0,1,4,6}, {0,3,4,6}, {1,3,4,6}])]

private def r5 : Reihe := [
  ({0,1,2,5,6,7},[
  {0,1,2,6}, {0,1,5,6}]),
  ({0,1,3,5,6,7},[
  {0,1,3,6}, {0,1,5,6}]),
  ({0,1,4,5,6,7},[
  {0,1,4,6}, {0,1,5,6}])]

private def t0 : Reihe := [
  ({0,1,2,3,5,7},[
  ]),
  ({0,1,2,4,5,7},[
  ]),
  ({0,1,3,4,5,7},[
  ])]

private def t1 : Reihe := [
  ({0,2,3,4,5,7},[
  ]),
  ({1,2,3,4,5,7},[
  ])]

private def t2 : Reihe := [
  ({0,2,3,5,6,7},[
  ]),
  ({0,2,4,5,6,7},[
  ]),
  ({0,3,4,5,6,7},[
  ]),
  ({1,2,3,5,6,7},[
  ]),
  ({1,2,4,5,6,7},[
  ]),
  ({1,3,4,5,6,7},[
  ])]

private def t3 : Reihe := [
  ({2,3,4,5,6,7},[
  ])]

theorem stark : Stark e6 16 ({{2,5},{3,5},{4,5}} : G) := by
  intro m u v cap pf wu wv
  have cx0 : wert m x0 ≤ 3 :=
    deckel cap x0
  have cx2 : wert m x2 ≤ 1 :=
    deckel cap x2
  have cx4 : wert m x4 ≤ 6 :=
    deckel cap x4
  have f4 : 12 ≤ 4 * wert m y4 + (wert m x0 + (wert m x1 + (wert m x1 + (wert m x4 + (0))))) :=
    reihen pf 4 r4 [
  x0, x1, x1, x4] (by decide +kernel)
  have f5 : 6 ≤ 2 * wert m y5 + (wert m x1 + (wert m x2 + (wert m x2 + (wert m x2 + (0))))) :=
    reihen pf 2 r5 [
  x1, x2, x2, x2] (by decide +kernel)
  have a3_6 : wert m x1 + (wert m x2 + (wert m y0 + (wert m y2 + (wert m y6 + (wert m y7 + (wert m z0 + (wert m z1 + (wert m z2 + (wert m z3 + (0)))))))))) ≤ u :=
    breite wu [
  x1, x2, y0, y2, y6, y7, z0, z1, z2, z3] (by decide +kernel)
  have a4_0 : wert m y0 + (wert m y1 + (wert m y2 + (wert m y3 + (wert m y4 + (wert m y5 + (wert m y6 + (wert m y7 + (wert m z0 + (wert m z1 + (wert m z2 + (wert m z3 + (0)))))))))))) ≤ v :=
    breite wv [
  y0, y1, y2, y3, y4, y5, y6, y7, z0, z1, z2, z3] (by decide +kernel)
  have d0 : 3 ≤ 1 * wert m z0 + 0 :=
    reihen pf 1 t0 [] (by decide +kernel)
  have d1 : 2 ≤ 1 * wert m z1 + 0 :=
    reihen pf 1 t1 [] (by decide +kernel)
  have d2 : 6 ≤ 1 * wert m z2 + 0 :=
    reihen pf 1 t2 [] (by decide +kernel)
  have d3 : 1 ≤ 1 * wert m z3 + 0 :=
    reihen pf 1 t3 [] (by decide +kernel)
  exact zahlen cx0 cx2 cx4 f4 f5 a3_6 a4_0 d0 d1 d2 d3 wu.1 wv.1

end ZL.Acht.Mehr.G0.F26624
