/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLMehrStark
import ExplicitBound.ZLM0D
import ExplicitBound.ZLM0F656R

namespace ZL.Acht.Mehr.G0.F656
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private def x0 : List X := [
  {0,1,2,6}, {0,1,3,6}, {0,2,4,6}, {0,3,4,6}, {1,2,5,6},
  {1,3,5,6}, {2,4,5,6}, {3,4,5,6}]

private def y0 : List X := [
  {0,1,2,3,4,6}, {0,1,2,3,5,6}, {0,1,2,4,5,6}, {0,1,3,4,5,6}, {0,2,3,4,5,6},
  {1,2,3,4,5,6}]

private def y1 : List X := [
  {0,1,2,3,6,7}, {0,1,2,4,6,7}, {0,1,2,5,6,7}, {0,1,3,4,6,7}, {0,1,3,5,6,7},
  {0,2,3,4,6,7}, {0,2,4,5,6,7}, {0,3,4,5,6,7}, {1,2,3,5,6,7}, {1,2,4,5,6,7},
  {1,3,4,5,6,7}, {2,3,4,5,6,7}]

private def z0 : List X := [
  {0,1,2,3,4,7}, {0,1,2,3,5,7}, {0,1,2,4,5,7}, {0,1,3,4,5,7}, {0,2,3,4,5,7},
  {1,2,3,4,5,7}]

private def z1 : List X := [
  {0,1,4,5,6,7}, {0,2,3,5,6,7}, {1,2,3,4,6,7}]

private def r1 : Reihe := [
  ({0,1,2,3,6,7},[
  {0,1,2,6}, {0,1,3,6}]),
  ({0,1,2,4,6,7},[
  {0,1,2,6}, {0,2,4,6}]),
  ({0,1,2,5,6,7},[
  {0,1,2,6}, {1,2,5,6}]),
  ({0,1,3,4,6,7},[
  {0,1,3,6}, {0,3,4,6}]),
  ({0,1,3,5,6,7},[
  {0,1,3,6}, {1,3,5,6}]),
  ({0,2,3,4,6,7},[
  {0,2,4,6}, {0,3,4,6}]),
  ({0,2,4,5,6,7},[
  {0,2,4,6}, {2,4,5,6}]),
  ({0,3,4,5,6,7},[
  {0,3,4,6}, {3,4,5,6}]),
  ({1,2,3,5,6,7},[
  {1,2,5,6}, {1,3,5,6}]),
  ({1,2,4,5,6,7},[
  {1,2,5,6}, {2,4,5,6}]),
  ({1,3,4,5,6,7},[
  {1,3,5,6}, {3,4,5,6}]),
  ({2,3,4,5,6,7},[
  {2,4,5,6}, {3,4,5,6}])]

private def t0 : Reihe := [
  ({0,1,2,3,4,7},[
  ]),
  ({0,1,2,3,5,7},[
  ]),
  ({0,1,2,4,5,7},[
  ]),
  ({0,1,3,4,5,7},[
  ]),
  ({0,2,3,4,5,7},[
  ]),
  ({1,2,3,4,5,7},[
  ])]

private def t1 : Reihe := [
  ({0,1,4,5,6,7},[
  ]),
  ({0,2,3,5,6,7},[
  ]),
  ({1,2,3,4,6,7},[
  ])]

theorem stark : Stark e6 16 ({{0,5},{1,4},{2,3}} : G) := by
  intro m u v _ pf wu wv
  have f1 : 24 ≤ 2 * wert m y1 + (wert m x0 + (wert m x0 + (wert m x0 + (0)))) :=
    reihen pf 2 r1 [
  x0, x0, x0] (by decide +kernel)
  have a3_1 : wert m x0 + (wert m z0 + (wert m z1 + (0))) ≤ u :=
    breite wu [
  x0, z0, z1] (by decide +kernel)
  have a4_0 : wert m y0 + (wert m y1 + (wert m z0 + (wert m z1 + (0)))) ≤ v :=
    breite wv [
  y0, y1, z0, z1] (by decide +kernel)
  have d0 : 6 ≤ 1 * wert m z0 + 0 :=
    reihen pf 1 t0 [] (by decide +kernel)
  have d1 : 3 ≤ 1 * wert m z1 + 0 :=
    reihen pf 1 t1 [] (by decide +kernel)
  exact zahlen f1 a3_1 a4_0 d0 d1 wu.1 wv.1

end ZL.Acht.Mehr.G0.F656
