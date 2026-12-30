/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLMehrStark
import ExplicitBound.ZLM3D
import ExplicitBound.ZLM3F32R

namespace ZL.Acht.Mehr.G3.F32
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private def x0 : List X := [
  {0,3,4,5}]

private def x1 : List X := [
  {0,3,4,6}, {0,3,5,6}, {0,4,5,6}]

private def x2 : List X := [
  {1,3,4,5}, {2,3,4,5}]

private def x3 : List X := [
  {1,3,4,6}, {1,3,5,6}, {1,4,5,6}, {2,3,4,6}, {2,3,5,6},
  {2,4,5,6}]

private def x4 : List X := [
  {3,4,5,6}]

private def y0 : List X := [
  {0,1,3,4,5,6}, {0,2,3,4,5,6}]

private def y1 : List X := [
  {0,1,3,4,5,7}, {0,2,3,4,5,7}]

private def y2 : List X := [
  {0,1,3,4,6,7}, {0,1,3,5,6,7}, {0,1,4,5,6,7}, {0,2,3,4,6,7}, {0,2,3,5,6,7},
  {0,2,4,5,6,7}]

private def y3 : List X := [
  {0,3,4,5,6,7}]

private def y4 : List X := [
  {1,2,3,4,5,6}]

private def y5 : List X := [
  {1,2,3,4,6,7}, {1,2,3,5,6,7}, {1,2,4,5,6,7}]

private def y6 : List X := [
  {1,3,4,5,6,7}, {2,3,4,5,6,7}]

private def z0 : List X := [
  {0,1,2,3,4,7}, {0,1,2,3,5,7}, {0,1,2,4,5,7}]

private def z1 : List X := [
  {1,2,3,4,5,7}]

private def r1 : Reihe := [
  ({0,1,3,4,5,7},[
  {0,3,4,5}, {1,3,4,5}]),
  ({0,2,3,4,5,7},[
  {0,3,4,5}, {2,3,4,5}])]

private def r2 : Reihe := [
  ({0,1,3,4,6,7},[
  {0,3,4,6}, {1,3,4,6}]),
  ({0,1,3,5,6,7},[
  {0,3,5,6}, {1,3,5,6}]),
  ({0,1,4,5,6,7},[
  {0,4,5,6}, {1,4,5,6}]),
  ({0,2,3,4,6,7},[
  {0,3,4,6}, {2,3,4,6}]),
  ({0,2,3,5,6,7},[
  {0,3,5,6}, {2,3,5,6}]),
  ({0,2,4,5,6,7},[
  {0,4,5,6}, {2,4,5,6}])]

private def r3 : Reihe := [
  ({0,3,4,5,6,7},[
  {0,3,4,5}, {0,3,4,6}, {0,3,5,6}, {0,4,5,6}, {3,4,5,6}])]

private def r5 : Reihe := [
  ({1,2,3,4,6,7},[
  {1,3,4,6}, {2,3,4,6}]),
  ({1,2,3,5,6,7},[
  {1,3,5,6}, {2,3,5,6}]),
  ({1,2,4,5,6,7},[
  {1,4,5,6}, {2,4,5,6}])]

private def r6 : Reihe := [
  ({1,3,4,5,6,7},[
  {1,3,4,5}, {1,3,4,6}, {1,3,5,6}, {1,4,5,6}, {3,4,5,6}]),
  ({2,3,4,5,6,7},[
  {2,3,4,5}, {2,3,4,6}, {2,3,5,6}, {2,4,5,6}, {3,4,5,6}])]

private def t0 : Reihe := [
  ({0,1,2,3,4,7},[
  ]),
  ({0,1,2,3,5,7},[
  ]),
  ({0,1,2,4,5,7},[
  ])]

private def t1 : Reihe := [
  ({1,2,3,4,5,7},[
  ])]

theorem stark : Stark e6 6 ({{1,2}} : G) := by
  intro m u v cap pf wu wv
  have cx0 : wert m x0 ≤ 1 :=
    deckel cap x0
  have cx3 : wert m x3 ≤ 6 :=
    deckel cap x3
  have f1 : 4 ≤ 2 * wert m y1 + (wert m x0 + (wert m x0 + (wert m x2 + (0)))) :=
    reihen pf 2 r1 [
  x0, x0, x2] (by decide +kernel)
  have f2 : 6 ≤ 1 * wert m y2 + (wert m x1 + (wert m x1 + (wert m x3 + (0)))) :=
    reihen pf 1 r2 [
  x1, x1, x3] (by decide +kernel)
  have f3 : 4 ≤ 4 * wert m y3 + (wert m x0 + (wert m x1 + (wert m x4 + (0)))) :=
    reihen pf 4 r3 [
  x0, x1, x4] (by decide +kernel)
  have f5 : 6 ≤ 2 * wert m y5 + (wert m x3 + (0)) :=
    reihen pf 2 r5 [
  x3] (by decide +kernel)
  have f6 : 8 ≤ 4 * wert m y6 + (wert m x2 + (wert m x3 + (wert m x4 + (wert m x4 + (0))))) :=
    reihen pf 4 r6 [
  x2, x3, x4, x4] (by decide +kernel)
  have a3_8 : wert m x3 + (wert m y1 + (wert m y3 + (wert m z0 + (wert m z1 + (0))))) ≤ u :=
    breite wu [
  x3, y1, y3, z0, z1] (by decide +kernel)
  have a3_31 : wert m x0 + (wert m x1 + (wert m x2 + (wert m x3 + (wert m x4 + (wert m z0 + (0)))))) ≤ u :=
    breite wu [
  x0, x1, x2, x3, x4, z0] (by decide +kernel)
  have a4_0 : wert m y0 + (wert m y1 + (wert m y2 + (wert m y3 + (wert m y4 + (wert m y5 + (wert m y6 + (wert m z0 + (wert m z1 + (0))))))))) ≤ v :=
    breite wv [
  y0, y1, y2, y3, y4, y5, y6, z0, z1] (by decide +kernel)
  have d0 : 3 ≤ 1 * wert m z0 + 0 :=
    reihen pf 1 t0 [] (by decide +kernel)
  have d1 : 1 ≤ 1 * wert m z1 + 0 :=
    reihen pf 1 t1 [] (by decide +kernel)
  exact zahlen cx0 cx3 f1 f2 f3 f5 f6 a3_8 a3_31 a4_0 d0 d1 wu.1 wv.1

end ZL.Acht.Mehr.G3.F32
