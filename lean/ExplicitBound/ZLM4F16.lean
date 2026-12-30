/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLMehrStark
import ExplicitBound.ZLM4D
import ExplicitBound.ZLM4F16R

namespace ZL.Acht.Mehr.G4.F16
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private def x0 : List X := [
  {1,2,3,4}]

private def x1 : List X := [
  {1,2,3,5}]

private def x2 : List X := [
  {1,2,3,6}]

private def x3 : List X := [
  {1,2,4,5}, {1,3,4,5}, {2,3,4,5}]

private def x4 : List X := [
  {1,2,4,6}, {1,3,4,6}, {2,3,4,6}]

private def x5 : List X := [
  {1,2,5,6}, {1,3,5,6}, {2,3,5,6}]

private def x6 : List X := [
  {1,4,5,6}, {2,4,5,6}, {3,4,5,6}]

private def y0 : List X := [
  {0,1,2,3,4,5}]

private def y1 : List X := [
  {0,1,2,3,4,7}]

private def y2 : List X := [
  {0,1,2,3,5,6}]

private def y3 : List X := [
  {0,1,2,4,5,6}, {0,1,3,4,5,6}, {0,2,3,4,5,6}]

private def y4 : List X := [
  {0,1,2,5,6,7}, {0,1,3,5,6,7}, {0,2,3,5,6,7}]

private def y5 : List X := [
  {0,1,4,5,6,7}, {0,2,4,5,6,7}, {0,3,4,5,6,7}]

private def y6 : List X := [
  {1,2,3,4,5,6}]

private def y7 : List X := [
  {1,2,3,4,5,7}]

private def y8 : List X := [
  {1,2,3,4,6,7}]

private def y9 : List X := [
  {1,2,3,5,6,7}]

private def y10 : List X := [
  {1,2,4,5,6,7}, {1,3,4,5,6,7}, {2,3,4,5,6,7}]

private def z0 : List X := [
  {0,1,2,3,5,7}]

private def z1 : List X := [
  {0,1,2,4,5,7}, {0,1,3,4,5,7}, {0,2,3,4,5,7}]

private def r1 : Reihe := [
  ({0,1,2,3,4,7},[
  {1,2,3,4}])]

private def r4 : Reihe := [
  ({0,1,2,5,6,7},[
  {1,2,5,6}]),
  ({0,1,3,5,6,7},[
  {1,3,5,6}]),
  ({0,2,3,5,6,7},[
  {2,3,5,6}])]

private def r5 : Reihe := [
  ({0,1,4,5,6,7},[
  {1,4,5,6}]),
  ({0,2,4,5,6,7},[
  {2,4,5,6}]),
  ({0,3,4,5,6,7},[
  {3,4,5,6}])]

private def r7 : Reihe := [
  ({1,2,3,4,5,7},[
  {1,2,3,4}, {1,2,3,5}, {1,2,4,5}, {1,3,4,5}, {2,3,4,5}])]

private def r8 : Reihe := [
  ({1,2,3,4,6,7},[
  {1,2,3,4}, {1,2,3,6}, {1,2,4,6}, {1,3,4,6}, {2,3,4,6}])]

private def r9 : Reihe := [
  ({1,2,3,5,6,7},[
  {1,2,3,5}, {1,2,3,6}, {1,2,5,6}, {1,3,5,6}, {2,3,5,6}])]

private def r10 : Reihe := [
  ({1,2,4,5,6,7},[
  {1,2,4,5}, {1,2,4,6}, {1,2,5,6}, {1,4,5,6}, {2,4,5,6}]),
  ({1,3,4,5,6,7},[
  {1,3,4,5}, {1,3,4,6}, {1,3,5,6}, {1,4,5,6}, {3,4,5,6}]),
  ({2,3,4,5,6,7},[
  {2,3,4,5}, {2,3,4,6}, {2,3,5,6}, {2,4,5,6}, {3,4,5,6}])]

private def t0 : Reihe := [
  ({0,1,2,3,5,7},[
  ])]

private def t1 : Reihe := [
  ({0,1,2,4,5,7},[
  ]),
  ({0,1,3,4,5,7},[
  ]),
  ({0,2,3,4,5,7},[
  ])]

theorem stark : Stark e6 2 ({{0,5}} : G) := by
  intro m u v cap pf wu wv
  have cx1 : wert m x1 ≤ 1 :=
    deckel cap x1
  have f1 : 1 ≤ 1 * wert m y1 + (wert m x0 + (0)) :=
    reihen pf 1 r1 [
  x0] (by decide +kernel)
  have f4 : 3 ≤ 1 * wert m y4 + (wert m x5 + (0)) :=
    reihen pf 1 r4 [
  x5] (by decide +kernel)
  have f5 : 3 ≤ 1 * wert m y5 + (wert m x6 + (0)) :=
    reihen pf 1 r5 [
  x6] (by decide +kernel)
  have f7 : 5 ≤ 5 * wert m y7 + (wert m x0 + (wert m x1 + (wert m x3 + (0)))) :=
    reihen pf 5 r7 [
  x0, x1, x3] (by decide +kernel)
  have f8 : 4 ≤ 4 * wert m y8 + (wert m x0 + (wert m x2 + (wert m x4 + (0)))) :=
    reihen pf 4 r8 [
  x0, x2, x4] (by decide +kernel)
  have f9 : 4 ≤ 4 * wert m y9 + (wert m x1 + (wert m x2 + (wert m x5 + (0)))) :=
    reihen pf 4 r9 [
  x1, x2, x5] (by decide +kernel)
  have f10 : 12 ≤ 4 * wert m y10 + (wert m x3 + (wert m x4 + (wert m x5 + (wert m x6 + (wert m x6 + (0)))))) :=
    reihen pf 4 r10 [
  x3, x4, x5, x6, x6] (by decide +kernel)
  have a3_96 : wert m x5 + (wert m x6 + (wert m y0 + (wert m y1 + (wert m y7 + (wert m y8 + (wert m z0 + (wert m z1 + (0)))))))) ≤ u :=
    breite wu [
  x5, x6, y0, y1, y7, y8, z0, z1] (by decide +kernel)
  have a3_117 : wert m x0 + (wert m x2 + (wert m x4 + (wert m x5 + (wert m x6 + (wert m z0 + (wert m z1 + (0))))))) ≤ u :=
    breite wu [
  x0, x2, x4, x5, x6, z0, z1] (by decide +kernel)
  have a3_125 : wert m x0 + (wert m x2 + (wert m x3 + (wert m x4 + (wert m x5 + (wert m x6 + (wert m z0 + (0))))))) ≤ u :=
    breite wu [
  x0, x2, x3, x4, x5, x6, z0] (by decide +kernel)
  have a4_0 : wert m y0 + (wert m y1 + (wert m y2 + (wert m y3 + (wert m y4 + (wert m y5 + (wert m y6 + (wert m y7 + (wert m y8 + (wert m y9 + (wert m y10 + (wert m z0 + (wert m z1 + (0))))))))))))) ≤ v :=
    breite wv [
  y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, z0, z1] (by decide +kernel)
  have d0 : 1 ≤ 1 * wert m z0 + 0 :=
    reihen pf 1 t0 [] (by decide +kernel)
  have d1 : 3 ≤ 1 * wert m z1 + 0 :=
    reihen pf 1 t1 [] (by decide +kernel)
  exact zahlen cx1 f1 f4 f5 f7 f8 f9 f10 a3_96 a3_117 a3_125 a4_0 d0 d1 wu.1 wv.1

end ZL.Acht.Mehr.G4.F16
