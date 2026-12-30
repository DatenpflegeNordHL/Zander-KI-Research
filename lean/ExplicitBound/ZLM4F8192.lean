/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLMehrStark
import ExplicitBound.ZLM4D
import ExplicitBound.ZLM4F8192R

namespace ZL.Acht.Mehr.G4.F8192
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private def x0 : List X := [
  {0,4,5,6}]

private def x1 : List X := [
  {1,2,3,4}]

private def x2 : List X := [
  {1,2,3,6}]

private def x3 : List X := [
  {1,2,4,5}]

private def x4 : List X := [
  {1,2,4,6}]

private def x5 : List X := [
  {1,2,5,6}]

private def x6 : List X := [
  {1,3,4,6}, {2,3,4,6}]

private def x7 : List X := [
  {1,4,5,6}, {2,4,5,6}]

private def y0 : List X := [
  {0,1,2,3,4,7}]

private def y1 : List X := [
  {0,1,2,4,5,6}]

private def y2 : List X := [
  {0,1,2,4,5,7}]

private def y3 : List X := [
  {0,1,4,5,6,7}, {0,2,4,5,6,7}]

private def y4 : List X := [
  {0,3,4,5,6,7}]

private def y5 : List X := [
  {1,2,3,4,5,6}]

private def y6 : List X := [
  {1,2,3,4,6,7}]

private def y7 : List X := [
  {1,2,3,5,6,7}]

private def y8 : List X := [
  {1,2,4,5,6,7}]

private def y9 : List X := [
  {1,3,4,5,6,7}, {2,3,4,5,6,7}]

private def z0 : List X := [
  {0,1,2,3,5,7}]

private def z1 : List X := [
  {0,1,3,4,5,7}, {0,2,3,4,5,7}]

private def z2 : List X := [
  {1,2,3,4,5,7}]

private def r0 : Reihe := [
  ({0,1,2,3,4,7},[
  {1,2,3,4}])]

private def r2 : Reihe := [
  ({0,1,2,4,5,7},[
  {1,2,4,5}])]

private def r4 : Reihe := [
  ({0,3,4,5,6,7},[
  {0,4,5,6}])]

private def r5 : Reihe := [
  ({1,2,3,4,5,6},[
  {1,2,3,4}, {1,2,3,6}, {1,2,4,5}, {1,2,4,6}, {1,2,5,6}, {1,3,4,6}, {1,4,5,6}, {2,3,4,6}, {2,4,5,6}])]

private def r6 : Reihe := [
  ({1,2,3,4,6,7},[
  {1,2,3,4}, {1,2,3,6}, {1,2,4,6}, {1,3,4,6}, {2,3,4,6}])]

private def r7 : Reihe := [
  ({1,2,3,5,6,7},[
  {1,2,3,6}, {1,2,5,6}])]

private def r8 : Reihe := [
  ({1,2,4,5,6,7},[
  {1,2,4,5}, {1,2,4,6}, {1,2,5,6}, {1,4,5,6}, {2,4,5,6}])]

private def r9 : Reihe := [
  ({1,3,4,5,6,7},[
  {1,3,4,6}, {1,4,5,6}]),
  ({2,3,4,5,6,7},[
  {2,3,4,6}, {2,4,5,6}])]

private def t0 : Reihe := [
  ({0,1,2,3,5,7},[
  ])]

private def t1 : Reihe := [
  ({0,1,3,4,5,7},[
  ]),
  ({0,2,3,4,5,7},[
  ])]

private def t2 : Reihe := [
  ({1,2,3,4,5,7},[
  ])]

theorem stark : Stark e6 2 ({{3,5}} : G) := by
  intro m u v _ pf wu wv
  have f0 : 1 ≤ 1 * wert m y0 + (wert m x1 + (0)) :=
    reihen pf 1 r0 [
  x1] (by decide +kernel)
  have f2 : 1 ≤ 1 * wert m y2 + (wert m x3 + (0)) :=
    reihen pf 1 r2 [
  x3] (by decide +kernel)
  have f4 : 1 ≤ 1 * wert m y4 + (wert m x0 + (0)) :=
    reihen pf 1 r4 [
  x0] (by decide +kernel)
  have f5 : 5 ≤ 5 * wert m y5 + (wert m x1 + (wert m x2 + (wert m x3 + (wert m x4 + (wert m x5 + (wert m x6 + (wert m x7 + (0)))))))) :=
    reihen pf 5 r5 [
  x1, x2, x3, x4, x5, x6, x7] (by decide +kernel)
  have f6 : 4 ≤ 4 * wert m y6 + (wert m x1 + (wert m x2 + (wert m x4 + (wert m x6 + (0))))) :=
    reihen pf 4 r6 [
  x1, x2, x4, x6] (by decide +kernel)
  have f7 : 2 ≤ 2 * wert m y7 + (wert m x2 + (wert m x5 + (0))) :=
    reihen pf 2 r7 [
  x2, x5] (by decide +kernel)
  have f8 : 4 ≤ 4 * wert m y8 + (wert m x3 + (wert m x4 + (wert m x5 + (wert m x7 + (0))))) :=
    reihen pf 4 r8 [
  x3, x4, x5, x7] (by decide +kernel)
  have f9 : 4 ≤ 2 * wert m y9 + (wert m x6 + (wert m x7 + (0))) :=
    reihen pf 2 r9 [
  x6, x7] (by decide +kernel)
  have a3_1 : wert m x0 + (wert m y0 + (wert m y2 + (wert m y5 + (wert m y6 + (wert m y7 + (wert m y8 + (wert m y9 + (wert m z0 + (wert m z1 + (wert m z2 + (0))))))))))) ≤ u :=
    breite wu [
  x0, y0, y2, y5, y6, y7, y8, y9, z0, z1, z2] (by decide +kernel)
  have a3_255 : wert m x0 + (wert m x1 + (wert m x2 + (wert m x3 + (wert m x4 + (wert m x5 + (wert m x6 + (wert m x7 + (wert m z0 + (wert m z1 + (0)))))))))) ≤ u :=
    breite wu [
  x0, x1, x2, x3, x4, x5, x6, x7, z0, z1] (by decide +kernel)
  have a4_0 : wert m y0 + (wert m y1 + (wert m y2 + (wert m y3 + (wert m y4 + (wert m y5 + (wert m y6 + (wert m y7 + (wert m y8 + (wert m y9 + (wert m z0 + (wert m z1 + (wert m z2 + (0))))))))))))) ≤ v :=
    breite wv [
  y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, z0, z1, z2] (by decide +kernel)
  have d0 : 1 ≤ 1 * wert m z0 + 0 :=
    reihen pf 1 t0 [] (by decide +kernel)
  have d1 : 2 ≤ 1 * wert m z1 + 0 :=
    reihen pf 1 t1 [] (by decide +kernel)
  have d2 : 1 ≤ 1 * wert m z2 + 0 :=
    reihen pf 1 t2 [] (by decide +kernel)
  exact zahlen f0 f2 f4 f5 f6 f7 f8 f9 a3_1 a3_255 a4_0 d0 d1 d2 wu.1 wv.1

end ZL.Acht.Mehr.G4.F8192
