/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLMehrStark
import ExplicitBound.ZLM4D
import ExplicitBound.ZLM4F16384R

namespace ZL.Acht.Mehr.G4.F16384
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private def x0 : List X := [
  {1,2,3,4}, {1,2,3,5}]

private def x1 : List X := [
  {1,2,3,6}]

private def x2 : List X := [
  {1,2,4,6}, {1,2,5,6}, {1,3,4,6}, {1,3,5,6}, {2,3,4,6},
  {2,3,5,6}]

private def y0 : List X := [
  {0,1,2,3,4,7}, {0,1,2,3,5,7}]

private def y1 : List X := [
  {1,2,3,4,5,6}]

private def y2 : List X := [
  {1,2,3,4,6,7}, {1,2,3,5,6,7}]

private def y3 : List X := [
  {1,2,4,5,6,7}, {1,3,4,5,6,7}, {2,3,4,5,6,7}]

private def z0 : List X := [
  {0,1,2,4,5,7}, {0,1,3,4,5,7}, {0,2,3,4,5,7}]

private def z1 : List X := [
  {1,2,3,4,5,7}]

private def r0 : Reihe := [
  ({0,1,2,3,4,7},[
  {1,2,3,4}]),
  ({0,1,2,3,5,7},[
  {1,2,3,5}])]

private def r1 : Reihe := [
  ({1,2,3,4,5,6},[
  {1,2,3,4}, {1,2,3,5}, {1,2,3,6}, {1,2,4,6}, {1,2,5,6}, {1,3,4,6}, {1,3,5,6}, {2,3,4,6}, {2,3,5,6}])]

private def r2 : Reihe := [
  ({1,2,3,4,6,7},[
  {1,2,3,4}, {1,2,3,6}, {1,2,4,6}, {1,3,4,6}, {2,3,4,6}]),
  ({1,2,3,5,6,7},[
  {1,2,3,5}, {1,2,3,6}, {1,2,5,6}, {1,3,5,6}, {2,3,5,6}])]

private def r3 : Reihe := [
  ({1,2,4,5,6,7},[
  {1,2,4,6}, {1,2,5,6}]),
  ({1,3,4,5,6,7},[
  {1,3,4,6}, {1,3,5,6}]),
  ({2,3,4,5,6,7},[
  {2,3,4,6}, {2,3,5,6}])]

private def t0 : Reihe := [
  ({0,1,2,4,5,7},[
  ]),
  ({0,1,3,4,5,7},[
  ]),
  ({0,2,3,4,5,7},[
  ])]

private def t1 : Reihe := [
  ({1,2,3,4,5,7},[
  ])]

theorem stark : Stark e6 2 ({{4,5}} : G) := by
  intro m u v _ pf wu wv
  have f0 : 2 ≤ 1 * wert m y0 + (wert m x0 + (0)) :=
    reihen pf 1 r0 [
  x0] (by decide +kernel)
  have f1 : 5 ≤ 5 * wert m y1 + (wert m x0 + (wert m x1 + (wert m x2 + (0)))) :=
    reihen pf 5 r1 [
  x0, x1, x2] (by decide +kernel)
  have f2 : 8 ≤ 4 * wert m y2 + (wert m x0 + (wert m x1 + (wert m x1 + (wert m x2 + (0))))) :=
    reihen pf 4 r2 [
  x0, x1, x1, x2] (by decide +kernel)
  have f3 : 6 ≤ 2 * wert m y3 + (wert m x2 + (0)) :=
    reihen pf 2 r3 [
  x2] (by decide +kernel)
  have a3_0 : wert m y0 + (wert m y1 + (wert m y2 + (wert m y3 + (wert m z0 + (wert m z1 + (0)))))) ≤ u :=
    breite wu [
  y0, y1, y2, y3, z0, z1] (by decide +kernel)
  have a3_7 : wert m x0 + (wert m x1 + (wert m x2 + (wert m z0 + (0)))) ≤ u :=
    breite wu [
  x0, x1, x2, z0] (by decide +kernel)
  have a4_0 : wert m y0 + (wert m y1 + (wert m y2 + (wert m y3 + (wert m z0 + (wert m z1 + (0)))))) ≤ v :=
    breite wv [
  y0, y1, y2, y3, z0, z1] (by decide +kernel)
  have d0 : 3 ≤ 1 * wert m z0 + 0 :=
    reihen pf 1 t0 [] (by decide +kernel)
  have d1 : 1 ≤ 1 * wert m z1 + 0 :=
    reihen pf 1 t1 [] (by decide +kernel)
  exact zahlen f0 f1 f2 f3 a3_0 a3_7 a4_0 d0 d1 wu.1 wv.1

end ZL.Acht.Mehr.G4.F16384
