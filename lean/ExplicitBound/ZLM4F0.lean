/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLMehrStark
import ExplicitBound.ZLM4D
import ExplicitBound.ZLM4F0R

namespace ZL.Acht.Mehr.G4.F0
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private def x0 : List X := [
  {0,4,5,6}]

private def x1 : List X := [
  {1,2,3,4}, {1,2,3,5}]

private def x2 : List X := [
  {1,2,3,6}]

private def x3 : List X := [
  {1,2,4,5}, {1,3,4,5}, {2,3,4,5}]

private def x4 : List X := [
  {1,2,4,6}, {1,2,5,6}, {1,3,4,6}, {1,3,5,6}, {2,3,4,6},
  {2,3,5,6}]

private def x5 : List X := [
  {1,4,5,6}, {2,4,5,6}, {3,4,5,6}]

private def y0 : List X := [
  {0,1,2,3,4,7}, {0,1,2,3,5,7}]

private def y1 : List X := [
  {0,1,2,4,5,6}, {0,1,3,4,5,6}, {0,2,3,4,5,6}]

private def y2 : List X := [
  {0,1,2,4,5,7}, {0,1,3,4,5,7}, {0,2,3,4,5,7}]

private def y3 : List X := [
  {0,1,4,5,6,7}, {0,2,4,5,6,7}, {0,3,4,5,6,7}]

private def y4 : List X := [
  {1,2,3,4,5,6}]

private def y5 : List X := [
  {1,2,3,4,5,7}]

private def y6 : List X := [
  {1,2,3,4,6,7}, {1,2,3,5,6,7}]

private def y7 : List X := [
  {1,2,4,5,6,7}, {1,3,4,5,6,7}, {2,3,4,5,6,7}]

private def r0 : Reihe := [
  ({0,1,2,3,4,7},[
  {1,2,3,4}]),
  ({0,1,2,3,5,7},[
  {1,2,3,5}])]

private def r2 : Reihe := [
  ({0,1,2,4,5,7},[
  {1,2,4,5}]),
  ({0,1,3,4,5,7},[
  {1,3,4,5}]),
  ({0,2,3,4,5,7},[
  {2,3,4,5}])]

private def r3 : Reihe := [
  ({0,1,4,5,6,7},[
  {0,4,5,6}, {1,4,5,6}]),
  ({0,2,4,5,6,7},[
  {0,4,5,6}, {2,4,5,6}]),
  ({0,3,4,5,6,7},[
  {0,4,5,6}, {3,4,5,6}])]

private def r4_1_3 : Reihe := [
  ({1,2,3,4,5,6},[
  {1,2,3,6}, {1,2,4,6}, {1,2,5,6}, {1,3,4,6}, {1,3,5,6}, {1,4,5,6}, {2,3,4,6}, {2,3,5,6}, {2,4,5,6}, {3,4,5,6}])]

private def r5_1 : Reihe := [
  ({1,2,3,4,5,7},[
  {1,2,4,5}, {1,3,4,5}, {2,3,4,5}])]

private def r5_3 : Reihe := [
  ({1,2,3,4,5,7},[
  {1,2,3,4}, {1,2,3,5}])]

private def r6_1 : Reihe := [
  ({1,2,3,4,6,7},[
  {1,2,3,6}, {1,2,4,6}, {1,3,4,6}, {2,3,4,6}]),
  ({1,2,3,5,6,7},[
  {1,2,3,6}, {1,2,5,6}, {1,3,5,6}, {2,3,5,6}])]

private def r7_3 : Reihe := [
  ({1,2,4,5,6,7},[
  {1,2,4,6}, {1,2,5,6}, {1,4,5,6}, {2,4,5,6}]),
  ({1,3,4,5,6,7},[
  {1,3,4,6}, {1,3,5,6}, {1,4,5,6}, {3,4,5,6}]),
  ({2,3,4,5,6,7},[
  {2,3,4,6}, {2,3,5,6}, {2,4,5,6}, {3,4,5,6}])]

private def r7_3_5 : Reihe := [
  ({1,2,4,5,6,7},[
  {1,2,4,6}, {1,2,5,6}]),
  ({1,3,4,5,6,7},[
  {1,3,4,6}, {1,3,5,6}]),
  ({2,3,4,5,6,7},[
  {2,3,4,6}, {2,3,5,6}])]

theorem stark : Stark e6 2 (∅ : G) := by
  intro m u v _ pf wu wv
  have f0 : 2 ≤ 1 * wert m y0 + (wert m x1 + (0)) :=
    reihen pf 1 r0 [
  x1] (by decide +kernel)
  have f2 : 3 ≤ 1 * wert m y2 + (wert m x3 + (0)) :=
    reihen pf 1 r2 [
  x3] (by decide +kernel)
  have f3 : 3 ≤ 1 * wert m y3 + (wert m x0 + (wert m x0 + (wert m x0 + (wert m x5 + (0))))) :=
    reihen pf 1 r3 [
  x0, x0, x0, x5] (by decide +kernel)
  have f4_1_3 : 5 ≤ 5 * wert m y4 + (wert m x2 + (wert m x4 + (wert m x5 + (0)))) :=
    reihen pf 5 r4_1_3 [
  x2, x4, x5] (by decide +kernel)
  have f5_1 : 3 ≤ 3 * wert m y5 + (wert m x3 + (0)) :=
    reihen pf 3 r5_1 [
  x3] (by decide +kernel)
  have f5_3 : 2 ≤ 2 * wert m y5 + (wert m x1 + (0)) :=
    reihen pf 2 r5_3 [
  x1] (by decide +kernel)
  have f6_1 : 6 ≤ 3 * wert m y6 + (wert m x2 + (wert m x2 + (wert m x4 + (0)))) :=
    reihen pf 3 r6_1 [
  x2, x2, x4] (by decide +kernel)
  have f7_3 : 9 ≤ 3 * wert m y7 + (wert m x4 + (wert m x5 + (wert m x5 + (0)))) :=
    reihen pf 3 r7_3 [
  x4, x5, x5] (by decide +kernel)
  have f7_3_5 : 3 ≤ 1 * wert m y7 + (wert m x4 + (0)) :=
    reihen pf 1 r7_3_5 [
  x4] (by decide +kernel)
  have a3_63 : wert m x0 + (wert m x1 + (wert m x2 + (wert m x3 + (wert m x4 + (wert m x5 + (0)))))) ≤ u :=
    breite wu [
  x0, x1, x2, x3, x4, x5] (by decide +kernel)
  have a4_0 : wert m y0 + (wert m y1 + (wert m y2 + (wert m y3 + (wert m y4 + (wert m y5 + (wert m y6 + (wert m y7 + (0)))))))) ≤ v :=
    breite wv [
  y0, y1, y2, y3, y4, y5, y6, y7] (by decide +kernel)
  exact zahlen f0 f2 f3 f4_1_3 f5_1 f5_3 f6_1 f7_3 f7_3_5 a3_63 a4_0 wu.1 wv.1

end ZL.Acht.Mehr.G4.F0
