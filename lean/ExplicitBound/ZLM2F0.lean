/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLMehrStark
import ExplicitBound.ZLM2D
import ExplicitBound.ZLM2F0R

namespace ZL.Acht.Mehr.G2.F0
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private def x0 : List X := [
  {0,2,4,5}, {0,3,4,5}]

private def x1 : List X := [
  {0,2,4,6}, {0,2,5,6}, {0,3,4,6}, {0,3,5,6}]

private def x2 : List X := [
  {0,4,5,6}]

private def x3 : List X := [
  {1,2,4,5}, {1,3,4,5}]

private def x4 : List X := [
  {1,2,4,6}, {1,2,5,6}, {1,3,4,6}, {1,3,5,6}]

private def x5 : List X := [
  {1,4,5,6}]

private def x6 : List X := [
  {2,4,5,6}, {3,4,5,6}]

private def y0 : List X := [
  {0,1,2,4,5,6}, {0,1,3,4,5,6}]

private def y1 : List X := [
  {0,1,2,4,5,7}, {0,1,3,4,5,7}]

private def y2 : List X := [
  {0,1,2,4,6,7}, {0,1,2,5,6,7}, {0,1,3,4,6,7}, {0,1,3,5,6,7}]

private def y3 : List X := [
  {0,1,4,5,6,7}]

private def y4 : List X := [
  {0,2,3,4,5,6}]

private def y5 : List X := [
  {0,2,3,4,5,7}]

private def y6 : List X := [
  {0,2,3,4,6,7}, {0,2,3,5,6,7}]

private def y7 : List X := [
  {0,2,4,5,6,7}, {0,3,4,5,6,7}]

private def y8 : List X := [
  {1,2,3,4,5,6}]

private def y9 : List X := [
  {1,2,3,4,5,7}]

private def y10 : List X := [
  {1,2,3,4,6,7}, {1,2,3,5,6,7}]

private def y11 : List X := [
  {1,2,4,5,6,7}, {1,3,4,5,6,7}]

private def y12 : List X := [
  {2,3,4,5,6,7}]

private def r1 : Reihe := [
  ({0,1,2,4,5,7},[
  {0,2,4,5}, {1,2,4,5}]),
  ({0,1,3,4,5,7},[
  {0,3,4,5}, {1,3,4,5}])]

private def r1_0 : Reihe := [
  ({0,1,2,4,5,7},[
  {1,2,4,5}]),
  ({0,1,3,4,5,7},[
  {1,3,4,5}])]

private def r1_3 : Reihe := [
  ({0,1,2,4,5,7},[
  {0,2,4,5}]),
  ({0,1,3,4,5,7},[
  {0,3,4,5}])]

private def r2 : Reihe := [
  ({0,1,2,4,6,7},[
  {0,2,4,6}, {1,2,4,6}]),
  ({0,1,2,5,6,7},[
  {0,2,5,6}, {1,2,5,6}]),
  ({0,1,3,4,6,7},[
  {0,3,4,6}, {1,3,4,6}]),
  ({0,1,3,5,6,7},[
  {0,3,5,6}, {1,3,5,6}])]

private def r3 : Reihe := [
  ({0,1,4,5,6,7},[
  {0,4,5,6}, {1,4,5,6}])]

private def r4 : Reihe := [
  ({0,2,3,4,5,6},[
  {0,2,4,5}, {0,2,4,6}, {0,2,5,6}, {0,3,4,5}, {0,3,4,6}, {0,3,5,6}, {0,4,5,6}, {2,4,5,6}, {3,4,5,6}])]

private def r5 : Reihe := [
  ({0,2,3,4,5,7},[
  {0,2,4,5}, {0,3,4,5}])]

private def r6 : Reihe := [
  ({0,2,3,4,6,7},[
  {0,2,4,6}, {0,3,4,6}]),
  ({0,2,3,5,6,7},[
  {0,2,5,6}, {0,3,5,6}])]

private def r7 : Reihe := [
  ({0,2,4,5,6,7},[
  {0,2,4,5}, {0,2,4,6}, {0,2,5,6}, {0,4,5,6}, {2,4,5,6}]),
  ({0,3,4,5,6,7},[
  {0,3,4,5}, {0,3,4,6}, {0,3,5,6}, {0,4,5,6}, {3,4,5,6}])]

private def r7_0 : Reihe := [
  ({0,2,4,5,6,7},[
  {0,2,4,6}, {0,2,5,6}, {0,4,5,6}, {2,4,5,6}]),
  ({0,3,4,5,6,7},[
  {0,3,4,6}, {0,3,5,6}, {0,4,5,6}, {3,4,5,6}])]

private def r7_0_2 : Reihe := [
  ({0,2,4,5,6,7},[
  {0,2,4,6}, {0,2,5,6}, {2,4,5,6}]),
  ({0,3,4,5,6,7},[
  {0,3,4,6}, {0,3,5,6}, {3,4,5,6}])]

private def r8 : Reihe := [
  ({1,2,3,4,5,6},[
  {1,2,4,5}, {1,2,4,6}, {1,2,5,6}, {1,3,4,5}, {1,3,4,6}, {1,3,5,6}, {1,4,5,6}, {2,4,5,6}, {3,4,5,6}])]

private def r9 : Reihe := [
  ({1,2,3,4,5,7},[
  {1,2,4,5}, {1,3,4,5}])]

private def r10 : Reihe := [
  ({1,2,3,4,6,7},[
  {1,2,4,6}, {1,3,4,6}]),
  ({1,2,3,5,6,7},[
  {1,2,5,6}, {1,3,5,6}])]

private def r11 : Reihe := [
  ({1,2,4,5,6,7},[
  {1,2,4,5}, {1,2,4,6}, {1,2,5,6}, {1,4,5,6}, {2,4,5,6}]),
  ({1,3,4,5,6,7},[
  {1,3,4,5}, {1,3,4,6}, {1,3,5,6}, {1,4,5,6}, {3,4,5,6}])]

private def r11_3 : Reihe := [
  ({1,2,4,5,6,7},[
  {1,2,4,6}, {1,2,5,6}, {1,4,5,6}, {2,4,5,6}]),
  ({1,3,4,5,6,7},[
  {1,3,4,6}, {1,3,5,6}, {1,4,5,6}, {3,4,5,6}])]

private def r11_3_6 : Reihe := [
  ({1,2,4,5,6,7},[
  {1,2,4,6}, {1,2,5,6}, {1,4,5,6}]),
  ({1,3,4,5,6,7},[
  {1,3,4,6}, {1,3,5,6}, {1,4,5,6}])]

private def r12 : Reihe := [
  ({2,3,4,5,6,7},[
  {2,4,5,6}, {3,4,5,6}])]

theorem stark : Stark e6 4 (∅ : G) := by
  intro m u v _ pf wu wv
  have f1 : 4 ≤ 2 * wert m y1 + (wert m x0 + (wert m x3 + (0))) :=
    reihen pf 2 r1 [
  x0, x3] (by decide +kernel)
  have f1_0 : 2 ≤ 1 * wert m y1 + (wert m x3 + (0)) :=
    reihen pf 1 r1_0 [
  x3] (by decide +kernel)
  have f1_3 : 2 ≤ 1 * wert m y1 + (wert m x0 + (0)) :=
    reihen pf 1 r1_3 [
  x0] (by decide +kernel)
  have f2 : 4 ≤ 1 * wert m y2 + (wert m x1 + (wert m x4 + (0))) :=
    reihen pf 1 r2 [
  x1, x4] (by decide +kernel)
  have f3 : 1 ≤ 1 * wert m y3 + (wert m x2 + (wert m x5 + (0))) :=
    reihen pf 1 r3 [
  x2, x5] (by decide +kernel)
  have f4 : 4 ≤ 4 * wert m y4 + (wert m x0 + (wert m x1 + (wert m x2 + (wert m x6 + (0))))) :=
    reihen pf 4 r4 [
  x0, x1, x2, x6] (by decide +kernel)
  have f5 : 2 ≤ 2 * wert m y5 + (wert m x0 + (0)) :=
    reihen pf 2 r5 [
  x0] (by decide +kernel)
  have f6 : 2 ≤ 1 * wert m y6 + (wert m x1 + (0)) :=
    reihen pf 1 r6 [
  x1] (by decide +kernel)
  have f7 : 8 ≤ 4 * wert m y7 + (wert m x0 + (wert m x1 + (wert m x2 + (wert m x2 + (wert m x6 + (0)))))) :=
    reihen pf 4 r7 [
  x0, x1, x2, x2, x6] (by decide +kernel)
  have f7_0 : 6 ≤ 3 * wert m y7 + (wert m x1 + (wert m x2 + (wert m x2 + (wert m x6 + (0))))) :=
    reihen pf 3 r7_0 [
  x1, x2, x2, x6] (by decide +kernel)
  have f7_0_2 : 4 ≤ 2 * wert m y7 + (wert m x1 + (wert m x6 + (0))) :=
    reihen pf 2 r7_0_2 [
  x1, x6] (by decide +kernel)
  have f8 : 4 ≤ 4 * wert m y8 + (wert m x3 + (wert m x4 + (wert m x5 + (wert m x6 + (0))))) :=
    reihen pf 4 r8 [
  x3, x4, x5, x6] (by decide +kernel)
  have f9 : 2 ≤ 2 * wert m y9 + (wert m x3 + (0)) :=
    reihen pf 2 r9 [
  x3] (by decide +kernel)
  have f10 : 2 ≤ 1 * wert m y10 + (wert m x4 + (0)) :=
    reihen pf 1 r10 [
  x4] (by decide +kernel)
  have f11 : 8 ≤ 4 * wert m y11 + (wert m x3 + (wert m x4 + (wert m x5 + (wert m x5 + (wert m x6 + (0)))))) :=
    reihen pf 4 r11 [
  x3, x4, x5, x5, x6] (by decide +kernel)
  have f11_3 : 6 ≤ 3 * wert m y11 + (wert m x4 + (wert m x5 + (wert m x5 + (wert m x6 + (0))))) :=
    reihen pf 3 r11_3 [
  x4, x5, x5, x6] (by decide +kernel)
  have f11_3_6 : 4 ≤ 2 * wert m y11 + (wert m x4 + (wert m x5 + (wert m x5 + (0)))) :=
    reihen pf 2 r11_3_6 [
  x4, x5, x5] (by decide +kernel)
  have f12 : 1 ≤ 1 * wert m y12 + (wert m x6 + (0)) :=
    reihen pf 1 r12 [
  x6] (by decide +kernel)
  have a3_63 : wert m x0 + (wert m x1 + (wert m x2 + (wert m x3 + (wert m x4 + (wert m x5 + (wert m y12 + (0))))))) ≤ u :=
    breite wu [
  x0, x1, x2, x3, x4, x5, y12] (by decide +kernel)
  have a3_82 : wert m x1 + (wert m x4 + (wert m x6 + (wert m y1 + (wert m y3 + (wert m y5 + (wert m y9 + (0))))))) ≤ u :=
    breite wu [
  x1, x4, x6, y1, y3, y5, y9] (by decide +kernel)
  have a3_83 : wert m x0 + (wert m x1 + (wert m x4 + (wert m x6 + (wert m y3 + (wert m y9 + (0)))))) ≤ u :=
    breite wu [
  x0, x1, x4, x6, y3, y9] (by decide +kernel)
  have a3_91 : wert m x0 + (wert m x1 + (wert m x3 + (wert m x4 + (wert m x6 + (wert m y3 + (0)))))) ≤ u :=
    breite wu [
  x0, x1, x3, x4, x6, y3] (by decide +kernel)
  have a3_118 : wert m x1 + (wert m x2 + (wert m x4 + (wert m x5 + (wert m x6 + (wert m y1 + (wert m y5 + (wert m y9 + (0)))))))) ≤ u :=
    breite wu [
  x1, x2, x4, x5, x6, y1, y5, y9] (by decide +kernel)
  have a3_119 : wert m x0 + (wert m x1 + (wert m x2 + (wert m x4 + (wert m x5 + (wert m x6 + (wert m y9 + (0))))))) ≤ u :=
    breite wu [
  x0, x1, x2, x4, x5, x6, y9] (by decide +kernel)
  have a3_126 : wert m x1 + (wert m x2 + (wert m x3 + (wert m x4 + (wert m x5 + (wert m x6 + (wert m y5 + (0))))))) ≤ u :=
    breite wu [
  x1, x2, x3, x4, x5, x6, y5] (by decide +kernel)
  have a3_127 : wert m x0 + (wert m x1 + (wert m x2 + (wert m x3 + (wert m x4 + (wert m x5 + (wert m x6 + (0))))))) ≤ u :=
    breite wu [
  x0, x1, x2, x3, x4, x5, x6] (by decide +kernel)
  have a4_0 : wert m y0 + (wert m y1 + (wert m y2 + (wert m y3 + (wert m y4 + (wert m y5 + (wert m y6 + (wert m y7 + (wert m y8 + (wert m y9 + (wert m y10 + (wert m y11 + (wert m y12 + (0))))))))))))) ≤ v :=
    breite wv [
  y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12] (by decide +kernel)
  have a4_1 : wert m x0 + (wert m y2 + (wert m y3 + (wert m y6 + (wert m y8 + (wert m y9 + (wert m y10 + (wert m y11 + (wert m y12 + (0))))))))) ≤ v :=
    breite wv [
  x0, y2, y3, y6, y8, y9, y10, y11, y12] (by decide +kernel)
  have a4_8 : wert m x3 + (wert m y2 + (wert m y3 + (wert m y4 + (wert m y5 + (wert m y6 + (wert m y7 + (wert m y10 + (wert m y12 + (0))))))))) ≤ v :=
    breite wv [
  x3, y2, y3, y4, y5, y6, y7, y10, y12] (by decide +kernel)
  exact zahlen f1 f1_0 f1_3 f2 f3 f4 f5 f6 f7 f7_0 f7_0_2 f8 f9 f10 f11 f11_3 f11_3_6 f12 a3_63 a3_82 a3_83 a3_91 a3_118 a3_119 a3_126 a3_127 a4_0 a4_1 a4_8 wu.1 wv.1

end ZL.Acht.Mehr.G2.F0
