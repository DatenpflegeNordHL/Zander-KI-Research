/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Mehr9BaumA
import SevenColors.Mehr9BaumB
import SevenColors.Mehr9BaumC
import SevenColors.Mehr9BaumD
import SevenColors.Mehr9BaumE
import SevenColors.Mehr9BaumF
import SevenColors.Mehr9BaumG
import SevenColors.Mehr9BaumH
import SevenColors.Mehr9Regel

/-! The parts put together (generated). -/

namespace Kern.Neuner

theorem wegV : ∀ j < 1, Weg (.b 0 0) tW 72 4 0 pW j := by
  intro j h
  exact folge_wahr (by decide) (by decide) gV_0 1 (by decide +kernel) j h (by omega)

theorem wegW : ∀ j < 72, Weg tW tF 70 10 4 pW j := by
  intro j h
  by_cases h0 : j < 4
  · exact folge_wahr (by decide) (by decide) gW_0 4 (by decide +kernel) j h0 (by omega)
  by_cases h1 : j < 7
  · exact folge_wahr (by decide) (by decide) gW_1 7 (by decide +kernel) j h1 (by omega)
  by_cases h2 : j < 11
  · exact folge_wahr (by decide) (by decide) gW_2 11 (by decide +kernel) j h2 (by omega)
  by_cases h3 : j < 14
  · exact folge_wahr (by decide) (by decide) gW_3 14 (by decide +kernel) j h3 (by omega)
  by_cases h4 : j < 19
  · exact folge_wahr (by decide) (by decide) gW_4 19 (by decide +kernel) j h4 (by omega)
  by_cases h5 : j < 24
  · exact folge_wahr (by decide) (by decide) gW_5 24 (by decide +kernel) j h5 (by omega)
  by_cases h6 : j < 28
  · exact folge_wahr (by decide) (by decide) gW_6 28 (by decide +kernel) j h6 (by omega)
  by_cases h7 : j < 31
  · exact folge_wahr (by decide) (by decide) gW_7 31 (by decide +kernel) j h7 (by omega)
  by_cases h8 : j < 36
  · exact folge_wahr (by decide) (by decide) gW_8 36 (by decide +kernel) j h8 (by omega)
  by_cases h9 : j < 39
  · exact folge_wahr (by decide) (by decide) gW_9 39 (by decide +kernel) j h9 (by omega)
  by_cases h10 : j < 45
  · exact folge_wahr (by decide) (by decide) gW_10 45 (by decide +kernel) j h10 (by omega)
  by_cases h11 : j < 51
  · exact folge_wahr (by decide) (by decide) gW_11 51 (by decide +kernel) j h11 (by omega)
  by_cases h12 : j < 57
  · exact folge_wahr (by decide) (by decide) gW_12 57 (by decide +kernel) j h12 (by omega)
  by_cases h13 : j < 64
  · exact folge_wahr (by decide) (by decide) gW_13 64 (by decide +kernel) j h13 (by omega)
  exact folge_wahr (by decide) (by decide) gW_14 72 (by decide +kernel) j h (by omega)

theorem wegF0 : ∀ j < 70, Weg tF tS0 2093 21 10 pF0 j := by
  intro j h
  by_cases h0 : j < 15
  · exact folge_wahr (by decide) (by decide) gF0_0 15 (by decide +kernel) j h0 (by omega)
  by_cases h1 : j < 21
  · exact folge_wahr (by decide) (by decide) gF0_1 21 (by decide +kernel) j h1 (by omega)
  by_cases h2 : j < 26
  · exact folge_wahr (by decide) (by decide) gF0_2 26 (by decide +kernel) j h2 (by omega)
  by_cases h3 : j < 37
  · exact folge_wahr (by decide) (by decide) gF0_3 37 (by decide +kernel) j h3 (by omega)
  by_cases h4 : j < 41
  · exact folge_wahr (by decide) (by decide) gF0_4 41 (by decide +kernel) j h4 (by omega)
  by_cases h5 : j < 46
  · exact folge_wahr (by decide) (by decide) gF0_5 46 (by decide +kernel) j h5 (by omega)
  by_cases h6 : j < 53
  · exact folge_wahr (by decide) (by decide) gF0_6 53 (by decide +kernel) j h6 (by omega)
  by_cases h7 : j < 59
  · exact folge_wahr (by decide) (by decide) gF0_7 59 (by decide +kernel) j h7 (by omega)
  by_cases h8 : j < 64
  · exact folge_wahr (by decide) (by decide) gF0_8 64 (by decide +kernel) j h8 (by omega)
  exact folge_wahr (by decide) (by decide) gF0_9 70 (by decide +kernel) j h (by omega)

theorem wegS0 : ∀ j < 2093, Weg tS0 tA0 210 28 21 pS0 j := by
  intro j h
  by_cases h0 : j < 96
  · exact folge_wahr (by decide) (by decide) gS0_0 96 (by decide +kernel) j h0 (by omega)
  by_cases h1 : j < 201
  · exact folge_wahr (by decide) (by decide) gS0_1 201 (by decide +kernel) j h1 (by omega)
  by_cases h2 : j < 311
  · exact folge_wahr (by decide) (by decide) gS0_2 311 (by decide +kernel) j h2 (by omega)
  by_cases h3 : j < 445
  · exact folge_wahr (by decide) (by decide) gS0_3 445 (by decide +kernel) j h3 (by omega)
  by_cases h4 : j < 560
  · exact folge_wahr (by decide) (by decide) gS0_4 560 (by decide +kernel) j h4 (by omega)
  by_cases h5 : j < 676
  · exact folge_wahr (by decide) (by decide) gS0_5 676 (by decide +kernel) j h5 (by omega)
  by_cases h6 : j < 817
  · exact folge_wahr (by decide) (by decide) gS0_6 817 (by decide +kernel) j h6 (by omega)
  by_cases h7 : j < 943
  · exact folge_wahr (by decide) (by decide) gS0_7 943 (by decide +kernel) j h7 (by omega)
  by_cases h8 : j < 1108
  · exact folge_wahr (by decide) (by decide) gS0_8 1108 (by decide +kernel) j h8 (by omega)
  by_cases h9 : j < 1312
  · exact folge_wahr (by decide) (by decide) gS0_9 1312 (by decide +kernel) j h9 (by omega)
  by_cases h10 : j < 1522
  · exact folge_wahr (by decide) (by decide) gS0_10 1522 (by decide +kernel) j h10 (by omega)
  by_cases h11 : j < 1710
  · exact folge_wahr (by decide) (by decide) gS0_11 1710 (by decide +kernel) j h11 (by omega)
  by_cases h12 : j < 1888
  · exact folge_wahr (by decide) (by decide) gS0_12 1888 (by decide +kernel) j h12 (by omega)
  exact folge_wahr (by decide) (by decide) gS0_13 2093 (by decide +kernel) j h (by omega)

theorem wegA0 : ∀ j < 210, Weg tA0 tN 1 36 28 pA0 j := by
  intro j h
  by_cases h0 : j < 82
  · exact folge_wahr (by decide) (by decide) gA0_0 82 (by decide +kernel) j h0 (by omega)
  by_cases h1 : j < 168
  · exact folge_wahr (by decide) (by decide) gA0_1 168 (by decide +kernel) j h1 (by omega)
  exact folge_wahr (by decide) (by decide) gA0_2 210 (by decide +kernel) j h (by omega)

theorem wegF4 : ∀ j < 70, Weg tF tS4 393 21 10 pF4 j := by
  intro j h
  by_cases h0 : j < 17
  · exact folge_wahr (by decide) (by decide) gF4_0 17 (by decide +kernel) j h0 (by omega)
  by_cases h1 : j < 24
  · exact folge_wahr (by decide) (by decide) gF4_1 24 (by decide +kernel) j h1 (by omega)
  by_cases h2 : j < 36
  · exact folge_wahr (by decide) (by decide) gF4_2 36 (by decide +kernel) j h2 (by omega)
  by_cases h3 : j < 43
  · exact folge_wahr (by decide) (by decide) gF4_3 43 (by decide +kernel) j h3 (by omega)
  by_cases h4 : j < 51
  · exact folge_wahr (by decide) (by decide) gF4_4 51 (by decide +kernel) j h4 (by omega)
  by_cases h5 : j < 60
  · exact folge_wahr (by decide) (by decide) gF4_5 60 (by decide +kernel) j h5 (by omega)
  by_cases h6 : j < 67
  · exact folge_wahr (by decide) (by decide) gF4_6 67 (by decide +kernel) j h6 (by omega)
  exact folge_wahr (by decide) (by decide) gF4_7 70 (by decide +kernel) j h (by omega)

theorem wegS4 : ∀ j < 393, Weg tS4 tA4 565 28 21 pS4 j := by
  intro j h
  by_cases h0 : j < 21
  · exact folge_wahr (by decide) (by decide) gS4_0 21 (by decide +kernel) j h0 (by omega)
  by_cases h1 : j < 36
  · exact folge_wahr (by decide) (by decide) gS4_1 36 (by decide +kernel) j h1 (by omega)
  by_cases h2 : j < 62
  · exact folge_wahr (by decide) (by decide) gS4_2 62 (by decide +kernel) j h2 (by omega)
  by_cases h3 : j < 80
  · exact folge_wahr (by decide) (by decide) gS4_3 80 (by decide +kernel) j h3 (by omega)
  by_cases h4 : j < 95
  · exact folge_wahr (by decide) (by decide) gS4_4 95 (by decide +kernel) j h4 (by omega)
  by_cases h5 : j < 117
  · exact folge_wahr (by decide) (by decide) gS4_5 117 (by decide +kernel) j h5 (by omega)
  by_cases h6 : j < 142
  · exact folge_wahr (by decide) (by decide) gS4_6 142 (by decide +kernel) j h6 (by omega)
  by_cases h7 : j < 163
  · exact folge_wahr (by decide) (by decide) gS4_7 163 (by decide +kernel) j h7 (by omega)
  by_cases h8 : j < 190
  · exact folge_wahr (by decide) (by decide) gS4_8 190 (by decide +kernel) j h8 (by omega)
  by_cases h9 : j < 212
  · exact folge_wahr (by decide) (by decide) gS4_9 212 (by decide +kernel) j h9 (by omega)
  by_cases h10 : j < 234
  · exact folge_wahr (by decide) (by decide) gS4_10 234 (by decide +kernel) j h10 (by omega)
  by_cases h11 : j < 253
  · exact folge_wahr (by decide) (by decide) gS4_11 253 (by decide +kernel) j h11 (by omega)
  by_cases h12 : j < 269
  · exact folge_wahr (by decide) (by decide) gS4_12 269 (by decide +kernel) j h12 (by omega)
  by_cases h13 : j < 286
  · exact folge_wahr (by decide) (by decide) gS4_13 286 (by decide +kernel) j h13 (by omega)
  by_cases h14 : j < 298
  · exact folge_wahr (by decide) (by decide) gS4_14 298 (by decide +kernel) j h14 (by omega)
  by_cases h15 : j < 315
  · exact folge_wahr (by decide) (by decide) gS4_15 315 (by decide +kernel) j h15 (by omega)
  by_cases h16 : j < 334
  · exact folge_wahr (by decide) (by decide) gS4_16 334 (by decide +kernel) j h16 (by omega)
  by_cases h17 : j < 367
  · exact folge_wahr (by decide) (by decide) gS4_17 367 (by decide +kernel) j h17 (by omega)
  exact folge_wahr (by decide) (by decide) gS4_18 393 (by decide +kernel) j h (by omega)

theorem wegA4 : ∀ j < 565, Weg tA4 tN 1 36 28 pA4 j := by
  intro j h
  by_cases h0 : j < 42
  · exact folge_wahr (by decide) (by decide) gA4_0 42 (by decide +kernel) j h0 (by omega)
  by_cases h1 : j < 101
  · exact folge_wahr (by decide) (by decide) gA4_1 101 (by decide +kernel) j h1 (by omega)
  by_cases h2 : j < 158
  · exact folge_wahr (by decide) (by decide) gA4_2 158 (by decide +kernel) j h2 (by omega)
  by_cases h3 : j < 214
  · exact folge_wahr (by decide) (by decide) gA4_3 214 (by decide +kernel) j h3 (by omega)
  by_cases h4 : j < 270
  · exact folge_wahr (by decide) (by decide) gA4_4 270 (by decide +kernel) j h4 (by omega)
  by_cases h5 : j < 315
  · exact folge_wahr (by decide) (by decide) gA4_5 315 (by decide +kernel) j h5 (by omega)
  by_cases h6 : j < 361
  · exact folge_wahr (by decide) (by decide) gA4_6 361 (by decide +kernel) j h6 (by omega)
  by_cases h7 : j < 409
  · exact folge_wahr (by decide) (by decide) gA4_7 409 (by decide +kernel) j h7 (by omega)
  by_cases h8 : j < 453
  · exact folge_wahr (by decide) (by decide) gA4_8 453 (by decide +kernel) j h8 (by omega)
  by_cases h9 : j < 491
  · exact folge_wahr (by decide) (by decide) gA4_9 491 (by decide +kernel) j h9 (by omega)
  by_cases h10 : j < 531
  · exact folge_wahr (by decide) (by decide) gA4_10 531 (by decide +kernel) j h10 (by omega)
  exact folge_wahr (by decide) (by decide) gA4_11 565 (by decide +kernel) j h (by omega)

theorem wegF5 : ∀ j < 70, Weg tF tS5 80 21 10 pF5 j := by
  intro j h
  by_cases h0 : j < 20
  · exact folge_wahr (by decide) (by decide) gF5_0 20 (by decide +kernel) j h0 (by omega)
  by_cases h1 : j < 32
  · exact folge_wahr (by decide) (by decide) gF5_1 32 (by decide +kernel) j h1 (by omega)
  by_cases h2 : j < 42
  · exact folge_wahr (by decide) (by decide) gF5_2 42 (by decide +kernel) j h2 (by omega)
  by_cases h3 : j < 53
  · exact folge_wahr (by decide) (by decide) gF5_3 53 (by decide +kernel) j h3 (by omega)
  by_cases h4 : j < 63
  · exact folge_wahr (by decide) (by decide) gF5_4 63 (by decide +kernel) j h4 (by omega)
  exact folge_wahr (by decide) (by decide) gF5_5 70 (by decide +kernel) j h (by omega)

theorem wegS5 : ∀ j < 80, Weg tS5 tA5 71 28 21 pS5 j := by
  intro j h
  by_cases h0 : j < 15
  · exact folge_wahr (by decide) (by decide) gS5_0 15 (by decide +kernel) j h0 (by omega)
  by_cases h1 : j < 30
  · exact folge_wahr (by decide) (by decide) gS5_1 30 (by decide +kernel) j h1 (by omega)
  by_cases h2 : j < 45
  · exact folge_wahr (by decide) (by decide) gS5_2 45 (by decide +kernel) j h2 (by omega)
  by_cases h3 : j < 61
  · exact folge_wahr (by decide) (by decide) gS5_3 61 (by decide +kernel) j h3 (by omega)
  by_cases h4 : j < 74
  · exact folge_wahr (by decide) (by decide) gS5_4 74 (by decide +kernel) j h4 (by omega)
  exact folge_wahr (by decide) (by decide) gS5_5 80 (by decide +kernel) j h (by omega)

theorem wegA5 : ∀ j < 71, Weg tA5 tN 1 36 28 pA5 j := by
  intro j h
  by_cases h0 : j < 18
  · exact folge_wahr (by decide) (by decide) gA5_0 18 (by decide +kernel) j h0 (by omega)
  by_cases h1 : j < 42
  · exact folge_wahr (by decide) (by decide) gA5_1 42 (by decide +kernel) j h1 (by omega)
  by_cases h2 : j < 64
  · exact folge_wahr (by decide) (by decide) gA5_2 64 (by decide +kernel) j h2 (by omega)
  exact folge_wahr (by decide) (by decide) gA5_3 71 (by decide +kernel) j h (by omega)

end Kern.Neuner
