/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.DrittBaumA
import SevenColors.DrittBaumB
import SevenColors.DrittBaumC
import SevenColors.DrittBaumD
import SevenColors.DrittBaumE
import SevenColors.DrittAlpha

/-! # The search on eleven points (generated) -/

namespace Kern.Elfer

/-- One list more, with its length evaluated. -/
theorem glied {C : Zehner.Tab} {l : List Nat} {r : List (List Nat)} {n k : Nat}
    (h : folge C l n = true) (c : l.length = k) (g : kette C r (n + k)) : kette C (l :: r) n :=
  ⟨h, c ▸ g⟩

/-- All patterns are refuted. -/
theorem gesamt : kette codes [
  daten0, daten1, daten2, daten3, daten4, daten5, daten6, daten7, daten8, daten9, daten10, daten11,
  daten12, daten13, daten14, daten15, daten16, daten17, daten18, daten19, daten20, daten21,
  daten22, daten23, daten24, daten25, daten26, daten27, daten28, daten29, daten30, daten31,
  daten32, daten33, daten34, daten35, daten36, daten37, daten38, daten39, daten40, daten41,
  daten42, daten43, daten44, daten45, daten46, daten47, daten48, daten49, daten50, daten51,
  daten52, daten53] 0 :=
  glied gut0 (k := 96) (by decide +kernel) <|
  glied gut1 (k := 119) (by decide +kernel) <|
  glied gut2 (k := 149) (by decide +kernel) <|
  glied gut3 (k := 126) (by decide +kernel) <|
  glied gut4 (k := 141) (by decide +kernel) <|
  glied gut5 (k := 117) (by decide +kernel) <|
  glied gut6 (k := 133) (by decide +kernel) <|
  glied gut7 (k := 114) (by decide +kernel) <|
  glied gut8 (k := 104) (by decide +kernel) <|
  glied gut9 (k := 119) (by decide +kernel) <|
  glied gut10 (k := 151) (by decide +kernel) <|
  glied gut11 (k := 166) (by decide +kernel) <|
  glied gut12 (k := 105) (by decide +kernel) <|
  glied gut13 (k := 111) (by decide +kernel) <|
  glied gut14 (k := 131) (by decide +kernel) <|
  glied gut15 (k := 129) (by decide +kernel) <|
  glied gut16 (k := 111) (by decide +kernel) <|
  glied gut17 (k := 132) (by decide +kernel) <|
  glied gut18 (k := 116) (by decide +kernel) <|
  glied gut19 (k := 81) (by decide +kernel) <|
  glied gut20 (k := 87) (by decide +kernel) <|
  glied gut21 (k := 90) (by decide +kernel) <|
  glied gut22 (k := 138) (by decide +kernel) <|
  glied gut23 (k := 111) (by decide +kernel) <|
  glied gut24 (k := 140) (by decide +kernel) <|
  glied gut25 (k := 117) (by decide +kernel) <|
  glied gut26 (k := 132) (by decide +kernel) <|
  glied gut27 (k := 161) (by decide +kernel) <|
  glied gut28 (k := 151) (by decide +kernel) <|
  glied gut29 (k := 117) (by decide +kernel) <|
  glied gut30 (k := 115) (by decide +kernel) <|
  glied gut31 (k := 99) (by decide +kernel) <|
  glied gut32 (k := 112) (by decide +kernel) <|
  glied gut33 (k := 124) (by decide +kernel) <|
  glied gut34 (k := 80) (by decide +kernel) <|
  glied gut35 (k := 86) (by decide +kernel) <|
  glied gut36 (k := 142) (by decide +kernel) <|
  glied gut37 (k := 117) (by decide +kernel) <|
  glied gut38 (k := 172) (by decide +kernel) <|
  glied gut39 (k := 155) (by decide +kernel) <|
  glied gut40 (k := 149) (by decide +kernel) <|
  glied gut41 (k := 148) (by decide +kernel) <|
  glied gut42 (k := 154) (by decide +kernel) <|
  glied gut43 (k := 166) (by decide +kernel) <|
  glied gut44 (k := 156) (by decide +kernel) <|
  glied gut45 (k := 24) (by decide +kernel) <|
  glied gut46 (k := 19) (by decide +kernel) <|
  glied gut47 (k := 23) (by decide +kernel) <|
  glied gut48 (k := 33) (by decide +kernel) <|
  glied gut49 (k := 28) (by decide +kernel) <|
  glied gut50 (k := 27) (by decide +kernel) <|
  glied gut51 (k := 44) (by decide +kernel) <|
  glied gut52 (k := 48) (by decide +kernel) <|
  glied gut53 (k := 69) (by decide +kernel) <|
  trivial

/-- **No such colouring.** -/
theorem nicht_elf : Dritt.KeinElf := fun _ E =>
  anfang E (by
    have := kette_wahr (n := 0) (by simp) gesamt 5984 (by decide +kernel)
    rwa [show Zehner.code codes 5984 = 0 by decide +kernel] at this)

end Kern.Elfer
