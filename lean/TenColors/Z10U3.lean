/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.Z10U3B11
import TenColors.Z10U3B10
import TenColors.Z10U3B9
import TenColors.Z10U3B8
import TenColors.Z10U3B7
import TenColors.Z10U3B6
import TenColors.Z10U3B5
import TenColors.Z10U3B4
import TenColors.Z10U3B3
import TenColors.Z10U3B2
import TenColors.Z10U3B1
import TenColors.Z10U3B0
import TenColors.ZNStufen

open Finset
namespace Kern.ZN.Z10
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem p19_776 : Aus 10 19 7 7 6 :=
  D1 (d := 17) (by decide) (by decide) (by decide)
    ⟨fun _ => (p17_787).dual, fun _ => (p17_786).dual⟩
    ⟨fun _ => pad (p15_888), fun _ => pad (p15_887)⟩

theorem p21_675 : Aus 10 21 6 7 5 :=
  D1 (d := 19) (by decide) (by decide) (by decide)
    ⟨fun _ => p19_776, fun _ => p19_775⟩
    ⟨fun _ => pad (p17_787), fun _ => pad (p17_786)⟩

theorem p23_665 : Aus 10 23 6 6 5 :=
  D1 (d := 21) (by decide) (by decide) (by decide)
    ⟨fun _ => (p21_676).dual, fun _ => (p21_675).dual⟩
    ⟨fun _ => pad (p19_777), fun _ => pad (p19_776)⟩

theorem p25_565 : Aus 10 25 5 6 5 :=
  D0 (d := 23) (by decide) (by decide) (by decide) (by decide)
    ⟨fun _ => p23_666, fun _ => p23_665⟩

theorem p27_555 : Aus 10 27 5 5 5 :=
  D0 (d := 25) (by decide) (by decide) (by decide) (by decide)
    ⟨fun e => by omega, fun _ => (p25_565).dual⟩

theorem p23_664 : Aus 10 23 6 6 4 :=
  D2 (d := 21) (by decide) (by decide) 2 (by decide)
    ⟨fun _ => (p21_675).dual, fun _ => (p21_674).dual⟩
    ⟨fun _ => pad (p19_776), fun _ => pad (p19_775)⟩
    ⟨fun _ => pad (pad (p17_787)), fun _ => pad (pad (p17_786))⟩

theorem p25_564 : Aus 10 25 5 6 4 :=
  D1 (d := 23) (by decide) (by decide) (by decide)
    ⟨fun _ => p23_665, fun _ => p23_664⟩
    ⟨fun _ => pad (p21_676), fun _ => pad (p21_675)⟩

theorem p27_554 : Aus 10 27 5 5 4 :=
  D1 (d := 25) (by decide) (by decide) (by decide)
    ⟨fun _ => (p25_565).dual, fun _ => (p25_564).dual⟩
    ⟨fun _ => pad (p23_666), fun _ => pad (p23_665)⟩

theorem p29_454 : Aus 10 29 4 5 4 :=
  D0 (d := 27) (by decide) (by decide) (by decide) (by decide)
    ⟨fun _ => p27_555, fun _ => p27_554⟩

theorem p25_563 : Aus 10 25 5 6 3 :=
  D2 (d := 23) (by decide) (by decide) 3 (by decide)
    ⟨fun _ => p23_664, fun _ => p23_663⟩
    ⟨fun _ => pad (p21_675), fun _ => pad (p21_674)⟩
    ⟨fun _ => pad (pad (p19_686)), fun _ => pad (pad (p19_685))⟩

theorem p27_553 : Aus 10 27 5 5 3 :=
  D2 (d := 25) (by decide) (by decide) 3 (by decide)
    ⟨fun _ => (p25_564).dual, fun _ => (p25_563).dual⟩
    ⟨fun _ => pad (p23_665), fun _ => pad (p23_664)⟩
    ⟨fun _ => pad (pad (p21_676)), fun _ => pad (pad (p21_675))⟩

theorem p29_453 : Aus 10 29 4 5 3 :=
  D1 (d := 27) (by decide) (by decide) (by decide)
    ⟨fun _ => p27_554, fun _ => p27_553⟩
    ⟨fun _ => pad (p25_565), fun _ => pad (p25_564)⟩

theorem p31_443 : Aus 10 31 4 4 3 :=
  D1 (d := 29) (by decide) (by decide) (by decide)
    ⟨fun _ => (p29_454).dual, fun _ => (p29_453).dual⟩
    ⟨fun _ => pad (p27_555), fun _ => pad (p27_554)⟩

theorem p31_444 : Aus 10 31 4 4 4 :=
  D0 (d := 29) (by decide) (by decide) (by decide) (by decide)
    ⟨fun e => by omega, fun _ => (p29_454).dual⟩

end Kern.ZN.Z10
