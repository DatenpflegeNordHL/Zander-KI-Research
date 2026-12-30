/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNG26
import TenColors.ZNFeld

open Finset
namespace Kern.ZN
def Lokal21 : Prop := ¬ ∃ f B, Feld f B

namespace G26
theorem Data.local21 {k : ℕ} {c : Finset (Fin 26) → Fin k} {P L H : Finset (Fin k)}
    (h : Data c P L H) (g : Geschlossen c P L H) : ∃ f B, Feld f B :=
  feld21 (by decide) h.st h.l4 h.s1 h.old (h.vierer g) (h.sechser g) h.bad

theorem from21 (ng : Lokal21)
    (four : Stufe 8 22 3 4 1) (six : Stufe 7 20 2 4 1) : Innen 9 26 4 1 := by
  intro k c P L H st cp cl ch cs old _
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < L.card)
  obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < H.card)
  let c' := fun X => if X = ∅ then x else if X = univ then y else c X
  have eq : ∀ X, Offen X → c' X = c X := fun X h => by simp [c',h.1,h.2]
  have g : Geschlossen c' P L H :=
    st.schliessen eq (by simpa [c'] using hx) (by simpa [c'] using hy)
  have st' : System c' P L H :=
    ⟨g.teilL,g.teilH,fun X _ => g.farben X trivial,
      fun X Y _ _ e b => g.frei X Y trivial trivial e (b.mono fun _ a => ⟨trivial,a.2⟩),
      fun X _ a b => g.unten X trivial a (b.mono fun _ z => ⟨trivial,z.2⟩),
      fun X _ a b => g.oben X trivial a (b.mono fun _ z => ⟨trivial,z.2⟩),
      fun i a b z => g.beide i a b (z.mono fun _ _ => trivial)⟩
  exact ng (Data.local21 (c := c') (P := P) (L := L) (H := H)
    ⟨st',cp,cl,ch,cs,fun X o b => by rw [eq X o];exact old X o b,four,six⟩ g)
end G26
namespace V28
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem Data.local21 {k : ℕ} {c : Finset (Fin 28) → Fin k} {P L H : Finset (Fin k)}
    (h : Data c P L H) (g : Geschlossen c P L H) : ∃ f B, Feld f B :=
  feld21 (by decide) h.st h.l4 h.s1 h.old (h.vierer g) (h.sechser g) h.bad

theorem result21 (ng : Lokal21)
    (b2 : Aus 7 18 3 5 2) (b3 : Aus 7 18 3 5 3)
    (c3 : Aus 9 20 5 6 3) (e2 : Aus 8 22 3 5 2)
    (four : Stufe 9 24 3 5 1) (p2 : Aus 10 26 5 5 2) : Aus 10 28 4 5 1 := by
  have B (s : ℕ) : Aus 7 18 3 5 s := by
    rcases (by omega : s=1 ∨ s=2 ∨ s=3 ∨ s=0 ∨ 3<s) with rfl|rfl|rfl|rfl|big
    · exact p18_0_2_4_1
    · exact b2
    · exact b3
    · exact .leer (by decide)
    · exact .leer (by omega)
  have e1 : Aus 8 22 3 5 1 :=
    D2 (d := 20) (by decide) (by decide) 2 (by decide)
      ⟨fun _ => pad c3,fun _ => p20_0_3_4_1⟩
      ⟨fun _ => b2,fun _ => B 1⟩
      ⟨fun _ => small16_2,fun _ => small16_1⟩
  intro k c P L H st cp cl ch cs
  obtain ⟨c',g,st'⟩ := schliesse st (by omega) (by omega) (by omega)
  have pair : Stufe 10 26 4 5 1 := ⟨fun _ => p2, fun _ => small26_1⟩
  exact ng (Data.local21 (c := c') (P := P) (L := L) (H := H)
    ⟨st',cp,cl,ch,cs,st'.schutz (by rw [cp,cl,ch,cs]; exact pair),B,four,
      ⟨fun _ => e2,fun _ => e1⟩⟩ g)
end V28

theorem neun_lokal21 (ng : Lokal21) : ∀ s, Aus 9 30 3 3 s :=
  neun_eins (G26.from21 ng)
theorem neun_aus_lokal21 (ng : Lokal21) :
    IsLeast (dimensionen 9 5) 36 ∧ IsLeast (dimensionen 9 6) 36 :=
  neun (neun_lokal21 ng)
end Kern.ZN
