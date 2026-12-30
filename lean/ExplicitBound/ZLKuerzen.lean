/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLLoeschen

open Finset
namespace ZL
variable {d k b I D H : ℕ} {X Y U W : Finset (Fin d)} {c : Finset (Fin d) → Fin k}
  {a : Fin k} {x : Fin d} {E : Finset (Finset (Fin d))} {A B : Finset (Fin k)}

theorem fremd_mono (c : Finset (Fin d) → Fin k) (s : X ⊆ U) (t : B ⊆ A) :
    fremd c A X ⊆ fremd c B U := by
  intro e he
  obtain ⟨h,n⟩ := mem_filter.mp he
  obtain ⟨g,i⟩ := mem_powersetCard.mp h
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨g.trans s,i⟩,fun p => n (t p)⟩

theorem fremd_sub (c : Finset (Fin d) → Fin k) (A : Finset (Fin k)) (X : Finset (Fin d)) :
    fremd c A X ⊆ X.powersetCard 2 := filter_subset _ _

namespace Kuerz
theorem innen (dach : Dach 3 H c U) (red : Kontakt c U x a W)
    (sub : E ⊆ fremd c {a} W) (aus : Deckel c E W D) (schwelle : W.card * H ≤ b^2) :
    ∃ G ⊆ E, Deckel c G W b ∧ 2*(E.card - G.card) ≤ W.card * D := by
  by_cases db : D ≤ b
  · exact ⟨E,Subset.rfl,fun x hx a => (aus x hx a).trans db,by simp⟩
  have uu := sub.trans (fremd_mono c red.sub (Subset.rfl))
  have p := sub.trans (fremd_sub _ _ _)
  have eg (y) (hy : y ∈ W) : Eingang Prod.snd (aktiv c E W b y) D :=
    fun a => (eingang _ _).trans (aus y hy a)
  have l := last_zwei dach red uu red.sub (innen_gegen p) aus eg schwelle
  obtain ⟨F,fe,h,le⟩ := doppelt c p b
  have r := last_zwei dach red (fe.trans uu) red.sub ((innen_gegen p).mono fe) (aus.mono fe)
    (fun y _ => einfach h y) schwelle
  obtain ⟨G,gf,dg,g⟩ := einzeln c F W b
  refine ⟨G,gf.trans fe,dg,?_⟩
  have f := card_le_card fe
  have g' := card_le_card gf
  have ls : 2*(E.card - G.card) ≤ last c E W b + last c F W b := by omega
  apply le_of_mul_le_mul_left _ (show 0 < D+b by omega)
  apply (Nat.mul_le_mul_left _ ls).trans
  rw [Nat.mul_add]
  exact (add_le_add l r).trans_eq (by ring)

theorem aussen (dach : Dach 3 H c U) (red : Kontakt c U x a Y)
    (sub : E ⊆ fremd c {a} U) (xu : X ⊆ U) (h : Gegen X Y E)
    (ein : Deckel c E Y I) (schwelle : Y.card * H ≤ b^2) :
    ∃ G ⊆ E, Deckel c G X b ∧ E.card - G.card ≤ Y.card * I := by
  obtain ⟨G,s,dg,le⟩ := einzeln c E X b
  exact ⟨G,s,dg,le.trans (last_einfach dach red sub xu h ein schwelle)⟩

theorem frei (dach : Dach 3 H c U) (sub : E ⊆ U.powersetCard 2) (xu : X ⊆ U)
    (h : Gegen X Y E) (ein : Deckel c E Y I) (schwelle : Y.card^2 * H ≤ b^3) :
    ∃ G ⊆ E, Deckel c G X b ∧ E.card - G.card ≤ 2 * Y.card * I := by
  obtain ⟨G,s,dg,le⟩ := einzeln c E X b
  exact ⟨G,s,dg,le.trans (last_drei dach sub xu h ein schwelle)⟩

end Kuerz
end ZL
