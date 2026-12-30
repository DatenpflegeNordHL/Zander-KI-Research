/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.L21Zwang
import TenColors.L21End11
import TenColors.L21End12

open Finset
namespace Kern.ZN.L21
open Neuner
noncomputable section
open scoped Classical
set_option maxHeartbeats 1400000
variable {f : Bild21} {E : Finset Stelle21} {a b c : Fin 3} {X Y S T : Stelle21}

def Fuenfer (f : Bild21) (b : Fin 3) : Prop :=
  ∀ Y : Stelle21, Y.card = 5 → 6 ≤ anz f Y b → 8 ≤ anz f Y b

namespace Test
theorem ausschluss (r : Rahmen f E a b c) (x : X.card = 9) (gut : X ∉ E)
    {k : ℕ} (big : 6 ≤ k) (p : BAus k 0 0) (eq : anz f X b = k)
    (u : k = 11 → anz f X a ≤ 20) (v : k = 11 → Fuenfer f b) : False := by
  obtain ⟨e,im,mx⟩ := maximal f b x
  subst X
  have sm : Neuner.zahl (ab f e) c voll ≤ 5 := by
    rw [voll_anz]
    exact r.klein9 x gut (by omega)
  have size7 {t : ℕ} (l : t < 36) : ((univ \ Neuner.paar t).map e).card = 7 := by
    rw [card_map,card_sdiff_of_subset (subset_univ _),paar_card t l]
    simp
  have rr : Regeln k (ab f e) a b c := by
    refine ⟨?_,mx,by rwa [voll_anz],?_,?_,?_,?_,fun _ l => zwang_aus r e sm l,
      ende_aus r e gut (by omega)⟩
    · intro t l
      exact r.drei (by rw [card_map,paar_card t l])
    · rwa [voll_anz]
    · intro j t l
      rw [auf_anz _ _ _ (auf5 t l)]
      exact v j _ (by rw [card_map,k5 t l])
    · intro t l
      rw [auf_anz _ _ _ (auf7 t l)]
      exact r.gross7 (size7 l)
    · intro t l
      rw [auf_anz _ _ _ (auf7 t l),auf_anz _ _ _ (auf7 t l)]
      exact r.klein7 (size7 l)
  exact p rr (by intro i h;simp at h) (by intro i _ _;simp)
end Test

theorem Rahmen.elf (r : Rahmen f E a b c) (x : X.card = 9) (gut : X ∉ E) :
    anz f X b ≤ 11 := by
  have := (r.maj _ x gut).2 b r.ab.symm
  by_contra! h
  exact Test.ausschluss r x gut (by decide : 6 ≤ 12) Test.ende12 (by omega)
    (by intro;contradiction) (by intro;contradiction)

theorem Rahmen.acht (r : Rahmen f E a b c) (x : X.card ≤ 8) :
    anz f X b ≤ 11 := by
  obtain ⟨Y,s,y,w⟩ := erweitere r.feld x
  exact (anz_mono s _).trans (r.elf y w)

theorem Rahmen.zehn (r : Rahmen f E a b c) (v : Fuenfer f b)
    (x : X.card = 9) (gut : X ∉ E) (u : anz f X a ≤ 20) :
    anz f X b ≤ 10 := by
  have := r.elf x gut
  by_contra! h
  exact Test.ausschluss r x gut (by decide : 6 ≤ 11) Test.ende11 (by omega) (fun _ => u) (fun _ => v)

theorem dicht_aus_fuenf (h : Feld f E)
    (v : ∀ a b c, Rahmen f E a b c → Fuenfer f b) : ∃ a, Dicht f E a := by
  obtain ⟨a,m⟩ := h.mehrheit
  obtain ⟨b,c,p,q,s⟩ := zwei_farben a
  have r : Rahmen f E a b c := ⟨h,m,p,q,s⟩
  have t : Rahmen f E a c b := ⟨h,m,q,p,s.symm⟩
  refine ⟨a,h,fun X x gut => ?_⟩
  by_contra! low
  have z := r.deckung X
  rw [x,show Nat.choose 9 2 = 36 from rfl] at z
  have := r.zehn (v a b c r) x gut (by omega)
  have := t.zehn (v a c b t) x gut (by omega)
  have := r.klein9 x gut (by omega)
  omega
