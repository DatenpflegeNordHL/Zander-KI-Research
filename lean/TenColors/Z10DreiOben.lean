/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.Z10U3
import TenColors.Z10Drei

open Finset
namespace Kern.ZN.Z10
variable {k : ℕ} {c : Finset (Fin 32) → Fin k} {P L H : Finset (Fin k)}

theorem erste {s : ℕ} (st : System c P L H) (cp : P.card = 10) (cl : L.card = 3)
    (ch : H.card = 4) (cs : (L ∩ H).card = s)
    (lo : Aus 10 31 4 4 s) (hi : Aus 10 31 4 4 (s+1))
    (X : Finset (Fin 32)) (one : X.card = 1) : c X ∈ L := by
  apply alt (n := 31) (D := ∅) st (empty_subset _) (offen_iff.mpr (by omega))
    (by omega) (by simp)
  rw [card_empty,Nat.sub_zero,Nat.sub_zero,cp,cl,ch,cs]
  exact ⟨fun _ => hi,fun _ => lo⟩

theorem drei_oben : Aus 10 32 4 3 3 := by
  apply Aus.dual
  intro k c P L H st cp cl ch cs
  have eq : L ∩ H = L := eq_of_subset_of_card_le inter_subset_left (by omega)
  have short := st.antikette (univ.powersetCard 1) (by
    intro x hx
    have e := (mem_powersetCard.mp hx).2
    exact ⟨offen_iff.mpr (by omega),eq.symm ▸ erste st cp cl ch cs p31_443 p31_444 x e⟩)
    (fun _ x _ y xy => eq_of_subset_of_card_le xy
      (by rw [(mem_powersetCard.mp x).2,(mem_powersetCard.mp y).2]))
  rw [cs,card_powersetCard,card_univ,Fintype.card_fin,Nat.choose_one_right] at short
  omega
end Kern.ZN.Z10
