/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.Z10Klasse

open Finset
namespace Kern.ZN.Z10

theorem positiv (s : ℕ) (pos : 0 < s) : Aus 10 32 4 3 s := by
  apply Aus.dual
  intro k c P L H st cp cl ch cs
  obtain ⟨f,g,u⟩ := schliesse st (by omega) (by omega) (by omega)
  have h : Start f P L H := ⟨u,cp,cl,ch⟩
  have le : s ≤ 3 := by
    have := card_le_card (show L ∩ H ⊆ L from inter_subset_left)
    omega
  have ex : (L \ H).card = 3-s := by rw [Diff,cl,cs]
  obtain ⟨V,l,t⟩ := rein g
  have old (x) (m : x ∈ V) : f {x} ∈ L \ H := mem_sdiff.mpr
    ⟨h.ein x,fun b => t _ (singleton_subset_iff.mpr m) (singleton_nonempty x)
      (mem_inter.mpr ⟨h.ein x,b⟩)⟩
  obtain ⟨a,_,X,x,big,same⟩ := klasse_gross old
    (show (L \ H).card * 10 < V.card by omega)
  obtain ⟨Y,y,v⟩ := exists_subset_card_eq (show 9 ≤ X.card by omega)
  have r : StufenRegel f L H := by
    apply regel u (by decide) (by omega)
    intro i p q
    rw [cp,cl,ch,cs]
    rcases (by omega : i = 1 ∨ i = 2) with rfl|rfl
    · exact ⟨fun _ => (p93 _).dual,fun _ => (p93 _).dual⟩
    exact ⟨fun _ => (p82 _).dual,fun _ => (p82 _).dual⟩
  have z := g.mind_drei r v
    (fun U m w => t U (m.trans (y.trans x)) (card_pos.mp (by omega)))
    (fun _ m w => h.innen same big (m.trans y) w)
  omega

theorem zwei_oben : Aus 10 32 4 3 2 := positiv _ (by decide)
theorem eins_oben : Aus 10 32 4 3 1 := positiv _ (by decide)
end Kern.ZN.Z10
