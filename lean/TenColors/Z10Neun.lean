/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.Z10Sperre
import TenColors.Z10Basis

open Finset
namespace Kern.ZN.Z10
variable {k d : ℕ} {c : Finset (Fin d) → Fin k} {P L H : Finset (Fin k)}
    {X Y : Finset (Fin d)} {a b z : Fin k}

theorem neun_sieben (sz : X.card = 9) (nz : ¬ Sperre c X z) :
    ∃ Y ⊆ X, Y.card = 7 ∧ c Y ≠ z ∧ (farbe c (Y.powersetCard 2) z).card ≤ 2 := by
  let E := farbe c (X.powersetCard 2) z
  have g : Eins8Graph X E := graph (filter_subset _ _)
  have f : E.card ≤ 5 := wenig nz (by decide : 0 < 2) (by omega) (Subset.refl _)
  obtain ⟨Y,u,ne⟩ := auswahl nz (by decide : 0 < 7) (by omega) (gut_rang sz) (von_neun g f sz)
  obtain ⟨s,v⟩ := mem_powersetCard.mp (gut_rang (r := 7) sz u)
  refine ⟨Y,s,v,ne,le_trans (card_le_card ?_) (show (treffer E Y).card ≤ 2 from
    by have := bedingung u;omega)⟩
  intro U m
  obtain ⟨e,eq⟩ := mem_filter.mp m
  obtain ⟨r,w⟩ := mem_powersetCard.mp e
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨r.trans s,w⟩,eq⟩,r⟩

/-- On the ranks 2, 5, 7, 9. -/
theorem neun_lokal {D : Finset (Fin k)} (sz : X.card = 9) (drei : D.card = 3)
    (pair : ∀ U ⊆ X, U.card = 2 → c U ∈ D)
    (five : ∀ U ⊆ X, U.card = 5 → ∀ i ∈ D, Sperre c U i → c U ∈ D ∧ c U ≠ i)
    (seven : ∀ U ⊆ X, U.card = 7 → ∀ i ∈ D, ∀ j ∈ D, i ≠ j →
      Sperre c U i → Sperre c U j → c U ∈ D ∧ c U ≠ i ∧ c U ≠ j)
    (nine : ¬ (∀ i ∈ D, Sperre c X i)) : False := by
  push Not at nine
  obtain ⟨z,mz,nz⟩ := nine
  obtain ⟨Y,s,v,ne,f⟩ := neun_sieben sz nz
  have y : ¬ Sperre c Y z := fun h => nz (sperre_mono s h)
  obtain ⟨a,b,ab,h⟩ := card_eq_two.mp (show (D.erase z).card = 2 by
    rw [card_erase_of_mem mz,drei])
  have eq : D = {a,b,z} := by
    have := insert_erase mz
    rw [h] at this
    rw [← this]
    ext i
    simp [or_comm,or_left_comm]
  have ma : a ∈ D := by rw [eq];simp
  have mb : b ∈ D := by rw [eq];simp
  have dis (i) (mi : i ∈ D) : i = a ∨ i = b ∨ i = z := by simpa [eq] using mi
  have p (U) (u : U ⊆ Y) (r : U.card = 2) := dis _ (pair U (u.trans s) r)
  by_cases n : Sperre c Y b
  · have na : ¬ Sperre c Y a := by
      intro q
      obtain ⟨m,l,r⟩ := seven Y s v a ma b mb ab q n
      exact ne (((dis _ m).resolve_left l).resolve_left r)
    refine sieben_fuenf (a := b) v na y ?_ f ?_
    · intro U u r
      exact (p U u r).elim (fun l => .inr (.inl l))
        (fun h => h.imp_right Or.inr)
    intro U u r h
    obtain ⟨m,l⟩ := five U (u.trans s) r b mb h
    exact (dis _ m).imp_right (fun k => k.resolve_left l)
  refine sieben_fuenf v n y p f ?_
  intro U u r h
  obtain ⟨m,l⟩ := five U (u.trans s) r a ma h
  exact (dis _ m).resolve_left l

theorem D3 {p s h d : ℕ} (dim : 9 < d+2) (hi : 0 < h) (few : 5 * s < 4*(d+2)-80)
    (pair : Stufe p d (s+3) h s) (five : Stufe (p-1) (d-3) (s+2) h s)
    (seven : Stufe (p-2) (d-5) (s+1) h s) (nine : Stufe (p-3) (d-7) s h s) :
    Aus p (d+2) (s+3) h s := by
  intro k c P L H st cp cl ch cs
  obtain ⟨f,g,u⟩ := schliesse st (by omega) (by omega) (by omega)
  obtain ⟨X,x9,clean,_⟩ := g.marken (n := 8) ∅ (by simp)
    (by rw [cs,card_empty,Nat.add_zero];exact few)
  have ex : (L \ H).card = 3 := by rw [Diff,cl,cs]; omega
  have inside {Y} (s : Y ⊆ X) (r : 2 ≤ Y.card) (m : f Y ∈ L) : f Y ∈ L \ H :=
    mem_sdiff.mpr ⟨m,fun h => clean Y s r (mem_inter.mpr ⟨m,h⟩)⟩
  refine neun_lokal (c := f) x9 ex ?_ ?_ ?_ ?_
  · intro Y y r
    exact inside y r.ge (u.schutz (by rw [cp,cl,ch,cs]; exact pair) Y
      (offen_iff.mpr (by omega)) r.le)
  · intro Y y r i mi a
    have m := (mem_sdiff.mp mi).1
    have o : Offen Y := offen_iff.mpr (by omega)
    refine ⟨inside y (by omega) (alt (n := d-3) u (singleton_subset_iff.mpr m) o (by omega) ?_ ?_),
      u.gesperrt m a o Subset.rfl⟩
    · intro j h
      rw [mem_singleton.mp h]
      exact a
    rw [card_singleton,cp,cl,ch,cs,show s+3-1=s+2 by omega]
    exact five
  · intro Y y r i mi j mj ij a b
    have m := (mem_sdiff.mp mi).1
    have l := (mem_sdiff.mp mj).1
    have o : Offen Y := offen_iff.mpr (by omega)
    refine ⟨inside y (by omega)
      (alt (n := d-5) u (insert_subset m (singleton_subset_iff.mpr l)) o (by omega) ?_ ?_),
      u.gesperrt m a o Subset.rfl,u.gesperrt l b o Subset.rfl⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl|e
      · exact a
      rw [mem_singleton.mp e]
      exact b
    rw [card_pair ij,cp,cl,ch,cs,show s+3-2=s+1 by omega]
    exact seven
  · intro all
    have o : Offen X := offen_iff.mpr (by omega)
    have m : f X ∈ L \ H := inside Subset.rfl (by omega)
      (alt (n := d-7) u sdiff_subset o (by omega) all
        (by rw [ex,cp,cl,ch,cs,Nat.add_sub_cancel];exact nine))
    exact u.gesperrt (mem_sdiff.mp m).1 (all _ m) o Subset.rfl rfl
end Kern.ZN.Z10
