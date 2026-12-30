/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNM20
import TenColors.ZNZ18Ende
import TenColors.ZNZBaum

open Finset
namespace Kern.ZN.M20
variable {k : ℕ} {c : Finset (Fin 20) → Fin k} {P L H : Finset (Fin k)} {f : Fin k}

structure Rand (c : Finset (Fin 20) → Fin k) (P L H : Finset (Fin k)) : Prop where
  st : System c P L H
  g : Geschlossen c P L H
  cp : P.card = 10
  cl : L.card = 6
  ch : H.card = 7
  cs : (L ∩ H).card = 4
  old : ∀ X, Offen X → X.card ≤ 2 → c X ∈ L
  four : Stufe 9 16 5 7 4

theorem Rand.cap (h : Rand c P L H) {V : Finset (Fin 20)} (v : 14 ≤ V.card)
    (hit : c V ∈ L \ H) : False := by
  let C := insert (c V) (L ∩ H)
  have no : c V ∉ L ∩ H := fun m => (mem_sdiff.mp hit).2 (mem_inter.mp m).2
  have C5 : C.card = 5 := by unfold C; rw [card_insert_of_notMem no,h.cs]
  have CL : C ⊆ L := insert_subset (mem_sdiff.mp hit).1 inter_subset_left
  have size : (L \ C).card = 1 := by rw [card_sdiff_of_subset CL,h.cl,C5]
  obtain ⟨a,eq⟩ := card_eq_one.mp size
  have ha : a ∈ L \ H := by
    obtain ⟨l,n⟩ := mem_sdiff.mp (show a ∈ L \ C by rw [eq];simp)
    exact mem_sdiff.mpr ⟨l,fun m => n (mem_insert_of_mem (mem_inter.mpr ⟨l,m⟩))⟩
  let D := univ.filter (fun X => X ⊂ V ∧ 2 ≤ X.card ∧ c X ∈ C)
  have thin (t) (ht : t ∈ C) (s : Sechs c t (· ∈ D)) : False := by
    rcases mem_insert.mp ht with rfl|u
    · exact h.g.unten V trivial (mem_sdiff.mp hit).1
        (s.mono fun _ z => ⟨trivial,(mem_filter.mp z).2.1⟩)
    · exact h.g.beide t (mem_inter.mp u).1 (mem_inter.mp u).2 (s.mono fun _ _ => trivial)
  obtain ⟨K,kd,le,_,deckt⟩ := zwei8_minimal D C (fun _ hx => (mem_filter.mp hx).2.2.2) thin
  obtain ⟨S,sv,s4,frei⟩ := schluss_frei K (fun _ hx => (mem_filter.mp (kd hx)).2.2.1)
    3 V (by omega)
  have col (X) (xs : X ⊆ S) (x2 : 2 ≤ X.card) (m : c X ∈ L) : c X = a := by
    refine mem_singleton.mp (show c X ∈ ({a} : Finset _) from eq ▸ (show c X ∈ L \ C from ?_))
    refine mem_sdiff.mpr ⟨m,fun u => ?_⟩
    have := card_le_card xs
    obtain ⟨Y,hy,yx⟩ := deckt X (mem_filter.mpr ⟨mem_univ _,echt (xs.trans sv) (by omega),x2,u⟩)
    exact frei Y hy (yx.trans xs)
  have off : ¬ PreisLebt c a S := by
    refine h.g.sperre (mem_sdiff.mp ha).1 (Q := fun _ => True) ?_
    refine sechs_ebene (r := 2) (F := powersetCard 2 S)
      (by rw [card_powersetCard,s4];decide) ?_ (fun _ m => (mem_powersetCard.mp m).2)
    intro X hx
    obtain ⟨xs,x2⟩ := mem_powersetCard.mp hx
    exact ⟨col X xs x2.ge (h.old _ (offen_iff.mpr (by omega)) x2.le),echt xs (by omega),trivial⟩
  have l := schutz (n := 16) h.st (singleton_subset_iff.mpr ha)
    (show Offen S from offen_iff.mpr (by omega)) (by omega) (by simpa using off)
    (by rw [h.cp,h.cl,h.ch,h.cs,card_singleton]; exact h.four)
  exact off ⟨S,Subset.refl _,col S (Subset.refl _) (by omega) l⟩

theorem result (fourteen : Aus 10 14 8 8 7) : Aus 10 20 6 7 4 := by
  have four : Stufe 9 16 5 7 4 :=
    ⟨fun _ => g16 (innen (d := 12) ⟨fun _ => zwoelfB.dual,fun _ => zwoelfA.dual⟩ G14.result),
      fun _ => p16_0_2_3_4⟩
  have a : Aus 10 16 7 8 6 :=
    D1 (d := 14) (by decide) (by decide) (by decide)
      ⟨fun _ => fourteen, fun _ => k10_14⟩ ⟨fun _ => zwoelfB, fun _ => zwoelfA⟩
  have step : Stufe 10 18 6 7 4 :=
    ⟨fun _ => innen (d := 16) ⟨fun _ => a.dual,fun _ => Z16.result.dual⟩ Z18.result,
      fun _ => Q18X3.result⟩
  intro k c P L H st cp cl ch cs
  obtain ⟨d,g,s⟩ := schliesse st (by omega) (by omega) (by omega)
  have old := s.schutz (by rw [cp,cl,ch,cs];exact step)
  have r : Rand d P L H := ⟨s,g,cp,cl,ch,cs,old,four⟩
  have one : (P \ (H ∪ L)).card = 1 := by
    rw [card_sdiff_of_subset (union_subset st.teilH st.teilL),union_comm]
    have := card_union_add_card_inter L H
    omega
  obtain ⟨f,hf⟩ := card_eq_one.mp one
  refine Data.exclude (c := dual d) (P := P) (L := H) (H := L) (f := f)
    ⟨s.spiegel,ch,cl,by rw [inter_comm,cs],hf,?_,?_⟩
  · intro X _ hit
    by_contra l
    exact r.cap (V := Xᶜ) (by rw [card_compl,Fintype.card_fin];omega) hit
  intro X o l
  exact old Xᶜ o.compl (by rw [card_compl,Fintype.card_fin];omega)
end Kern.ZN.M20
