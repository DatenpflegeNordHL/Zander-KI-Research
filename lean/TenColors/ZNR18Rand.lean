/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNZwoelf

open Finset
namespace Kern.ZN.R18
variable {k : ℕ} {c : Finset (Fin 18) → Fin k} {P L H : Finset (Fin k)} {f : Fin k}

structure Data (c : Finset (Fin 18) → Fin k) (P L H : Finset (Fin k)) (f : Fin k) : Prop where
  st : System c P L H
  g : Geschlossen c P L H
  cp : P.card = 9
  cl : L.card = 6
  ch : H.card = 6
  cs : (L ∩ H).card = 4
  hf : P \ (L ∪ H) = {f}
  old : ∀ X, Offen X → X.card ≤ 2 → c X ∈ L
  high : ∀ X, Offen X → X.card ≤ 2 → dual c X ∈ H
  four : Stufe 8 14 5 6 4

theorem Data.flip (h : Data c P L H f) : Data (dual c) P H L f :=
  ⟨h.st.spiegel,h.g.dual,h.cp,h.ch,h.cl,by rw [inter_comm,h.cs],
   by rw [union_comm,h.hf],h.high,by rw [dual_dual];exact h.old,h.four⟩

theorem Data.cap (h : Data c P L H f) {V : Finset (Fin 18)} (v : 14 ≤ V.card)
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
  have l := schutz (n := 14) h.st (singleton_subset_iff.mpr ha)
    (show Offen S from offen_iff.mpr (by omega)) (by omega) (by simpa using off)
    (by rw [h.cp,h.cl,h.ch,h.cs,card_singleton]; exact h.four)
  exact off ⟨S,Subset.refl _,col S (Subset.refl _) (by omega) l⟩

abbrev O := Equiv.Perm (Fin 18)
def rev (p : O) := p.trans Fin.revPerm

theorem rev_rev (p : O) : rev (rev p) = p := by ext i; simp [rev]

theorem cut_rev (p : O) (i : ℕ) (_hi : i ≤ 18) : cut (rev p) i = (cut p (18-i))ᶜ := by
  ext j
  simp [mem_cut,rev,Fin.rev]
  omega

end Kern.ZN.R18
