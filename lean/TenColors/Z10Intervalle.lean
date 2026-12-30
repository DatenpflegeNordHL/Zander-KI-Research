/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.Z10Verlust

open Finset
namespace Kern.ZN.Z10
variable {d n k r : ℕ} {c : Finset (Fin d) → Fin k} {P L H J : Finset (Fin k)}
    {X Y R : Finset (Fin d)} {a b : Fin k} {A : Finset (Finset (Fin d))}

def fach (R X : Finset (Fin d)) (r : ℕ) := (X.powersetCard r).filter (R ⊆ ·)
theorem im : Y ∈ fach R X r ↔ R ⊆ Y ∧ Y ⊆ X ∧ Y.card = r := by
  simp only [fach,mem_filter,mem_powersetCard,and_comm]

theorem fach_zahl (s : R ⊆ X) (l : R.card ≤ r) :
    (fach R X r).card = (X.card-R.card).choose (r-R.card) := by
  rw [← card_sdiff_of_subset s,← card_powersetCard]
  refine card_bij (fun Y _ => Y \ R) ?_ ?_ ?_
  · intro Y m
    obtain ⟨a,b,t⟩ := im.mp m
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff b (Subset.refl R),
      by rw [card_sdiff_of_subset a,t]⟩
  · intro Y my Z mz eq
    change Y \ R = Z \ R at eq
    rw [← sdiff_union_of_subset (im.mp my).1,eq,sdiff_union_of_subset (im.mp mz).1]
  · intro Z h
    obtain ⟨ss,v⟩ := mem_powersetCard.mp h
    have e : Disjoint Z R := disjoint_left.mpr fun _ m => (mem_sdiff.mp (ss m)).2
    refine ⟨Z ∪ R,im.mpr ⟨subset_union_right,union_subset (ss.trans sdiff_subset) s,
      by rw [card_union_of_disjoint e,v,Nat.sub_add_cancel l]⟩,?_⟩
    ext x
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_right h.2,fun h => ⟨.inl h,disjoint_left.mp e h⟩⟩

theorem fach_sub (s : X ⊆ Y) : fach R X r ⊆ fach R Y r := by
  intro U m
  obtain ⟨a,b,z⟩ := im.mp m
  exact im.mpr ⟨a,b.trans s,z⟩

theorem fach_le (st : System c P L H) (o : Offen R)
    (m : a ∈ insert (c R) L) (ns : ¬ Weg c H X a)
    (lo : R.card < r) (hi : r < X.card) (s : A ⊆ fach R X r) :
    (farbe c A a).card ≤ 5 := by
  by_contra! h
  apply ns
  have sp : Sechs c a fun U => Offen U ∧ R ⊂ U ∧ U ⊂ X := by
    refine sechs_ebene (r := r) h ?_ (fun _ m => (im.mp (s (mem_filter.mp m).1)).2.2)
    intro U u
    obtain ⟨p,t,z⟩ := im.mp (s (mem_filter.mp u).1)
    have a := echt p (by omega)
    have b := echt t (by omega)
    exact ⟨(mem_filter.mp u).2,offen_zwischen a b,a,b⟩
  rcases mem_insert.mp m with rfl|a
  · exact weg_paar st o sp
  exact weg_alt st a (sp.mono fun _ u => ⟨u.1,u.2.2⟩)

theorem deckung (all : ∀ U ∈ A, c U = a ∨ c U = b)
    {j m} (av : (farbe c A a).card ≤ j) (bv : (farbe c A b).card ≤ m) : A.card ≤ j+m := by
  have s : A ⊆ farbe c A a ∪ farbe c A b := by
    intro U h
    exact mem_union.mpr ((all U h).imp
      (fun z => mem_filter.mpr ⟨h,z⟩) (fun z => mem_filter.mpr ⟨h,z⟩))
  exact (card_le_card s).trans ((card_union_le _ _).trans (Nat.add_le_add av bv))

theorem abzug {α : Type} [DecidableEq α] (S T : Finset α) :
    S.card ≤ (S \ T).card + T.card := by
  have := card_sdiff_add_card_inter S T
  have := card_le_card (show S ∩ T ⊆ T from inter_subset_right)
  omega

end Kern.ZN.Z10
