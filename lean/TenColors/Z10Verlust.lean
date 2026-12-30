/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.Z10U1

open Finset
namespace Kern.ZN.Z10
variable {d n k : ℕ} {c : Finset (Fin d) → Fin k} {P L H D J : Finset (Fin k)}
    {X Y R : Finset (Fin d)} {a : Fin k}

def Weg (c : Finset (Fin d) → Fin k) (H : Finset (Fin k)) (X : Finset (Fin d)) (a : Fin k) :=
  a ∉ H ∧ ∀ Y, Offen Y → X ⊆ Y → c Y ≠ a

theorem Weg.mono (h : Weg c H X a) (s : X ⊆ Y) : Weg c H Y a :=
  ⟨h.1,fun U o m => h.2 U o (s.trans m)⟩

theorem weg_alt (st : System c P L H) (m : a ∈ L) (sp : Sperre c X a) : Weg c H X a :=
  ⟨st.gesperrt_einseitig m sp,fun _ o s => st.gesperrt m sp o s⟩

theorem weg_paar (st : System c P L H) (o : Offen R)
    (sp : Sechs c (c R) fun U => Offen U ∧ R ⊂ U ∧ U ⊂ X) : Weg c H X (c R) :=
  ⟨fun h => st.oben R o h (sp.mono fun _ u => ⟨u.1,u.2.1⟩),fun Y y s eq =>
    st.frei R Y o y eq.symm (sp.mono fun _ u => ⟨u.1,u.2.1,u.2.2.trans_subset s⟩)⟩

theorem weg_stufe (st : System c P L H) (o : Offen X) (size : d = X.card + n)
    (lo : ∀ t ∈ J, t ∈ L ∨ ∃ g, Offen g ∧ c g = t ∧ g ⊆ X)
    (sub : D ⊆ J) (weg : ∀ t ∈ D, Weg c H X t)
    (step : ∀ s, Aus (P.card-D.card) n (J.card-D.card+1) H.card s) : c X ∈ J := by
  by_contra neu
  have jp : J ⊆ P := by
    intro t ht
    rcases lo t ht with m|⟨g,og,rfl,_⟩
    · exact st.teilL m
    exact st.farben g og
  have ex (Y) (oy : Offen Y) (s : X ⊆ Y) : c Y ∈ P \ D :=
    mem_sdiff.mpr ⟨st.farben Y oy,fun h => (weg _ h).2 Y oy s rfl⟩
  obtain ⟨_,_,_,z⟩ := st.intervall (n := n) (L' := insert (c X) (J \ D)) (H' := H)
    (P' := P \ D) (subset_univ X) (by rwa [card_univ,Fintype.card_fin])
    (insert_subset (ex X o Subset.rfl) (sdiff_subset_sdiff jp (Subset.refl D)))
    (fun t m => mem_sdiff.mpr ⟨st.teilH m,fun u => (weg t u).1 m⟩)
    (fun Y a b => ⟨offen_zwischen a b,ex Y (offen_zwischen a b) a.subset⟩)
    (fun _ m => (mem_insert.mp m).elim (fun h => .inr ⟨X,o,h.symm,Subset.rfl⟩)
      (fun h => lo _ (mem_sdiff.mp h).1)) (fun _ m => .inl m)
  exact step _ k _ _ _ _ z (card_sdiff_of_subset (sub.trans jp))
    (by rw [card_insert_of_notMem (fun m => neu (mem_sdiff.mp m).1),card_sdiff_of_subset sub])
    rfl rfl

theorem weg_rest (st : System c P L H) (pos : 0 < X.card) (size : X.card+n ≤ d)
    (sub : D ⊆ P) (an : Anker (P.card-D.card) H.card n) :
    ∃ t ∈ D, ¬ Weg c H X t := by
  by_contra! all
  have small : n ≤ Xᶜ.card := by rw [card_compl,Fintype.card_fin];omega
  obtain ⟨U,ux,u⟩ := exists_subset_card_eq small
  obtain ⟨e,out,top,_⟩ := koordinaten (n := n) (empty_subset U) (by rw [u,card_empty];omega)
  have inn (z : Finset (Fin n)) : ∅ ∪ z.map e ⊆ Xᶜ :=
    ((hebung_sub out).mpr (subset_univ z)).trans (top.subset.trans ux)
  have off (z : Finset (Fin n)) (z0 : z ≠ ∅) : Offen (∅ ∪ z.map e) := by
    refine ⟨by simpa using z0,fun eq => ?_⟩
    have := card_le_card (inn z)
    rw [eq,card_univ,card_compl,Fintype.card_fin] at this
    omega
  apply an k (teil (Kern.dual c) ∅ e) (P \ D) H _ (card_sdiff_of_subset sub) rfl
  apply st.spiegel.teilwuerfel out (fun _ m => mem_sdiff.mpr
    ⟨st.teilH m,fun h => (all _ h).1 m⟩) _ (fun _ m => .inl m)
  intro z nz
  have o := off z nz
  have s : X ⊆ (∅ ∪ z.map e)ᶜ := by
    intro i hi
    exact mem_compl.mpr (fun h => mem_compl.mp (inn z h) hi)
  exact ⟨o,mem_sdiff.mpr ⟨st.farben _ o.compl,fun m => (all _ m).2 _ o.compl s rfl⟩⟩
end Kern.ZN.Z10
