/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNBaum

open Finset
namespace Kern.ZN.R22
variable {k : ℕ} {c : Finset (Fin 22) → Fin k} {P L H : Finset (Fin k)}

structure Data (c : Finset (Fin 22) → Fin k) (P L H : Finset (Fin k)) : Prop where
  st : System c P L H
  g : Geschlossen c P L H
  cp : P.card = 9
  cl : L.card = 5
  ch : H.card = 5
  cs : (L ∩ H).card = 2
  old : ∀ X, Offen X → X.card ≤ 2 → c X ∈ L
  high : ∀ X, Offen X → X.card ≤ 2 → dual c X ∈ H
  four : Stufe 8 18 4 5 2
  six : Stufe 7 16 3 5 2

theorem Data.flip (h : Data c P L H) : Data (dual c) P H L :=
  ⟨h.st.spiegel,h.g.dual,h.cp,h.ch,h.cl,by rw [inter_comm,h.cs],h.high,
    by rw [dual_dual]; exact h.old,h.four,h.six⟩

theorem Data.avoid (h : Data c P L H) {D : Finset (Fin k)} {S : Finset (Fin 22)}
    (sub : D ⊆ L \ H) (sz : S.card = 2 * D.card + 2)
    (cnt : D.card = 1 ∨ D.card = 2) (no : ∀ i ∈ D, ¬ PreisLebt c i S) :
    c S ∈ L ∧ c S ∉ D := by
  refine ⟨schutz (n := 22-S.card) h.st sub (offen_iff.mpr (by omega)) (by omega) no ?_,
    fun m => no _ m (PreisLebt.selbst _ _)⟩
  rw [h.cp,h.cl,h.ch,h.cs,sz]
  rcases cnt with e|e
  · rw [e]; exact h.four
  · rw [e]; exact h.six

theorem Data.cap (h : Data c P L H) {V : Finset (Fin 22)} (v : V.card = 19)
    (hit : c V ∈ L \ H) : False := by
  let C := insert (c V) (L ∩ H)
  have notT : c V ∉ L ∩ H := fun m => (mem_sdiff.mp hit).2 (mem_inter.mp m).2
  have C3 : C.card = 3 := by unfold C; rw [card_insert_of_notMem notT,h.cs]
  have CL : C ⊆ L := insert_subset (mem_sdiff.mp hit).1 inter_subset_left
  have sz : (L \ C).card = 2 := by rw [card_sdiff_of_subset CL,h.cl,C3]
  obtain ⟨A,B,ab,eq⟩ := card_eq_two.mp sz
  have AB : ({A,B} : Finset _) ⊆ L \ H := by
    rw [← eq]
    intro i hi
    obtain ⟨l,n⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨l,fun m => n (mem_insert_of_mem (mem_inter.mpr ⟨l,m⟩))⟩
  have choice {i} (il : i ∈ L) (n : i ∉ C) : i = A ∨ i = B := by
    simpa [eq] using (show i ∈ L \ C from mem_sdiff.mpr ⟨il,n⟩)
  have swap {i j} (ij : ({i,j} : Finset (Fin k)) = {A,B})
      (S : Finset (Fin 22)) (s4 : S.card = 4) (n : c S ∉ C)
      (all : ∀ U ⊆ S, U.card = 2 → c U = i) : c S = j := by
    have li := AB (show i ∈ ({A,B} : Finset _) by rw [← ij]; simp)
    have no : ¬ PreisLebt c i S := by
      refine h.g.sperre (mem_sdiff.mp li).1 (Q := fun _ => True) ?_
      refine sechs_ebene (r := 2) (F := powersetCard 2 S)
        (by rw [card_powersetCard,s4]; decide) ?_ (fun _ m => (mem_powersetCard.mp m).2)
      intro U hu
      obtain ⟨us,u2⟩ := mem_powersetCard.mp hu
      exact ⟨all U us u2,echt us (by omega),trivial⟩
    obtain ⟨l,ne⟩ := h.avoid (singleton_subset_iff.mpr li) (by rw [s4,card_singleton])
      (by simp) (by simpa using no)
    have m : c S ∈ ({i,j} : Finset _) := by rw [ij,← eq]; exact mem_sdiff.mpr ⟨l,n⟩
    simp only [mem_insert,mem_singleton] at m ne
    exact m.resolve_left ne
  let T := (V.powersetCard 2).filter fun X => c X ∈ L ∩ H
  have small : T.card ≤ 5 * (L ∩ H).card := by
    refine card_le_mul_card_image_of_maps_to (f := c) (fun X hx => (mem_filter.mp hx).2) 5 ?_
    intro i hi
    by_contra! big
    apply h.g.beide _ (mem_inter.mp hi).1 (mem_inter.mp hi).2
    exact sechs_ebene (r := 2) big (fun X x => ⟨(mem_filter.mp x).2,trivial⟩)
      fun X x => (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp x).1).1).2
  rw [h.cs] at small
  have cover (x) (hx : x ∈ V) : 10 ≤ T.card ∧ ∀ X ∈ T, x ∉ X := by
    let R := V.erase x
    have R18 : R.card = 18 := by unfold R; rw [card_erase_of_mem hx,v]
    have z : Zwei8Lok c C A B R := by
      refine ⟨R18,C3,?_,?_,fun S _ => swap rfl S,fun S _ => swap (pair_comm B A) S,?_⟩
      · intro t ht b
        rcases mem_insert.mp ht with rfl | m
        · apply h.g.unten V trivial (mem_sdiff.mp hit).1
          refine b.mono fun Y hy => ⟨trivial,echt (hy.1.trans (erase_subset _ _)) ?_⟩
          have := hy.2
          omega
        · exact h.g.beide t (mem_inter.mp m).1 (mem_inter.mp m).2 (b.mono fun _ _ => trivial)
      · intro U _ u2 n
        exact choice (h.old U (offen_iff.mpr (by omega)) u2.le) n
      · intro S _ s6 aa bb
        have no (i) (hi : i ∈ ({A,B} : Finset _)) : ¬ PreisLebt c i S := by
          have l := (mem_sdiff.mp (AB hi)).1
          simp only [mem_insert,mem_singleton] at hi
          rcases hi with rfl|rfl
          · exact h.g.sperre l aa
          · exact h.g.sperre l bb
        obtain ⟨l,n⟩ := h.avoid AB (by rw [s6,card_pair ab]) (by rw [card_pair ab]; simp) no
        by_contra m
        exact n (by simp [choice l m])
    have big := z.zehn (W := c V) (mem_insert_self _ _)
    have sub : ((R.powersetCard 2).filter fun U => c U ∈ C ∧ c U ≠ c V) ⊆ T := by
      intro U hu
      obtain ⟨ur,cc,ne⟩ := mem_filter.mp hu
      obtain ⟨us,u2⟩ := mem_powersetCard.mp ur
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨us.trans (erase_subset _ _),u2⟩,
        (mem_insert.mp cc).resolve_left ne⟩
    have equal := eq_of_subset_of_card_le sub (small.trans big)
    refine ⟨big.trans (card_le_card sub),?_⟩
    intro X hX m
    have := (mem_powersetCard.mp (mem_filter.mp (equal.symm ▸ hX
      : X ∈ ((R.powersetCard 2).filter fun U => c U ∈ C ∧ c U ≠ c V))).1).1
    exact notMem_erase x V (this m)
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < V.card)
  have empty : T = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro X hX
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp (mem_filter.mp hX).1
    obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < X.card)
    exact (cover y (sub hy)).2 X hX hy

  have many := (cover x hx).1
  rw [empty,card_empty] at many
  omega
end Kern.ZN.R22
