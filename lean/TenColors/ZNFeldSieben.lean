/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNFeldMittel

open Finset
namespace Kern.ZN.Feld
open Neuner
variable {f : Bild21} {B : Finset Stelle21} {A : Fin 3}

theorem sperrt {X : Stelle21} (x : 3 ≤ X.card) {t : Fin 3} (big : 6 ≤ anz f X t) :
    GesperrtAlle f t X := by
  obtain ⟨F,u,s⟩ := exists_subset_card_eq
    (s := (X.powersetCard 2).filter fun z => f z = some t) big
  have p {Q} (m : Q ∈ F) := mem_powersetCard.mp (mem_filter.mp (u m)).1
  refine ⟨F,s,fun Q m => ?_,fun Q m R n ne a =>
    ne (eq_of_subset_of_card_le a (by rw [(p m).2,(p n).2]))⟩
  have := (p m).2
  exact ⟨(mem_filter.mp (u m)).2,fun e => by rw [e,card_empty] at this;omega,
    Finset.ssubset_iff_subset_ne.mpr ⟨(p m).1,fun e => by rw [e] at this;omega⟩⟩

theorem siebenwahl (h : Feld f B) {X : Stelle21} (x : X.card = 7) :
    ∃ V : Stelle21, V.card = 16 ∧ X ⊆ V ∧ ∀ Y ∈ B, ¬ Y ⊆ V := by
  obtain ⟨D,s,_,d⟩ := exists_subsuperset_card_eq (subset_univ X)
    (by omega : X.card ≤ 8) (by simp [Punkt])
  obtain ⟨i,u,v⟩ : ∃ i ∉ D, insert i D ∉ B := by
    by_contra! no
    have e : Dᶜ.image (fun i => insert i D) ⊆ B := by
      intro Y y
      obtain ⟨i,m,rfl⟩ := mem_image.mp y
      exact no i (mem_compl.mp m)
    have b := (card_le_card e).trans h.few
    rw [card_image_of_injOn,card_compl,d,show Fintype.card Punkt = 21 by simp [Punkt]] at b
    · omega
    intro i hi j _ t
    change insert i D = insert j D at t
    exact (mem_insert.mp (show i ∈ insert j D by rw [← t];simp)).resolve_right (mem_compl.mp hi)
  obtain ⟨V,a,b,c⟩ := h.auswahl (by rw [card_insert_of_notMem u,d]) v
  exact ⟨V,a,(s.trans (subset_insert i D)).trans b,c⟩

theorem zusatz (h : Feld f B) {X : Stelle21} (x : X.card = 7) (i : Fin 3) :
    ∃ Y : Stelle21, Y.card = 9 ∧ Y ∉ B ∧ X ⊆ Y ∧ anz f X i < anz f Y i := by
  obtain ⟨V,v,s,c⟩ := h.siebenwahl x
  obtain ⟨a,m⟩ := card_pos.mp (by omega : 0 < X.card)
  let D := insert a (V \ X)
  have dv : D ⊆ V := insert_subset (s m) sdiff_subset
  have d : D.card = 10 := by
    rw [show D = insert a (V \ X) from rfl,card_insert_of_notMem
      (show a ∉ V \ X from fun n => (mem_sdiff.mp n).2 m),card_sdiff_of_subset s,v,x]
  let e : Fin 10 ↪ Punkt := (D.orderEmbOfFin d).toEmbedding
  have ed (Y : Finset (Fin 10)) : Y.map e ⊆ D := fun z b => by
    obtain ⟨j,_,rfl⟩ := mem_map.mp b
    exact D.orderEmbOfFin_mem d j
  obtain ⟨Q,_,q,u⟩ := Kern.zehn (h.ziehe e (fun Y b t => c _ b ((t.trans (ed _)).trans dv)))
    (X := univ) (by simp) i
  have q2 : (Q.map e).card = 2 := by rw [card_map,q]
  have no : ¬ Q.map e ⊆ X := by
    intro z
    have small : Q.map e ⊆ {a} := by
      intro j n
      rcases mem_insert.mp (ed _ n) with rfl|b
      · exact mem_singleton_self _
      exact False.elim ((mem_sdiff.mp b).2 (z n))
    have := card_le_card small
    rw [q2,card_singleton] at this
    omega
  obtain ⟨Y,l,r,y⟩ := exists_subsuperset_card_eq (union_subset s ((ed Q).trans dv))
    ((card_union_le _ _).trans (by omega : X.card+(Q.map e).card ≤ 9)) (by omega)
  have xy : X ⊆ Y := subset_union_left.trans l
  refine ⟨Y,y,fun b => c _ b r,xy,?_⟩
  unfold anz
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset_filter _ (powersetCard_mono xy),fun a => ?_⟩
  have z : Q.map e ∈ (Y.powersetCard 2).filter (fun z => f z = some i) :=
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_union_right.trans l,q2⟩,u⟩
  rw [← a] at z
  exact no (mem_powersetCard.mp (mem_filter.mp z).1).1

theorem sieben (h : Feld f B) (maj : ∀ X : Stelle21, X.card = 9 → X ∉ B → Mehr f X A)
    {X : Stelle21} (x : X.card = 7) : 6 ≤ anz f X A := by
  have lo (i : Fin 3) (n : i ≠ A) : anz f X i ≤ 11 := by
    obtain ⟨Y,y,b,_,l⟩ := h.zusatz x i
    have := (maj _ y b).2 i n
    omega
  have both (i j : Fin 3) (n : i ≠ A) (m : j ≠ A) (p : i ≠ j) (b : 6 ≤ anz f X i) :
      anz f X j ≤ 4 := by
    obtain ⟨Y,y,d,xy,l⟩ := h.zusatz x j
    obtain ⟨t,tb⟩ := h.neun _ y d
    have b1 := b.trans (anz_mono xy i)
    have b2 := (maj _ y d).1
    have b3 : anz f Y t ≤ 5 := by
      by_contra r
      exact tb (sperrt (by omega) (by omega))
    have a1 : t ≠ i := fun e => by rw [e] at b3;omega
    have a2 : t ≠ A := fun e => by rw [e] at b3;omega
    have e : t = j := by omega
    rw [e] at b3
    omega
  have s : 21 ≤ anz f X 0 + anz f X 1 + anz f X 2 := by
    have c : (X.powersetCard 2).card = 21 := by rw [card_powersetCard,x];rfl
    refine c.ge.trans ?_
    unfold anz
    refine le_trans (card_le_card fun Q hQ => ?_)
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    have q := (mem_powersetCard.mp hQ).2
    obtain ⟨t,ht⟩ := h.klein Q (by intro e;rw [e,card_empty] at q;omega) q.le
    simp only [mem_union,mem_filter]
    match t with
    | 0 => exact .inl (.inl ⟨hQ,ht⟩)
    | 1 => exact .inl (.inr ⟨hQ,ht⟩)
    | 2 => exact .inr ⟨hQ,ht⟩
  have total (i j : Fin 3) (ni : i ≠ A) (nj : j ≠ A) (p : i ≠ j) :
      anz f X i + anz f X j ≤ 15 := by
    have := lo i ni
    have := lo j nj
    have := both i j ni nj p
    have := both j i nj ni p.symm
    omega
  match A with
  | 0 => have := total 1 2 (by decide) (by decide) (by decide);omega
  | 1 => have := total 0 2 (by decide) (by decide) (by decide);omega
  | 2 => have := total 0 1 (by decide) (by decide) (by decide);omega

theorem grenze (h : Feld f B) :
    ∃ A, 122 ≤ anz f univ A ∧ ∀ X, f X = some A → X.card ≤ 6 := by
  obtain ⟨A,m,_,b⟩ := h.mittel
  refine ⟨A,b,fun X e => ?_⟩
  by_contra! big
  obtain ⟨Y,s,y⟩ := exists_subset_card_eq (by omega : 7 ≤ X.card)
  exact h.sperre _ _ (sperrt (by omega) ((h.sieben m y).trans (anz_mono s A))) e
end Kern.ZN.Feld
