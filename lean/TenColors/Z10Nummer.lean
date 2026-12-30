/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.Z10Muster
import TenColors.Z10Dreier

open Finset
namespace Kern.ZN.Z10
variable {k : ℕ} {c : Finset (Fin 32) → Fin k} {P L H : Finset (Fin k)}
    {X U R V : Finset (Fin 32)} {a : Fin k} {x : Fin 32}

theorem nummer (n : V.card = 6) (ne : x ∉ V) :
    ∃ φ : Fin 7 ↪ Fin 32, Tafel.sechs.map φ = V ∧ univ.map φ = insert x V := by
  let W := insert x V
  have v : W.card = 7 := by unfold W; rw [card_insert_of_notMem ne,n]
  let e := (equivFinOfCardEq v).symm
  let t : ↥W := ⟨x,mem_insert_self _ _⟩
  let g := (Equiv.swap (e.symm t) 6).trans e
  let φ := g.toEmbedding.trans (Function.Embedding.subtype (fun y => y ∈ W))
  have sp : φ 6 = x := by
    change (e ((Equiv.swap (e.symm t) 6) 6)).val = x
    rw [Equiv.swap_apply_right,Equiv.apply_symm_apply]
  have sub (j) : φ j ∈ W := (g j).property
  refine ⟨φ,eq_of_subset_of_card_le ?_ ?_,eq_of_subset_of_card_le ?_ ?_⟩
  · intro j m
    obtain ⟨i,u,rfl⟩ := mem_map.mp m
    refine (mem_insert.mp (sub i)).resolve_left ?_
    intro z
    have := φ.injective (z.trans sp.symm)
    subst i
    exact (by decide : (6 : Fin 7) ∉ Tafel.sechs) u
  · rw [card_map,n];decide
  · intro j m
    obtain ⟨i,_,rfl⟩ := mem_map.mp m
    exact sub i
  · rw [card_map,card_univ,Fintype.card_fin];exact v.le

structure Eng (c : Finset (Fin 32) → Fin k) (P L H : Finset (Fin k))
    (R U : Finset (Fin 32)) (a : Fin k) : Prop extends Paar c P L H R a 2 where
  ru : R ⊆ U
  u : U.card = 8
  frei : ∀ t ∈ Namen c R L a, ¬ Weg c H U t
  knapp : ∀ F ⊆ fach R U 6, (∀ V ∈ F, Weg c H V a) → F.card ≤ 8

theorem Paar.eng_gleich (h : Paar c P L H R a 2) (g : Gleich c X a) (big : 11 ≤ X.card) :
    ∃ U, Eng c P L H R U a ∧ U \ R ⊆ X := by
  obtain ⟨W,t,u,n⟩ := exists_subsuperset_card_eq (show R ⊆ R ∪ X from subset_union_left)
    (show R.card ≤ 11 by rw [h.r];decide)
    (big.trans (card_le_card (show X ⊆ R ∪ X from subset_union_right)))
  have eq (V) (s : V ⊆ W) : V \ R ⊆ X :=
    fun _ m => (mem_union.mp (u (s (mem_sdiff.mp m).1))).resolve_left (mem_sdiff.mp m).2
  obtain ⟨U,m,w,l⟩ := h.eng_elf t n (by
    intro V b
    obtain ⟨p,q,d⟩ := im.mp b
    have y : (V \ R).card = 6 := by rw [card_sdiff_of_subset p,d,h.r]
    exact weg_alt h.st h.ma (sperre_mono sdiff_subset ((g.sub (eq V q)).sperrt y.ge)))
  obtain ⟨p,q,d⟩ := im.mp m
  exact ⟨U,⟨h,p,d,w,l⟩,eq U q⟩

namespace Eng
variable (h : Eng c P L H R U a)
include h
theorem sechs : (U \ R).card = 6 := by rw [card_sdiff_of_subset h.ru,h.u,h.r]

theorem klein {φ : Fin 7 ↪ Fin 32} (eq : Tafel.sechs.map φ = U \ R)
    {e : Tafel.Teil} (em : e ∈ Tafel.sechs.powersetCard 2) :
    e.map φ ⊆ U ∧ U \ e.map φ ∈ fach R U 6 := by
  obtain ⟨s,r⟩ := mem_powersetCard.mp em
  have sub : e.map φ ⊆ U \ R := by rw [← eq]; exact map_subset_map.mpr s
  obtain ⟨t,d⟩ := subset_sdiff.mp sub
  exact ⟨t,im.mpr ⟨subset_sdiff.mpr ⟨h.ru,d.symm⟩,sdiff_subset,
    by rw [card_sdiff_of_subset t,card_map,r,h.u]⟩⟩

theorem sieben {φ : Fin 7 ↪ Fin 32} (eq : Tafel.sechs.map φ = U \ R) :
    ∃ G ⊆ Tafel.sechs.powersetCard 2, 7 ≤ G.card ∧
      ∀ e ∈ G, ¬ Weg c H (U \ e.map φ) a := by
  classical
  let D := Tafel.sechs.powersetCard 2
  let f (e : Tafel.Teil) := U \ e.map φ
  let p (e : Tafel.Teil) := Weg c H (f e) a
  let F := D.filter p
  have b : (F.image f).card ≤ 8 := by
    apply h.knapp
    · intro V m
      obtain ⟨e,z,rfl⟩ := mem_image.mp m
      exact (h.klein eq (mem_filter.mp z).1).2
    intro V m
    obtain ⟨e,z,rfl⟩ := mem_image.mp m
    exact (mem_filter.mp z).2
  have inj : Set.InjOn f ↑F := by
    intro e em d dm v
    have l := (h.klein eq (mem_filter.mp em).1).1
    have r := (h.klein eq (mem_filter.mp dm).1).1
    apply map_injective φ
    rw [← Finset.sdiff_sdiff_eq_self l,show U \ e.map φ = U \ d.map φ from v,Finset.sdiff_sdiff_eq_self r]
  rw [card_image_of_injOn inj] at b
  refine ⟨D.filter (fun e => ¬ p e),filter_subset _ _,?_,fun _ m => (mem_filter.mp m).2⟩
  have z := card_filter_add_card_filter_not (s := D) p
  rw [show D.card = 15 by decide] at z
  unfold F at b
  omega
end Eng
end Kern.ZN.Z10
