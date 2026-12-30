/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNG14

open Finset
namespace Kern.ZN.M19
abbrev S := Fin 7
def r (s : S) := if s.val = 0 then 15 else if s.val ≤ 3 then 14+s.val else 11+s.val
def mode (s : S) := if s.val = 0 then 0 else if s.val ≤ 3 then 1 else 2
theorem r_bounds (s : S) : 15 ≤ r s ∧ r s ≤ 17 := by unfold r; split_ifs <;> omega
def tag (u : W) (s : S) : Prop :=
  ∀ i, r s ≤ i → i ≤ 17 → u i = if i = r s then mode s else 0
theorem uniq {s t : S} {u : W} (a : tag u s) (b : tag u t) : s = t := by
  have cmp (i j : S) (x : tag u i) (y : tag u j) : r i ≤ r j := by
    by_contra! h
    have e := (x _ le_rfl (r_bounds i).2).symm.trans (y _ h.le (r_bounds i).2)
    rw [ite_eq_left rfl,ite_eq_right (by omega : r i ≠ r j)] at e
    have := (r_bounds j).1
    unfold mode at e; unfold r at h; split_ifs at * <;> omega
  have h := le_antisymm (cmp s t a b) (cmp t s b a)
  have e := (a _ le_rfl (r_bounds s).2).symm.trans (b _ h.ge (r_bounds s).2)
  rw [ite_eq_left rfl,ite_eq_left h] at e
  exact (by decide +kernel : ∀ i j : S, r i = r j → mode i = mode j → i = j) s t h e

variable {k : ℕ} {c : Finset (Fin 19) → Fin k} {P L H : Finset (Fin k)} {f : Fin k}

abbrev O := Equiv.Perm (Fin 19)
structure Data (c : Finset (Fin 19) → Fin k) (P L H : Finset (Fin k)) (f : Fin k) : Prop where
  st : System c P L H
  cl : L.card = 5
  ch : H.card = 2
  cs : (L ∩ H).card = 1
  hf : P \ (L ∪ H) = {f}
  cap : ∀ X, Offen X → c X ∈ H \ L → 14 ≤ X.card

def typ (c : Finset (Fin 19) → Fin k) (L H : Finset (Fin k)) (f : Fin k) (p : O) (i : ℕ) :=
  if c (cut p i) = f then 2 else if c (cut p i) ∈ L \ H then 1 else (0 : ℕ)

theorem Data.exists_tag (_h : Data c P L H f) (p : O) : ∃ s, tag (typ c L H f p) s := by
  let u := typ c L H f p
  let B := insert 14 ((Icc 15 17).filter (fun i => u i ≠ 0))
  have ne : B.Nonempty := ⟨14,mem_insert_self _ _⟩
  let q := B.max' ne
  have z (i : ℕ) (l : 15 ≤ i) (a : q < i) (b : i ≤ 17) : u i = 0 := by
    by_contra m
    exact a.not_ge (le_max' B i (mem_insert_of_mem (mem_filter.mpr ⟨mem_Icc.mpr ⟨l,b⟩,m⟩)))
  rcases mem_insert.mp (max'_mem B ne) with eq|m
  · change q = 14 at eq
    refine ⟨0,fun i l b => ?_⟩
    rw [show mode 0 = 0 by rfl,ite_self]
    change 15 ≤ i at l
    exact z i l (by omega) b
  obtain ⟨l,b⟩ := mem_Icc.mp (mem_filter.mp m).1
  change 15 ≤ q at l
  change q ≤ 17 at b
  have u0 : u q ≠ 0 := (mem_filter.mp m).2
  suffices ∃ s, r s = q ∧ mode s = u q by
    obtain ⟨s,e,g⟩ := this
    refine ⟨s,fun i lo hi => ?_⟩
    rw [e] at lo ⊢
    split
    · next a => subst i; exact g.symm
    · exact z i (by omega) (by omega) hi
  unfold u typ at u0 ⊢
  split_ifs at u0 ⊢
  · refine ⟨⟨q-11,by omega⟩,?_⟩
    simp only [r,mode]; split_ifs <;> omega
  · next _ a =>
    refine ⟨⟨q-14,by omega⟩,?_⟩
    simp only [r,mode]; split_ifs <;> omega
  · contradiction

noncomputable def Data.key (h : Data c P L H f) (p : O) := (h.exists_tag p).choose
theorem Data.info (h : Data c P L H f) {p : O} {s : S} (e : h.key p = s) :
    tag (typ c L H f p) s := e ▸ (h.exists_tag p).choose_spec
theorem Data.locality (h : Data c P L H f) {p q : O} {s : S} (e : h.key p = s)
    (eq : ∀ i, r s ≤ i → i ≤ 17 → cut p i = cut q i) : h.key q = s := by
  refine uniq (h.info (p := q) rfl) ?_
  intro i l u
  have a := h.info e i l u
  unfold typ at a ⊢
  rwa [eq i l u] at a

theorem Data.avoid (h : Data c P L H f) : f ∉ L ∪ H :=
  (mem_sdiff.mp (show f ∈ P \ (L ∪ H) by rw [h.hf];simp)).2
theorem Data.atA (h : Data c P L H f) {p : O} {s : S} (e : h.key p = s) (a : mode s = 1) :
    cut p (r s) ∈ group c (L \ H) := by
  have b := h.info e _ le_rfl (r_bounds s).2
  have := r_bounds s
  rw [ite_eq_left rfl,a] at b
  refine mem_group.mpr ⟨offen_iff.mpr (by rw [cut_size _ _ (by omega)];omega),?_⟩
  unfold typ at b
  split_ifs at b <;> first | assumption | contradiction
theorem Data.allowed (h : Data c P L H f) {p : O} {s : S} (e : h.key p = s)
    {i : ℕ} (a : cut p i ∈ group c (L \ H)) (u : i ≤ 19) (hi : i ≤ 17) :
    i ≤ 19 ∧ (i < r s ∨ (i = r s ∧ mode s = 1)) := by
  have m := (mem_group.mp a).2
  refine ⟨u,?_⟩
  by_cases b : i < r s
  · exact .inl b
  have ne : c (cut p i) ≠ f := fun eq => h.avoid (mem_union_left _ (eq ▸ (mem_sdiff.mp m).1))
  have v := h.info e i (by omega) hi
  rw [typ,ite_eq_right ne,ite_eq_left m] at v
  split at v <;> grind
end Kern.ZN.M19
