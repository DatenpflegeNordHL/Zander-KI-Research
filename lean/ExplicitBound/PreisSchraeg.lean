/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.PreisBild

open Finset
namespace Kern
variable {d n k : ℕ} {c : Finset (Fin d) → Fin k} {P L H K : Finset (Fin k)}
  {S : Finset (Fin d)} {u : Fin k → Fin d} {t : Fin k} {v : Fin d}

def FuenfTreffer (c : Finset (Fin d) → Fin k) (t : Fin k) (S : Finset (Fin d))
    (v : Fin d) : Prop :=
  ∃ B : Finset (Finset (Fin d)), B.card = 5 ∧
    (∀ x ∈ B, c x = t ∧ v ∈ x ∧ x ⊆ insert v S) ∧ IsAntichain (· ⊆ ·) (B : Set (Finset (Fin d)))

theorem FuenfTreffer.nichtleer (f : FuenfTreffer c t S v) : S ≠ ∅ := by
  rintro rfl
  obtain ⟨B, size, mem, anti⟩ := f
  obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < B.card)
  obtain ⟨y, hy, ne⟩ := exists_mem_ne (s := B) (by omega) x
  exact anti hy hx ne ((mem y hy).2.2.trans (singleton_subset_iff.mpr (mem x hx).2.1))

theorem FuenfTreffer.sperrt (f : FuenfTreffer c t S v) (g : Geschlossen c P L H)
    (l : t ∈ L) {Z Y : Finset (Fin d)} (sz : S ⊆ Z) (zy : Z ⊆ Y)
    (vz : v ∉ Z) (vy : v ∈ Y) (cz : c Z = t) : c Y ≠ t := by
  intro cy
  obtain ⟨B, size, mem, anti⟩ := f
  have klein (x) (hx : x ∈ B) : ¬ S ⊆ x := by
    intro sx
    obtain ⟨y, hy, ne⟩ := exists_mem_ne (s := B) (by omega) x
    exact anti hy hx ne ((mem y hy).2.2.trans (insert_subset (mem x hx).2.1 sx))
  have no : Z ∉ B := fun hz => vz (mem Z hz).2.1
  apply g.unten Y trivial (cy.symm ▸ l)
  rw [cy]
  refine ⟨insert Z B, by rw [card_insert_of_notMem no, size], ?_, ?_⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact ⟨cz, trivial, zy, fun yz => vz (yz vy)⟩
    · exact ⟨(mem x hx).1, trivial, (mem x hx).2.2.trans (insert_subset vy (sz.trans zy)),
        fun yx => klein x hx ((sz.trans zy).trans yx)⟩
  · intro x hx y hy ne xy
    rcases mem_insert.mp (mem_coe.mp hx) with rfl | ha <;>
      rcases mem_insert.mp (mem_coe.mp hy) with rfl | hb
    · exact ne rfl
    · exact klein _ hb (sz.trans xy)
    · exact vz (xy (mem _ ha).2.1)
    · exact anti ha hb ne xy

private theorem abschluss (c : Finset (Fin d) → Fin k) (S : Finset (Fin d))
    (K : Finset (Fin k)) (u : Fin k → Fin d) :
    ∃ D : Finset (Fin d) → Finset (Fin k),
      (∀ X, D X ⊆ K) ∧ (∀ X Y, X ⊆ Y → D X ⊆ D Y) ∧
      (∀ X t, t ∈ D X → ∃ Z, S ⊆ Z ∧ Z ⊆ X ∪ (D X).image u ∧ u t ∉ Z ∧ c Z = t) ∧
      (∀ X, S ⊆ X → ∀ t ∈ K, c (X ∪ (D X).image u) = t → u t ∈ X ∪ (D X).image u) := by
  classical
  let ok (X : Finset (Fin d)) (B : Finset (Fin k)) :=
    ∀ t ∈ B, ∃ Z, S ⊆ Z ∧ Z ⊆ X ∪ B.image u ∧ u t ∉ Z ∧ c Z = t
  let D (X : Finset (Fin d)) := (K.powerset.filter (ok X)).biUnion id
  have mem (X t) : t ∈ D X ↔ ∃ B, B ⊆ K ∧ ok X B ∧ t ∈ B := by
    simp only [D, mem_biUnion, mem_filter, mem_powerset, id, and_assoc]
  have sub (X) : D X ⊆ K := by
    intro t ht
    obtain ⟨_, bk, _, h⟩ := (mem X t).mp ht
    exact bk h
  have valid (X) : ok X (D X) := by
    intro t ht
    obtain ⟨B, bk, hb, h⟩ := (mem X t).mp ht
    have bd : B ⊆ D X := fun s hs => (mem X s).mpr ⟨B, bk, hb, hs⟩
    obtain ⟨Z, sz, z, vz, eq⟩ := hb t h
    exact ⟨Z, sz, z.trans (union_subset_union (Subset.refl _) (image_mono u bd)), vz, eq⟩
  refine ⟨D, sub, ?_, valid, ?_⟩
  · intro X Y xy t ht
    refine (mem Y t).mpr ⟨D X, sub X, ?_, ht⟩
    intro s hs
    obtain ⟨Z, sz, z, vz, eq⟩ := valid X s hs
    exact ⟨Z, sz, z.trans (union_subset_union xy (Subset.refl _)), vz, eq⟩
  · intro X sx t ht eq
    by_contra no
    have le : X ∪ (D X).image u ⊆ X ∪ (insert t (D X)).image u :=
      union_subset_union (Subset.refl _) (image_mono u (subset_insert _ _))
    apply no
    apply mem_union_right
    apply mem_image_of_mem
    refine (mem X t).mpr ⟨insert t (D X), insert_subset ht (sub X), ?_, mem_insert_self _ _⟩
    intro s hs
    rcases mem_insert.mp hs with rfl | hs
    · exact ⟨_, sx.trans subset_union_left, le, no, eq⟩
    · obtain ⟨Z, sz, z, vz, hit⟩ := valid X s hs
      exact ⟨Z, sz, z.trans le, vz, hit⟩

structure Schraeg (c : Finset (Fin d) → Fin k) (L H K : Finset (Fin k))
    (S : Finset (Fin d)) (u : Fin k → Fin d) : Prop where
  rollen : K ⊆ L \ H
  inj : Set.InjOn u ↑K
  aussen : ∀ t ∈ K, u t ∉ S
  fuenf : ∀ t ∈ K, FuenfTreffer c t S (u t)

theorem Schraeg.bild (a : Schraeg c L H K S u) (g : Geschlossen c P L H) :
    ∃ n, d = n + S.card + K.card ∧
      ∃ e : Finset (Fin n) ↪o Finset (Fin d), (∀ x, S ⊆ e x) ∧ (∀ x, c (e x) ∉ K) := by
  let C := K.image u
  have dis : Disjoint S C := by
    refine disjoint_right.mpr ?_
    intro v hv
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hv
    exact a.aussen t ht
  have size : (S ∪ C).card = S.card + K.card := by
    rw [card_union_of_disjoint dis, show C.card = K.card from card_image_iff.mpr a.inj]
  have le := card_le_univ (S ∪ C)
  rw [Fintype.card_fin, size] at le
  let n := d - (S.card + K.card)
  have dim : d = n + S.card + K.card := by unfold n; omega
  obtain ⟨p, out, _, _⟩ := koordinaten (subset_univ (S ∪ C)) (n := n)
    (by rw [card_univ, Fintype.card_fin, size]; omega)
  obtain ⟨D, sub, mono, alt, neu⟩ := abschluss c S K u
  let X (z : Finset (Fin n)) := S ∪ z.map p
  let Y (z) := X z ∪ (D (X z)).image u
  have sub_iff (z w) : Y z ⊆ Y w ↔ z ⊆ w := by
    constructor
    · intro h i hi
      have m := h (mem_union_left _ (mem_union_right S (mem_map_of_mem p hi)))
      rcases mem_union.mp m with hx | hc
      · rcases mem_union.mp hx with hs | hw
        · exact (out i (mem_union_left _ hs)).elim
        · exact (mem_map' p).mp hw
      · exact (out i (mem_union_right S (image_mono u (sub (X w)) hc))).elim
    · intro h
      have x : X z ⊆ X w := union_subset_union (Subset.refl _) (map_subset_map.mpr h)
      exact union_subset_union x (image_mono u (mono _ _ x))
  let e : Finset (Fin n) ↪o Finset (Fin d) :=
    { toFun := Y
      inj' := fun {z w} h => Subset.antisymm ((sub_iff z w).mp (Eq.subset h))
        ((sub_iff w z).mp (Eq.subset h.symm))
      map_rel_iff' := sub_iff _ _ }
  refine ⟨n, dim, e, fun z => subset_union_left.trans subset_union_left, ?_⟩
  intro z ht
  let t := c (Y z)
  have tk : t ∈ K := ht
  have vy : u t ∈ Y z := neu (X z) subset_union_left t tk rfl
  have td : t ∈ D (X z) := by
    rcases mem_union.mp vy with hx | hc
    · rcases mem_union.mp hx with hs | hz
      · exact (a.aussen t tk hs).elim
      · obtain ⟨i, _, eq⟩ := mem_map.mp hz
        exact (out i (mem_union_right S (mem_image.mpr ⟨t, tk, eq.symm⟩))).elim
    · obtain ⟨s, hs, eq⟩ := mem_image.mp hc
      exact a.inj (sub _ hs) tk eq ▸ hs
  obtain ⟨Z, sz, zy, vz, cz⟩ := alt _ _ td
  exact (a.fuenf t tk).sperrt g (mem_sdiff.mp (a.rollen tk)).1 sz zy vz vy cz rfl

theorem Schraeg.abstieg (a : Schraeg c L H K S u) (g : Geschlossen c P L H)
    (lebt : Disjoint K (preisFehlt c L H S)) :
    ∃ (n : ℕ) (b : Finset (Fin n) → Fin k) (R A : Finset (Fin k)),
      d = n + S.card + K.card ∧ Geschlossen b R A H ∧
      R.card + (preisFehlt c L H S).card + K.card = P.card ∧
      A.card + (preisFehlt c L H S).card + K.card = L.card + (preisFrueh c L S).card := by
  obtain ⟨n, dim, e, ueber, weg⟩ := a.bild g
  let D := K ∪ preisFehlt c L H S
  have dl : D ⊆ L \ H := union_subset a.rollen sdiff_subset
  have no (x) : c (e x) ∉ D := by
    intro h
    rcases mem_union.mp h with hk | hf
    · exact weg x hk
    · exact (mem_sdiff.mp hf).2 (mem_image.mpr
        ⟨e x, mem_filter.mpr ⟨mem_univ _, ueber x⟩, rfl⟩)
  obtain ⟨st, pc, lc⟩ := g.bildpreis (ueber ∅) (Subset.refl _)
    (dl.trans (sdiff_subset_sdiff subset_union_left (Subset.refl _))) no
  have size : D.card = K.card + (preisFehlt c L H S).card := card_union_of_disjoint lebt
  exact ⟨n, _, _, _, dim, st, by omega, by omega⟩

theorem preis_schraeg (m : KleinsterPreisfehler c P L H) (ne : S ≠ ∅ ∨ K.Nonempty)
    (a : Schraeg c L H K S u) (lebt : Disjoint K (preisFehlt c L H S)) :
    2 * ((preisFehlt c L H S).card + (preisFrueh c L S).card) + K.card < S.card := by
  have pos : 0 < S.card := card_pos.mpr (ne_empty_iff_nonempty.mp (ne.elim id
    (fun ⟨t, ht⟩ => (a.fuenf t ht).nichtleer)))
  obtain ⟨n, b, R, A, dim, st, pc, lc⟩ := a.abstieg m.ganz lebt
  have rel := m.kleiner (by omega : n < d) st
  have hoch := m.hoch
  rw [preis_listen _ st.teilL st.teilH] at rel
  rw [preis_listen _ m.ganz.teilL m.ganz.teilH] at hoch
  omega

end Kern
