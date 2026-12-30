/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLMinimal

open Finset Kern
namespace ZL
variable {B d n k : ℕ} {c : Finset (Fin d) → Fin k} {P L H K : Finset (Fin k)}
  {S W : Finset (Fin d)} {u : Fin k → Fin d} {t : Fin k} {v : Fin d}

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

theorem schraegBoden (a : Schraeg c L H K S u) (g : Geschlossen c P L H) :
    ∃ n, d = n + S.card + K.card ∧
      ∃ e : Finset (Fin n) ↪o Finset (Fin d), S ⊆ e ∅ ∧ e ∅ ⊆ S ∪ K.image u ∧ (∀ x, c (e x) ∉ K) := by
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
  refine ⟨n, dim, e, subset_union_left.trans subset_union_left, ?_, ?_⟩
  · have eq : X ∅ = S := by simp [X]
    exact union_subset_union (le_of_eq eq) (image_mono _ (sub _))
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

structure Sterne (c : Finset (Fin d) → Fin k) (K : Finset (Fin k))
    (u : Fin k → Fin d) (W : Finset (Fin d)) : Prop where
  inj : Set.InjOn u ↑K
  aussen : ∀ t ∈ K, u t ∉ W
  farbe : ∀ t ∈ K, ∀ w ∈ W, c {u t, w} = t

theorem Sterne.kanten (s : Sterne c K u W) (ht : t ∈ K) (sub : S ⊆ W) :
    ∃ F : Finset (Finset (Fin d)), F.card = S.card ∧
      (∀ X ∈ F, c X = t ∧ u t ∈ X ∧ X ⊆ insert (u t) S) ∧
      (∀ X ∈ F, X.card = 2) := by
  let f (z : Fin d) : Finset (Fin d) := {u t, z}
  refine ⟨S.image f, card_image_iff.mpr ?_, ?_, ?_⟩
  · intro x hx y hy eq
    have mem : x ∈ f y := eq ▸ (show x ∈ f x by simp [f])
    rcases mem_insert.mp mem with e | e
    · exact (s.aussen t ht (e ▸ sub hx)).elim
    · exact mem_singleton.mp e
  · intro X hX
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hX
    exact ⟨s.farbe t ht z (sub hz), mem_insert_self _ _,
      insert_subset_insert _ (singleton_subset_iff.mpr hz)⟩
  · intro X hX
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hX
    have ne : u t ≠ z := fun eq => s.aussen _ ht (eq.symm ▸ sub hz)
    simp [f, ne]

theorem Minimal.sterneTot (m : Minimal B c P L) (s : Sterne c K u W)
    (sub : S ⊆ W) (size : 6 ≤ S.card) : K ⊆ tot c L (K.image u ∪ S) := by
  intro b hb
  obtain ⟨F, f, info, two⟩ := s.kanten hb sub
  obtain ⟨X, hx⟩ := card_pos.mp (by omega : 0 < F.card)
  have hl := m.paar (two _ hx)
  rw [(info _ hx).1] at hl
  exact m.sperre hl F (by omega)
    (fun Y hY => ⟨(info _ hY).1, (info _ hY).2.2.trans
      (insert_subset (mem_union_left _ (mem_image_of_mem u hb)) subset_union_right)⟩)
    (fun X hX Y hY h => eq_of_subset_of_card_le h (by rw [two _ hX, two _ hY]))

theorem Minimal.fuenfer (m : Minimal B c P L) (s : Sterne c K u W)
    (sub : S ⊆ W) (size : S.card = 5) (drei : K.card = 3) :
    ∃ X, S ⊆ X ∧ X ⊆ K.image u ∪ S ∧ c X ∈ L \ K := by
  have alt : K ⊆ L := by
    intro b hb
    obtain ⟨F, f, info, two⟩ := s.kanten hb sub
    obtain ⟨X, hx⟩ := card_pos.mp (by omega : 0 < F.card)
    exact (info _ hx).1 ▸ m.paar (two _ hx)
  have a : Schraeg c L ∅ K S u := by
    refine ⟨by simpa using alt, s.inj, fun b hb h => s.aussen _ hb (sub h), ?_⟩
    intro b hb
    obtain ⟨F, f, info, two⟩ := s.kanten hb sub
    exact ⟨F, f.trans size, info, fun X hx Y hy ne sub =>
      ne (eq_of_subset_of_card_le sub (by rw [two _ hx, two _ hy]))⟩
  obtain ⟨n, dim, e, bot, top, weg⟩ := schraegBoden a m.ganz
  refine ⟨e ∅, bot, top.trans (le_of_eq (union_comm _ _)), mem_sdiff.mpr ⟨?_, weg ∅⟩⟩
  by_contra frei
  have fr : {c (e ∅)} ⊆ preisFrueh c L (e ∅) :=
    singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_image_of_mem c
      (mem_powerset.mpr (Subset.refl _)), frei⟩)
  have := m.bildverlust (e := e) (by omega) fr alt weg
  rw [card_singleton] at this
  omega

end ZL
