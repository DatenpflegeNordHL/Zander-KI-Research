/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLKuerzen
import ExplicitBound.ZLProfilGrad
import ExplicitBound.ZLZone

open Finset
namespace ZL
variable {d k B D H : ℕ} {c : Finset (Fin d) → Fin k} {P L K : Finset (Fin k)}
  {U W X Y : Finset (Fin d)} {u : Fin k → Fin d} {a b : Fin k} {x y : Fin d}
  {E : Finset (Finset (Fin d))}

theorem Sterne.teil (h : Sterne c K u W) (xw : X ⊆ W) : Sterne c K u X :=
  ⟨h.inj,fun a ha q => h.aussen a ha (xw q),fun a ha i hi => h.farbe a ha i (xw hi)⟩

theorem Sterne.kontakt (s : Sterne c K u W) (su : K.image u ∪ W ⊆ U) (ha : a ∈ K) :
    Kontakt c U (u a) a W :=
  ⟨su (mem_union_left _ (mem_image_of_mem u ha)),s.aussen _ ha,
    subset_union_right.trans su,s.farbe _ ha⟩

theorem Kontakt.zwei (red : Kontakt c U x a W) (blue : Kontakt c U y b W)
    (ne : a ≠ b) (xx : x ≠ y) :
    ∃ u, Sterne c {a,b} u W ∧ ({a,b} : Finset (Fin k)).image u ∪ W ⊆ U := by
  let v (i : Fin k) := if i = a then x else y
  have va : v a = x := ite_eq_left rfl
  have vb : v b = y := ite_eq_right ne.symm
  have allv (i) (hi : i ∈ ({a,b} : Finset (Fin k))) : Kontakt c U (v i) i W := by
    rcases mem_insert.mp hi with rfl|q
    · rw [va]; exact red
    · rw [mem_singleton.mp q,vb]; exact blue
  refine ⟨v,⟨?_,fun i hi => (allv i hi).aussen,fun i hi => (allv i hi).farbe⟩,
    union_subset ?_ red.sub⟩
  · intro i hi j hj eq
    simp only [mem_coe,mem_insert,mem_singleton] at hi hj
    grind
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (allv j hj).mitte

theorem Dach.deckel (h : Dach D H c U) (s : Sterne c K u W)
    (su : K.image u ∪ W ⊆ U) (sz : K.card + 1 = D)
    (sub : E ⊆ fremd c K U) (xu : X ⊆ U) (g : Gegen X W E) : Deckel c E X H := by
  intro x hx a
  rw [g.grad_eq hx]
  by_cases ha : a ∈ K
  · have no : blatt c E x a W = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      obtain ⟨_,he,eq⟩ := mem_blatt.mp hy
      exact (mem_filter.mp (sub he)).2 (eq.symm ▸ ha)
    simp [no]
  apply h.blaetter (K := insert a K) (by omega) (by rw [card_insert_of_notMem ha,sz])
  intro i hi
  rcases mem_insert.mp hi with rfl|hi
  · exact ⟨x,kontakt_blatt (sub.trans (fremd_sub _ _ _)) (xu hx) _ _⟩
  · exact ⟨u i,(s.kontakt su hi).teil blatt_sub⟩

theorem Dach.innen (h : Dach D H c U) (s : Sterne c K u W)
    (su : K.image u ∪ W ⊆ U) (sz : K.card + 1 = D) :
    Deckel c (fremd c K W) W H :=
  h.deckel s su sz (fremd_mono _ (subset_union_right.trans su) Subset.rfl)
    (subset_union_right.trans su) (innen_gegen (fremd_sub _ _ _))

namespace Zahl
structure Parameter where
  K : ℕ
  H : ℕ
  D : ℕ
  j : ℚ
  i : ℚ
  w : ℚ

def klein : Parameter := ⟨32,16,75999,7/2,72/25,113/50⟩
def gross : Parameter := ⟨65,18,119999,5,5,5⟩

structure Gebiet (p : Parameter) (c : Finset (Fin d) → Fin k) (L : Finset (Fin k))
    (U : Finset (Fin d)) : Prop where
  drei : Dach 3 p.H c U
  null : Zone p.K c L ∅ U p.j
  eins : ∀ {x a W}, Kontakt c U x a W → Zone p.K c L {a} W p.i
  zwei : ∀ {K u W}, K.card = 2 → Sterne c K u W → K.image u ∪ W ⊆ U → Zone p.K c L K W p.w

theorem gebietKlein (m : Minimal B c P L) (arm : Karg 32 c L U) : Gebiet klein c L U where
  drei := m.drei_klein arm
  null := m.zone_klein arm
  eins := fun h => m.zone_sterne arm h.stern h.gebiet
    (by simp only [klein,card_singleton]; norm_num) (by norm_num [klein])
  zwei := fun k2 s su => m.zone_sterne arm s su
    (by rw [k2]; norm_num [klein]) (by norm_num [klein])

theorem gebietGross (m : Minimal B c P L) (arm : Karg 65 c L U) : Gebiet gross c L U where
  drei := m.drei_gross arm
  null := m.zone_gross arm
  eins := fun h => (m.zone_gross arm).teil h.sub (empty_subset _) le_rfl
  zwei := fun _ _ su =>
    (m.zone_gross arm).teil (subset_union_right.trans su) (empty_subset _) le_rfl
end Zahl
end ZL
