/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLRegeln
import ExplicitBound.ZLZeuge

open Finset
namespace ZL.Acht
variable {d k B : ℕ} {c : Finset (Fin d) → Fin k} {K L P : Finset (Fin k)}
  {T : Finset (Fin d)} {u : Fin k → Fin d} {f : Fin 8 → Fin d}
  {a b : Fin k} {A g R : G} {x y : X}

def Paare (c : Finset (Fin d) → Fin k) (f : Fin 8 → Fin d) (R : G) (a : Fin k) :=
  ∀ e ∈ R, e.card = 2 ∧ c (e.image f) = a

theorem Nummer.paare (h : Nummer K u T f a b) (s : Sterne c K u T)
    (sub : g ⊆ innen.powersetCard 2) (col : Farbe c f a b (innen.powersetCard 2) g) :
    Paare c f (Acht.rot g) a ∧ Paare c f (Acht.blau g) b := by
  have st (z : Fin 8) (v : Fin k) (hz : z ∉ innen) (hv : v ∈ K) (eq : f z = u v) :
      Paare c f (stern z) v := by
    intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    have ne : z ≠ i := fun same => hz (same ▸ hi)
    have mem : f i ∈ T := h.frei ▸ mem_image_of_mem f hi
    exact ⟨by simp [ne],by simp [eq,s.farbe _ hv _ mem]⟩
  constructor
  · intro e he
    rcases mem_union.mp he with hi|hi
    · obtain ⟨em,ng⟩ := mem_sdiff.mp hi
      exact ⟨(mem_powersetCard.mp em).2,(col _ em).trans (ite_eq_right ng)⟩
    · exact st 6 a (by decide) (by simp [h.namen]) h.rot e hi
  · intro e he
    rcases mem_union.mp he with hi|hi
    · exact ⟨(mem_powersetCard.mp (sub hi)).2,(col _ (sub hi)).trans (ite_eq_left hi)⟩
    · exact st 7 b (by decide) (by simp [h.namen]) h.blau e hi

theorem sperre (m : Minimal B c P L) (inj : Function.Injective f) (al : a ∈ L)
    (six : 6 ≤ A.card) (ort : ∀ x ∈ A, c (x.image f) = a ∧ x ⊆ y)
    (anti : antikette A) : a ∈ tot c L (y.image f) := by
  have mono : Function.Injective (Finset.image f) := by
    intro v w he
    exact Subset.antisymm ((image_subset_image_iff inj).mp he.subset)
      ((image_subset_image_iff inj).mp he.symm.subset)
  apply m.sperre al (A.image (Finset.image f)) (by rw [card_image_of_injective _ mono]; exact six)
  · intro v hv
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
    exact ⟨(ort _ hw).1,image_mono f (ort _ hw).2⟩
  · intro v hv w hw le
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    rw [anti _ hx _ hz ((image_subset_image_iff inj).mp le)]

theorem unmarkiert (m : Minimal B c P L) (inj : Function.Injective f)
    (r : Paare c f R a) (namen : K = {a,b}) (size : x.card = 4)
    (rein : x.powersetCard 2 ⊆ R) (nein : c (x.image f) ∉ L \ K) :
    c (x.image f) = b := by
  have col (e) (he : e ∈ (x.image f).powersetCard 2) : c e = a := by
    obtain ⟨ex, ee⟩ := mem_powersetCard.mp he
    obtain ⟨w,wx,rfl⟩ := subset_image_iff.mp ex
    rw [card_image_of_injective _ inj] at ee
    exact (r _ (rein (mem_powersetCard.mpr ⟨wx,ee⟩))).2
  obtain ⟨_,_,hl,ha⟩ := m.rein ((card_image_of_injective _ inj).trans size) col
  have mem : c (x.image f) ∈ K := by
    by_contra h
    exact nein (mem_sdiff.mpr ⟨hl,h⟩)
  simpa only [namen,mem_insert,ha,false_or,mem_singleton] using mem

end ZL.Acht
