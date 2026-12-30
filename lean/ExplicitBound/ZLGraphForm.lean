/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLBogen
import ExplicitBound.ZLAbdeckung
import ExplicitBound.ZLMehrStark

open Finset
namespace ZL.Acht.Mehr
variable {d k B : ℕ} {c : Finset (Fin d) → Fin k} {K L P : Finset (Fin k)}
  {T W : Finset (Fin d)} {u : Fin k → Fin d} {f : Fin 8 → Fin d}
  {a b : Fin k} {H : G}

theorem nummerRegel (inj : Function.Injective f) {i : ℕ} (h : BogenRegel H i) :
    BogenRegel (H.image (Finset.image f)) i := by
  have mono : Function.Injective (Finset.image f) := by
    intro x y he
    exact Subset.antisymm ((image_subset_image_iff inj).mp he.subset)
      ((image_subset_image_iff inj).mp he.symm.subset)
  have eq (r : ℕ) : bogen (H.image (Finset.image f)) r = bogen H r := by
    unfold bogen
    rw [sum_image mono.injOn]
    refine sum_congr rfl ?_
    intro e _
    rw [← image_erase mono,filter_image,card_image_of_injective _ mono]
    simp only [← image_union,card_image_of_injective _ inj]
  unfold BogenRegel
  rw [eq,eq,card_image_of_injective _ mono]
  exact h

theorem bild (h : Nummer K u T f a b) (inj : Function.Injective f)
    (tw : T ⊆ W) (sub : H ⊆ innen.powersetCard 2)
    (hk : ∀ e ∈ innen.powersetCard 2, e ∈ H ↔ c (e.image f) ∉ K) :
    auf (fremd c K W) T = H.image (Finset.image f) := by
  ext e
  constructor
  · intro he
    obtain ⟨he,et⟩ := mem_filter.mp he
    obtain ⟨he,hk'⟩ := mem_filter.mp he
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp he).2
    rw [← h.frei] at et
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (et (mem_insert_self _ _))
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (et (mem_insert_of_mem (mem_singleton_self _)))
    have nij : i ≠ j := fun e => ne (congrArg _ e)
    have eij : ({i,j} : X) ∈ innen.powersetCard 2 :=
      mem_powersetCard.mpr ⟨insert_subset hi (singleton_subset_iff.mpr hj),by simp [nij]⟩
    exact mem_image.mpr ⟨{i,j},(hk _ eij).mpr (by simpa using hk'),by simp⟩
  · intro he
    obtain ⟨e,eg,rfl⟩ := mem_image.mp he
    obtain ⟨ei,e2⟩ := mem_powersetCard.mp (sub eg)
    have et : e.image f ⊆ T := h.frei ▸ image_mono f ei
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨et.trans tw,
      (card_image_of_injective _ inj).trans e2⟩,(hk _ (sub eg)).mp eg⟩,et⟩

theorem graphForm (c : Finset (Fin d) → Fin k) (u : Fin k → Fin d)
    (k2 : K.card = 2) (t : T.card = 6) :
    ∃ (f : Fin 8 → Fin d) (a b : Fin k) (H : G), Nummer K u T f a b ∧
      Bedarf H ∧ H ⊆ innen.powersetCard 2 ∧
      ∀ e ∈ innen.powersetCard 2, e ∈ H ↔ c (e.image f) ∉ K := by
  obtain ⟨r,z,rz,kr⟩ := card_eq_two.mp k2
  let c' := fun x => if c x ∈ K then r else z
  have col (e) (_ : e ∈ T.powersetCard 2) : c' e ∈ K := by
    unfold c'
    split <;> simp [kr]
  obtain ⟨f,a,b,g,h,hg,sub,farbe⟩ := formen (u := u) k2 t col
  have ha : a = r ∨ a = z := by
    have mem : a ∈ K := by simp [h.namen]
    simpa [kr] using mem
  have hb : b = r ∨ b = z := by
    have mem : b ∈ K := by simp [h.namen]
    simpa [kr] using mem
  have ne := h.ab
  rcases ha with rfl|rfl
  · have eq := hb.resolve_left ne.symm
    refine ⟨f,a,b,g,h,(bedarf g hg).1,sub,?_⟩
    intro e he
    have en := farbe e he
    unfold c' at en
    split at en <;> split at en <;> grind
  · have eq := hb.resolve_right ne.symm
    refine ⟨f,a,b,_,h,(bedarf g hg).2,sdiff_subset,?_⟩
    intro e he
    have en := farbe e he
    unfold c' at en
    rw [mem_sdiff,and_iff_right he]
    split at en <;> split at en <;> grind

def drehen (i : Fin 8) := if i = 1 then (3 : Fin 8) else if i = 3 then 1 else i

attribute [-instance] Fintype.decidableForallFintype in
theorem drehen_ok : innen.image drehen = innen ∧ drehen 6 = 6 ∧ drehen 7 = 7 ∧
    ∀ e ∈ innen.powersetCard 2 \ ({{0,1},{2,3}} : G),
      e.image drehen ∈ innen.powersetCard 2 \ ({{0,3},{1,2}} : G) := by decide +kernel

theorem umlegen (h : Bereit c K u T (innen.powersetCard 2 \ {{0,3},{1,2}})) :
    Bereit c K u T (innen.powersetCard 2 \ {{0,1},{2,3}}) := by
  obtain ⟨f,a,b,n,v⟩ := h
  obtain ⟨ee,e6,e7,alle⟩ := drehen_ok
  refine ⟨f ∘ drehen,a,b,⟨n.ab,n.namen,?_,?_,?_⟩,?_⟩
  · rw [← image_image,ee,n.frei]
  · simp only [Function.comp_apply,e6,n.rot]
  · simp only [Function.comp_apply,e7,n.blau]
  · intro e he
    rw [← image_image]
    exact v _ (alle e he)

end ZL.Acht.Mehr
