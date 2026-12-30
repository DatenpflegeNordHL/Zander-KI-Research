/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLMehrTest
import ExplicitBound.ZLTausch

open Finset
namespace ZL.Acht.Mehr
variable {d k : ℕ} {c : Finset (Fin d) → Fin k} {K : Finset (Fin k)}
  {T : Finset (Fin d)} {u : Fin k → Fin d} {Q E : G} {l r : List G}

def Bereit (c : Finset (Fin d) → Fin k) (K : Finset (Fin k)) (u : Fin k → Fin d)
    (T : Finset (Fin d)) (E : G) : Prop :=
  ∃ (f : Fin 8 → Fin d) (a b : Fin k), Nummer K u T f a b ∧ ∀ e ∈ E, c (e.image f) ∈ K

def Weg (c : Finset (Fin d) → Fin k) (K : Finset (Fin k)) (u : Fin k → Fin d)
    (T : Finset (Fin d)) (Q E : G) (l : List G) : Prop :=
  ∃ (f : Fin 8 → Fin d) (a b : Fin k) (g : G), Nummer K u T f a b ∧
    g ∈ l ∧ g ⊆ E ∧ (∀ e ∈ Q, c (e.image f) ∈ K) ∧ Farbe c f a b E g

theorem Bereit.weg (h : Bereit c K u T Q) : Weg c K u T Q ∅ [∅] := by
  obtain ⟨f,a,b,h,g⟩ := h
  exact ⟨f,a,b,∅,h,by simp,Subset.rfl,g,by simp [Farbe]⟩

theorem Weg.dazu (neu : List X) (h : Weg c K u T (neu.toFinset ∪ Q) E l) :
    Weg c K u T Q (E ∪ neu.toFinset) (erweitert l neu) := by
  obtain ⟨f,a,b,g,nr,gl,ge,col,old⟩ := h
  let Y := neu.toFinset.filter (fun e => c (e.image f) = b)
  have ys : Y ⊆ neu.toFinset := filter_subset _ _
  refine ⟨f,a,b,g ∪ Y,nr,List.mem_flatMap.mpr ⟨g,gl,List.mem_map.mpr ⟨Y,teil neu ys,rfl⟩⟩,
    union_subset_union ge ys,fun e he => col e (mem_union_right _ he),?_⟩
  intro e he
  by_cases eg : e ∈ g
  · simpa only [eg,mem_union,true_or,ite_true] using old e (ge eg)
  simp only [mem_union,eg,false_or]
  by_cases ee : e ∈ E
  · have eq := old e ee
    rw [ite_eq_right eg] at eq
    simp [Y,eq,nr.ab]
  have em := (mem_union.mp he).resolve_left ee
  have hue := col e (mem_union_left _ em)
  rw [nr.namen,mem_insert,mem_singleton] at hue
  rcases hue with h|h <;> simp [Y,em,h,nr.ab]

attribute [-instance] Fintype.decidableForallFintype in
theorem Weg.tausch (h : Weg c K u T Q E l) {z : List Zug} (ok : synchron (passt Q E r) l z) :
    Weg c K u T Q E r := by
  obtain ⟨f,a,b,g,nr,gl,_,col,old⟩ := h
  obtain ⟨w, hw⟩ := partner ok gl
  obtain ⟨hw,hq⟩ := Bool.and_eq_true _ _ |>.mp hw
  have q : ∀ e ∈ Q, c (e.image (f ∘ w.p)) ∈ K := by
    intro e he
    rw [← image_image]
    exact col _ (of_decide_eq_true hq e he)
  unfold Zug.ok at hw
  split at hw
  · contradiction
  rename_i g' eg
  obtain ⟨hi, get⟩ := List.getElem?_eq_some_iff.mp eg
  obtain ⟨frei,rot,blau,ge,ab⟩ := @of_decide_eq_true _ _ hw
  have v : innen.image (f ∘ w.p) = T := by rw [← image_image,frei,nr.frei]
  have gl' : g' ∈ r := get ▸ List.getElem_mem hi
  cases eq : w.tausch with
  | false =>
    simp only [eq,Bool.false_eq_true,ite_false] at rot blau ab
    refine ⟨f ∘ w.p,a,b,g',⟨nr.ab,nr.namen,v,by simp [rot,nr.rot],
      by simp [blau,nr.blau]⟩,gl',ge,q,?_⟩
    intro e he
    rw [← image_image,old _ (ab _ he).1]
    simp only [(ab _ he).2]
  | true =>
    simp only [eq,ite_true] at rot blau ab
    refine ⟨f ∘ w.p,b,a,g',⟨nr.ab.symm, by rw [nr.namen,pair_comm],v,
      by simp [rot,nr.blau],by simp [blau,nr.rot]⟩,gl',ge,q,?_⟩
    intro e he
    rw [← image_image,old _ (ab _ he).1]
    simp only [(ab _ he).2,ite_not]

end ZL.Acht.Mehr
