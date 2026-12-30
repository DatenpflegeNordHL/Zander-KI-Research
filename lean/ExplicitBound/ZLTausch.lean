/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLAcht

open Finset
namespace ZL.Acht
variable {d k : ℕ} {c : Finset (Fin d) → Fin k} {K : Finset (Fin k)}
  {T : Finset (Fin d)} {u : Fin k → Fin d} {E : G} {l r : List G}

theorem partner {α β} {ok : α → β → Bool} {v : List α} {w : List β} {x : α}
    (h : synchron ok v w) (hx : x ∈ v) : ∃ y, ok x y = true := by
  induction v generalizing w with
  | nil => simp at hx
  | cons a xs ih =>
    cases w with
    | nil => simp [synchron] at h
    | cons b ys =>
      simp only [synchron, Bool.and_eq_true] at h
      obtain ⟨ab, rest⟩ := h
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ⟨b,ab⟩
      · exact ih rest hx

attribute [-instance] Fintype.decidableForallFintype in
theorem tausch (h : Form c K u T E l) {z : List Zug} (ok : synchron (Zug.ok E r) l z) :
    Form c K u T E r := by
  obtain ⟨f,a,b,g,nr,gl,_,old⟩ := h
  obtain ⟨w, hw⟩ := partner ok gl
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
      by simp [blau,nr.blau]⟩,gl',ge,?_⟩
    intro e he
    rw [← image_image,old _ (ab _ he).1]
    simp only [(ab _ he).2]
  | true =>
    simp only [eq,ite_true] at rot blau ab
    refine ⟨f ∘ w.p,b,a,g',⟨nr.ab.symm, by rw [nr.namen,pair_comm],v,
      by simp [rot,nr.blau],by simp [blau,nr.rot]⟩,gl',ge,?_⟩
    intro e he
    rw [← image_image,old _ (ab _ he).1]
    simp only [(ab _ he).2,ite_not]

end ZL.Acht
