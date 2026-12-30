/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLKlein
import ExplicitBound.ZLZwei

open Finset
namespace ZL.Acht
variable {d k : ℕ} {c : Finset (Fin d) → Fin k} {K : Finset (Fin k)}
  {T : Finset (Fin d)} {u : Fin k → Fin d} {a b : Fin k} {f : Fin 8 → Fin d}
  {E g : G}

structure Nummer (K : Finset (Fin k)) (u : Fin k → Fin d) (T : Finset (Fin d))
    (f : Fin 8 → Fin d) (a b : Fin k) : Prop where
  ab : a ≠ b
  namen : K = {a,b}
  frei : innen.image f = T
  rot : f 6 = u a
  blau : f 7 = u b

def Farbe (c : Finset (Fin d) → Fin k) (f : Fin 8 → Fin d) (a b : Fin k) (E g : G) : Prop :=
  ∀ e ∈ E, c (e.image f) = if e ∈ g then b else a

def Form (c : Finset (Fin d) → Fin k) (K : Finset (Fin k)) (u : Fin k → Fin d)
    (T : Finset (Fin d)) (E : G) (l : List G) : Prop :=
  ∃ (f : Fin 8 → Fin d) (a b : Fin k) (g : G), Nummer K u T f a b ∧
    g ∈ l ∧ g ⊆ E ∧ Farbe c f a b E g

theorem anfang (h : K.card = 2) (t : T.card = 6) : Form c K u T ∅ [∅] := by
  obtain ⟨r,s,ne,e⟩ := card_eq_two.mp h
  let v : ↥innen ≃ ↥T := equivOfCardEq (by rw [t]; decide)
  let f (i : Fin 8) := if hi : i ∈ innen then (v ⟨i,hi⟩).val else if i=6 then u r else u s
  refine ⟨f,r,s,∅,⟨ne,e,?_,by simp [f,innen],by simp [f,innen]⟩,by simp,Subset.rfl,by simp [Farbe]⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    simp only [f, dite_eq_left hi]
    exact (v ⟨i,hi⟩).property
  · intro hx
    obtain ⟨i,hi⟩ := v.surjective ⟨x,hx⟩
    exact mem_image.mpr ⟨i.val,i.property,by simp [f,i.property,hi]⟩

theorem Nummer.ganz (h : Nummer K u T f a b) (s : Sterne c K u T) (t : T.card = 6) :
    Function.Injective f ∧ rand.image f = K.image u ∧ univ.image f = K.image u ∪ T := by
  have k2 : K.card = 2 := card_eq_two.mpr ⟨a,b,h.ab,h.namen⟩
  have r : rand.image f = K.image u := by simp [rand,h.namen,h.rot,h.blau]
  have z : univ.image f = K.image u ∪ T := by
    rw [show (univ : X) = rand ∪ innen by decide, image_union, r, h.frei]
  refine ⟨?_,r,z⟩
  rw [← Set.injOn_univ, ← coe_univ, ← card_image_iff, z, card_union_of_disjoint s.dis,
    card_image_iff.mpr s.inj, k2, t]
  decide

theorem teil (l : List X) (sub : g ⊆ l.toFinset) : g ∈ auswahl l := by
  induction l generalizing g with
  | nil =>
    simp only [List.toFinset_nil, subset_empty] at sub
    simp [auswahl, sub]
  | cons e l ih =>
    rw [auswahl, List.mem_append, List.mem_map]
    rw [List.toFinset_cons] at sub
    by_cases h : e ∈ g
    · exact Or.inr ⟨g.erase e, ih (fun x hx =>
        (mem_insert.mp (sub (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1),
        insert_erase h⟩
    · exact Or.inl (ih fun x hx => (mem_insert.mp (sub hx)).resolve_left (by rintro rfl; contradiction))

theorem dazu {l : List G} (t : T.card = 6) (h : Form c K u T E l)
    (col : ∀ e ∈ T.powersetCard 2, c e ∈ K) (neu : List X)
    (sub : neu.toFinset ⊆ innen.powersetCard 2) :
    Form c K u T (E ∪ neu.toFinset) (erweitert l neu) := by
  obtain ⟨f,a,b,g,nr,gl,ge,old⟩ := h
  let Y := neu.toFinset.filter (fun e => c (e.image f) = b)
  have ys : Y ⊆ neu.toFinset := filter_subset _ _
  refine ⟨f,a,b,g ∪ Y,nr,List.mem_flatMap.mpr ⟨g,gl,List.mem_map.mpr ⟨Y,teil neu ys,rfl⟩⟩,
    union_subset_union ge ys,?_⟩
  intro e he
  by_cases eg : e ∈ g
  · simpa only [eg,mem_union,true_or,ite_true] using old e (ge eg)
  simp only [mem_union,eg,false_or]
  by_cases ee : e ∈ E
  · have eq := old e ee
    rw [ite_eq_right eg] at eq
    simp [Y,eq,nr.ab]
  have em := (mem_union.mp he).resolve_left ee
  obtain ⟨ei,e2⟩ := mem_powersetCard.mp (sub em)
  have mem : e.image f ⊆ T := nr.frei ▸ image_mono f ei
  have one : Set.InjOn f ↑innen := card_image_iff.mp (by
    rw [nr.frei]
    rw [t]; decide
    )
  have hue := col _ (mem_powersetCard.mpr ⟨mem, (card_image_iff.mpr
    (one.mono (show (↑e : Set (Fin 8)) ⊆ ↑innen from ei))).trans e2⟩)
  rw [nr.namen,mem_insert,mem_singleton] at hue
  rcases hue with h|h <;> simp [Y,em,h,nr.ab]

end ZL.Acht
