/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNG26Wahl

open Finset
namespace Kern.ZN.G26
variable {k : ℕ} {c : Finset (Fin 26) → Fin k} {P L H : Finset (Fin k)} {t : Fin k}

theorem Data.vierer (h : Data c P L H) (g : Geschlossen c P L H) {Q : Finset (Fin 26)} (Q4 : Q.card = 4) {s : Fin k}
    (sL : s ∈ L) (six : Sechs c s fun y => Offen y ∧ y ⊂ Q) : c Q ∈ L ∧ c Q ≠ s := by
  have a : s ∈ L \ H := mem_sdiff.mpr ⟨sL,h.st.gesperrt_einseitig sL six⟩
  have o : Offen Q := offen_iff.mpr (by omega)
  refine ⟨schutz (n := 22) h.st (singleton_subset_iff.mpr a) o (by omega) ?_
    (by rw [h.p9,h.l4,h.h4,h.s1,card_singleton];exact h.four),
      h.st.gesperrt sL six o (Subset.refl _)⟩
  intro i m
  rw [mem_singleton.mp m]
  exact g.sperre (Q := Offen) sL (six.mono fun _ z => z.symm)

theorem Data.sechser (h : Data c P L H) (g : Geschlossen c P L H) {X : Finset (Fin 26)} (X6 : X.card = 6) {s r : Fin k}
    (sL : s ∈ L) (rL : r ∈ L) (sr : s ≠ r) (six : Sechs c s fun y => Offen y ∧ y ⊂ X)
    (six' : Sechs c r fun y => Offen y ∧ y ⊂ X) : c X ∈ L ∧ c X ≠ s ∧ c X ≠ r := by
  have a : {s,r} ⊆ L \ H := insert_subset (mem_sdiff.mpr ⟨sL,h.st.gesperrt_einseitig sL six⟩)
    (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨rL,h.st.gesperrt_einseitig rL six'⟩))
  have o : Offen X := offen_iff.mpr (by omega)
  refine ⟨schutz (n := 20) h.st a o (by omega) ?_
    (by rw [h.p9,h.l4,h.h4,h.s1,card_pair sr];exact h.six),
      h.st.gesperrt sL six o (Subset.refl _),h.st.gesperrt rL six' o (Subset.refl _)⟩
  intro i m
  rcases mem_insert.mp m with rfl|m
  · exact g.sperre (Q := Offen) sL (six.mono fun _ z => z.symm)
  rw [mem_singleton.mp m]
  exact g.sperre (Q := Offen) rL (six'.mono fun _ z => z.symm)

theorem Data.local18 (h : Data c P L H) (g : Geschlossen c P L H) :
    ∃ f : Finset (Fin 18) → Option (Fin 3), Regeln17 f := by
  obtain ⟨t,hT⟩ := card_eq_one.mp h.s1
  obtain ⟨V,V18,frei,neun⟩ := h.pick hT
  have paare (X) (x : X.card = 2) : c X ∈ L := h.old _ (offen_iff.mpr (by omega)) x.le
  obtain ⟨S, SV, S18⟩ := exists_subset_card_eq V18
  let e : Fin 18 ↪ Fin 26 := (S.orderEmbOfFin S18).toEmbedding
  have eV (X : Finset (Fin 18)) : X.map e ⊆ V := fun a ha => by
    obtain ⟨i, _, rfl⟩ := mem_map.mp ha
    exact SV (S.orderEmbOfFin_mem S18 i)
  have ohne {s} (sL : s ∈ L) (st : s ≠ t) : s ∈ L \ H := mem_sdiff.mpr ⟨sL, fun m =>
    st (mem_singleton.mp (hT ▸ mem_inter.mpr ⟨sL, m⟩))⟩
  have drei : (L \ H).card = 3 := by
    have := card_sdiff_add_card_inter L H
    have := h.l4; have := h.s1; omega
  let σ : ↥(L \ H) ≃ Fin 3 := equivFinOfCardEq drei
  let f (x : Finset (Fin 18)) : Option (Fin 3) :=
    if m : c (x.map e) ∈ L \ H then some (σ ⟨c (x.map e), m⟩) else none
  let w (i : Fin 3) : Fin k := σ.symm i
  have wm (i) : w i ∈ L \ H := (σ.symm i).2
  have wi {i j} (r : w i = w j) : i = j := σ.symm.injective (Subtype.ext r)
  have fw {x i} : f x = some i ↔ c (x.map e) = w i := by
    constructor
    · intro r
      by_cases m : c (x.map e) ∈ L \ H
      · simp only [f, m, dite_true, Option.some.injEq] at r
        simp [w, ← r]
      · simp only [f, m, dite_false] at r
        cases r
    · intro r
      have m : c (x.map e) ∈ L \ H := r ▸ wm i
      simp only [f, m, dite_true, Option.some.injEq]
      rw [← σ.apply_symm_apply i]
      exact congrArg σ (Subtype.ext r)

  have farbe (x : Finset (Fin 18)) (x2 : 2 ≤ x.card) (xL : c (x.map e) ∈ L) :
      ∃ i, f x = some i := by
    have := card_le_univ x
    rw [Fintype.card_fin] at this
    have cx := card_map e (s := x)
    have ne := frei (x.map e) (eV x) (by omega) (offen_iff.mpr (by omega))
    refine ⟨σ ⟨_, ohne xL ne⟩, fw.mpr (by simp [w])⟩
  have heb {i X} (g : Gesperrt246 f i X) : Sechs c (w i) fun y => Offen y ∧ y ⊂ X.map e := by
    obtain ⟨F, six, hF, anti⟩ := g
    refine ⟨F.image (·.map e), by rw [card_image_of_injective _ (map_injective e), six], ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      obtain ⟨a, b, r⟩ := hF y hy
      have := card_map e (s := y)
      exact ⟨fw.mp a, offen_iff.mpr (by omega), map_ssubset_map.mpr b⟩
    · intro x hx y hy ne sub
      obtain ⟨a, ha, rfl⟩ := mem_image.mp (mem_coe.mp hx)
      obtain ⟨b, hb, rfl⟩ := mem_image.mp (mem_coe.mp hy)
      exact anti a ha b hb (fun r => ne (by rw [r])) (map_subset_map.mp sub)
  refine ⟨f, fun X X2 => ?_, fun X X4 i all => ?_, fun X X6 i j ne a b => ?_, fun X X9 => ?_⟩
  · exact farbe X (by omega) (paare _ (by rw [card_map, X2]))
  · obtain ⟨a, b⟩ := h.vierer g (Q := X.map e) (by rw [card_map, X4]) (mem_sdiff.mp (wm i)).1
      (heb (i := i) (X := X) ⟨X.powersetCard 2, by rw [card_powersetCard, X4]; rfl, fun x hx => by
        obtain ⟨xX, x2⟩ := mem_powersetCard.mp hx
        exact ⟨all x xX x2, Finset.ssubset_iff_subset_ne.mpr ⟨xX, fun r => by rw [r] at x2; omega⟩,
          .inl x2⟩, fun x hx y hy ne s => ne (eq_of_subset_of_card_le s (by
            rw [(mem_powersetCard.mp hx).2, (mem_powersetCard.mp hy).2]))⟩)
    obtain ⟨j, hj⟩ := farbe X (by omega) a
    exact ⟨j, fun r => b (by rw [← r]; exact fw.mp hj), hj⟩
  · obtain ⟨q, r, s⟩ := h.sechser g (X := X.map e) (by rw [card_map, X6]) (mem_sdiff.mp (wm i)).1
      (mem_sdiff.mp (wm j)).1 (fun r => ne (wi r)) (heb a) (heb b)
    obtain ⟨l, hl⟩ := farbe X (by omega) q
    exact ⟨l, fun e' => r (by rw [← e']; exact fw.mp hl), fun e' => s (by rw [← e']; exact fw.mp hl), hl⟩
  · by_contra! all
    refine neun (X.map e) (eV X) (by rw [card_map, X9]) fun s hs => ?_
    have := heb (all (σ ⟨s, hs⟩))
    rwa [show w (σ ⟨s, hs⟩) = s by simp [w]] at this

theorem from18 (ng : ¬ ∃ f : Finset (Fin 18) → Option (Fin 3), Regeln17 f)
    (four : Stufe 8 22 3 4 1) (six : Stufe 7 20 2 4 1) : Innen 9 26 4 1 := by
  intro k c P L H st cp cl ch cs old _
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < L.card)
  obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < H.card)
  let c' := fun X => if X = ∅ then x else if X = univ then y else c X
  have eq : ∀ X, Offen X → c' X = c X := fun X h => by simp [c',h.1,h.2]
  have g : Geschlossen c' P L H :=
    st.schliessen eq (by simpa [c'] using hx) (by simpa [c'] using hy)
  have st' : System c' P L H :=
    ⟨g.teilL,g.teilH,fun X _ => g.farben X trivial,
      fun X Y _ _ e b => g.frei X Y trivial trivial e (b.mono fun _ a => ⟨trivial,a.2⟩),
      fun X _ a b => g.unten X trivial a (b.mono fun _ z => ⟨trivial,z.2⟩),
      fun X _ a b => g.oben X trivial a (b.mono fun _ z => ⟨trivial,z.2⟩),
      fun i a b z => g.beide i a b (z.mono fun _ _ => trivial)⟩
  exact ng (Data.local18 (c := c') (P := P) (L := L) (H := H)
    ⟨st',cp,cl,ch,cs,fun X o b => by rw [eq X o];exact old X o b,four,six⟩ g)
end Kern.ZN.G26

theorem Kern.ZN.neun_lokal18
    (ng : ¬ ∃ f : Finset (Fin 18) → Option (Fin 3), Kern.Regeln17 f) :
    ∀ s, Kern.Aus 9 30 3 3 s := Kern.ZN.neun_eins (Kern.ZN.G26.from18 ng)
