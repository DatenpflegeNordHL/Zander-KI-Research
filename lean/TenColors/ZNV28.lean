/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNV28Wahl

open Finset
namespace Kern.ZN.V28
variable {k : ℕ} {c : Finset (Fin 28) → Fin k} {P L H : Finset (Fin k)} {t : Fin k}

theorem Data.vierer (h : Data c P L H) (g : Geschlossen c P L H) {Q : Finset (Fin 28)} (Q4 : Q.card = 4) {s : Fin k}
    (sL : s ∈ L) (six : Sechs c s fun y => Offen y ∧ y ⊂ Q) : c Q ∈ L ∧ c Q ≠ s := by
  have a : s ∈ L \ H := mem_sdiff.mpr ⟨sL,h.st.gesperrt_einseitig sL six⟩
  have o : Offen Q := offen_iff.mpr (by omega)
  refine ⟨schutz (n := 24) h.st (singleton_subset_iff.mpr a) o (by omega) ?_
    (by rw [h.p10,h.l4,h.h5,h.s1,card_singleton];exact h.four),
      h.st.gesperrt sL six o (Subset.refl _)⟩
  intro i m
  rw [mem_singleton.mp m]
  exact g.sperre (Q := Offen) sL (six.mono fun _ z => z.symm)

theorem Data.sechser (h : Data c P L H) (g : Geschlossen c P L H) {X : Finset (Fin 28)} (X6 : X.card = 6) {s r : Fin k}
    (sL : s ∈ L) (rL : r ∈ L) (sr : s ≠ r) (six : Sechs c s fun y => Offen y ∧ y ⊂ X)
    (six' : Sechs c r fun y => Offen y ∧ y ⊂ X) : c X ∈ L ∧ c X ≠ s ∧ c X ≠ r := by
  have a : {s,r} ⊆ L \ H := insert_subset (mem_sdiff.mpr ⟨sL,h.st.gesperrt_einseitig sL six⟩)
    (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨rL,h.st.gesperrt_einseitig rL six'⟩))
  have o : Offen X := offen_iff.mpr (by omega)
  refine ⟨schutz (n := 22) h.st a o (by omega) ?_
    (by rw [h.p10,h.l4,h.h5,h.s1,card_pair sr];exact h.six),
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
  let e : Fin 18 ↪ Fin 28 := (S.orderEmbOfFin S18).toEmbedding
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

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem small16_1 : Aus 6 16 2 5 1 :=
  .frei einheit [0, 1064530, 1256703, 409208, 983195, 928269, 881672, 782196, 791620, 527747, 791620, 0, 1583240, 0, 0] (by decide +kernel)
theorem small16_2 : Aus 6 16 2 5 2 :=
  .frei einheit [0, 1188928, 904566, 1061599, 1092777, 281107, 900255, 798682, 808305, 538870, 808305, 0, 1616609, 0, 0] (by decide +kernel)
theorem small26_1 : Aus 10 26 5 5 1 :=
  .frei einheit [0, 13424, 886599, 2237, 447774, 300007, 448946, 444161, 500559, 527171, 534688, 592962, 602945, 592962, 534688, 527171, 500559, 444161, 448946, 300007, 447774, 2237, 886599, 13424, 0] (by decide +kernel)

theorem result (ng : ¬ ∃ f : Finset (Fin 18) → Option (Fin 3), Regeln17 f)
    (b2 : Aus 7 18 3 5 2) (b3 : Aus 7 18 3 5 3)
    (c3 : Aus 9 20 5 6 3) (e2 : Aus 8 22 3 5 2)
    (four : Stufe 9 24 3 5 1) (p2 : Aus 10 26 5 5 2) : Aus 10 28 4 5 1 := by
  have B (s : ℕ) : Aus 7 18 3 5 s := by
    rcases (by omega : s=1 ∨ s=2 ∨ s=3 ∨ s=0 ∨ 3<s) with rfl|rfl|rfl|rfl|big
    · exact p18_0_2_4_1
    · exact b2
    · exact b3
    · exact .leer (by decide)
    · exact .leer (by omega)
  have e1 : Aus 8 22 3 5 1 :=
    D2 (d := 20) (by decide) (by decide) 2 (by decide)
      ⟨fun _ => pad c3,fun _ => p20_0_3_4_1⟩
      ⟨fun _ => b2,fun _ => B 1⟩
      ⟨fun _ => small16_2,fun _ => small16_1⟩
  intro k c P L H st cp cl ch cs
  obtain ⟨c',g,st'⟩ := schliesse st (by omega) (by omega) (by omega)
  have pair : Stufe 10 26 4 5 1 := ⟨fun _ => p2, fun _ => small26_1⟩
  exact ng (Data.local18 (c := c') (P := P) (L := L) (H := H)
    ⟨st',cp,cl,ch,cs,st'.schutz (by rw [cp,cl,ch,cs]; exact pair),B,four,
      ⟨fun _ => e2,fun _ => e1⟩⟩ g)
end Kern.ZN.V28
