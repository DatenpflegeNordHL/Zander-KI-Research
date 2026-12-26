/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Ramsey45

/-! # The local system on 17 points and the case A(7,3)

`Lokal17` states that on 17 points there is no partial colouring with colours
A, B, C (`Fin 3`; `none` means "no colour of the three") that colours all pairs and obeys

(1) a four-set with six pairs of one colour carries one of the two other colours,
(2) a six-set below which two colours are blocked carries the third,
(3) on every nine-set some colour has width at most five among the pairs, four-sets and six-sets.

"Blocked" and "width" count only sets of size two, four and six.  Nothing is assumed about
four-sets and six-sets that are not forced, nor about other sizes.  `Lokal17` is not proved here.

## The richer system

A counterexample to A(7,3) satisfies more rules, collected in `Regeln25`; `Lokal25` is the
exclusion of that system and suffices for A(7,3) (`anker73_25`).  It follows from `Lokal17`
(`Lokal17.lokal25`).
* 25 points instead of 17.
* All nonempty sets of every size count as hits, also odd sizes, and sizes above six.
* `sperre`: a colour blocked under `X` is not the colour of `X`, for `X` of every size.
* `klein`: singletons are coloured as well as pairs.
* `drei_vier`: one blocked colour suffices on triples and four-sets, whatever blocks it.
* `fuenf_sechs`: two blocked colours suffice on five-sets and six-sets, and on smaller sets.
* `neun`: some colour occurs on or above every set of size at most nine, so its width below that
  hit is at most five on all sizes together.
* `zwei_darueber`: at least two of the three colours occur on or above every set of size at most
  five, from R₅(D₆) ≤ 20. -/

open Finset
namespace Kern

/-- Six pairwise incomparable proper subsets of `X`, all of size two, four or six and colour `t`. -/
def Gesperrt246 {n : ℕ} (f : Finset (Fin n) → Option (Fin 3)) (t : Fin 3) (X : Finset (Fin n)) :
    Prop :=
  ∃ F : Finset (Finset (Fin n)), F.card = 6 ∧
    (∀ x ∈ F, f x = some t ∧ x ⊂ X ∧ (x.card = 2 ∨ x.card = 4 ∨ x.card = 6)) ∧
    ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ¬ x ⊆ y

/-- The local rules on `n` points. -/
structure Regeln17 {n : ℕ} (f : Finset (Fin n) → Option (Fin 3)) : Prop where
  paare : ∀ X : Finset (Fin n), X.card = 2 → ∃ t, f X = some t
  vierer : ∀ X : Finset (Fin n), X.card = 4 → ∀ t, (∀ Q ⊆ X, Q.card = 2 → f Q = some t) →
    ∃ s, s ≠ t ∧ f X = some s
  sechser : ∀ X : Finset (Fin n), X.card = 6 → ∀ s t, s ≠ t → Gesperrt246 f s X →
    Gesperrt246 f t X → ∃ r, r ≠ s ∧ r ≠ t ∧ f X = some r
  neuner : ∀ X : Finset (Fin n), X.card = 9 → ∃ t, ¬ Gesperrt246 f t X

/-- The local system on 17 points does not exist. -/
def Lokal17 : Prop := ¬ ∃ f : Finset (Fin 17) → Option (Fin 3), Regeln17 f

/-- Six pairwise incomparable nonempty proper subsets of `X` of colour `t`, of any size. -/
def GesperrtAlle {n : ℕ} (f : Finset (Fin n) → Option (Fin 3)) (t : Fin 3) (X : Finset (Fin n)) :
    Prop :=
  ∃ F : Finset (Finset (Fin n)), F.card = 6 ∧ (∀ x ∈ F, f x = some t ∧ x ≠ ∅ ∧ x ⊂ X) ∧
    ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ¬ x ⊆ y

/-- The richer rules that a counterexample to A(7,3) satisfies. -/
structure Regeln25 {n : ℕ} (f : Finset (Fin n) → Option (Fin 3)) : Prop where
  sperre : ∀ X t, GesperrtAlle f t X → f X ≠ some t
  klein : ∀ X, X ≠ ∅ → X.card ≤ 2 → ∃ t, f X = some t
  drei_vier : ∀ X, X.card ≤ 4 → ∀ t, GesperrtAlle f t X → ∃ s, s ≠ t ∧ f X = some s
  fuenf_sechs : ∀ X, X.card ≤ 6 → ∀ s t, s ≠ t → GesperrtAlle f s X → GesperrtAlle f t X →
    ∃ r, r ≠ s ∧ r ≠ t ∧ f X = some r
  neun : ∀ X, X.card ≤ 9 → ∃ t Y, X ⊆ Y ∧ f Y = some t
  zwei_darueber : ∀ X, X.card ≤ 5 → ∀ s, ∃ t Y, t ≠ s ∧ X ⊆ Y ∧ f Y = some t

/-- The exclusion of the richer system on 25 points. -/
def Lokal25 : Prop := ¬ ∃ f : Finset (Fin 25) → Option (Fin 3), Regeln25 f

/-! ### The richer system is excluded by `Lokal17` -/

theorem Lokal17.lokal25 (lokal : Lokal17) : Lokal25 := by
  rintro ⟨f, R⟩
  let e : Fin 17 ↪ Fin 25 := Fin.castLEEmb (by omega)
  have heb {t : Fin 3} {X : Finset (Fin 17)} {Y : Finset (Fin 25)} (XY : X.map e ⊆ Y)
      (h : Gesperrt246 (fun z => f (z.map e)) t X) : GesperrtAlle f t Y := by
    obtain ⟨F, six, hF, anti⟩ := h
    refine ⟨F.image (·.map e), by rw [card_image_of_injective _ (map_injective e), six], ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      obtain ⟨a, b, c⟩ := hF y hy
      refine ⟨a, fun e' => ?_, (map_ssubset_map.mpr b).trans_subset XY⟩
      rw [map_eq_empty.mp e', card_empty] at c
      omega
    · intro x hx y hy ne sub
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
      exact anti a ha b hb (fun e' => ne (by rw [e'])) (map_subset_map.mp sub)
  refine lokal ⟨fun z => f (z.map e), ?_, ?_, ?_, ?_⟩
  · intro X two
    refine R.klein _ (fun e' => ?_) (by rw [card_map]; omega)
    rw [map_eq_empty.mp e', card_empty] at two
    omega
  · intro X four t all
    refine R.drei_vier _ (by rw [card_map]; omega) t (heb (X := X) (Subset.refl _)
      ⟨powersetCard 2 X, by rw [card_powersetCard, four]; rfl, fun x hx => ?_, ?_⟩)
    · obtain ⟨xX, cx⟩ := mem_powersetCard.mp hx
      exact ⟨all x xX cx, Finset.ssubset_iff_subset_ne.mpr ⟨xX, fun e' => by rw [e'] at cx; omega⟩,
        .inl cx⟩
    · intro x hx y hy ne sub
      exact ne (eq_of_subset_of_card_le sub
        (by rw [(mem_powersetCard.mp hx).2, (mem_powersetCard.mp hy).2]))
  · intro X six s t ne a b
    exact R.fuenf_sechs _ (by rw [card_map]; omega) s t ne (heb (Subset.refl _) a)
      (heb (Subset.refl _) b)
  · intro X nine
    obtain ⟨t, Y, XY, ft⟩ := R.neun (X.map e) (by rw [card_map]; omega)
    exact ⟨t, fun g => R.sperre Y t (heb XY g) ft⟩

/-! ### The rules from a counterexample -/

section
variable {n m k : ℕ} {c : Finset (Fin n) → Fin k} {P L : Finset (Fin k)}

/-- If the anchors of `B` are blocked under `X` and `X` had an ordinary colour, the case with
`|B|` colours less, and `|B|-1` anchors less, would fail above `X`. -/
theorem Auf.gesperrt_farbe (h : Auf Nichtleer c P L ∅) {B : Finset (Fin k)} (BL : B ⊆ L)
    {X : Finset (Fin n)} (nX : Nichtleer X) (small : X.card + m ≤ n)
    (six : ∀ t ∈ B, Sechs c t fun x => Nichtleer x ∧ x ⊂ X)
    (A : Anker (P.card - B.card) (L.card - B.card + 1) m) : c X ∈ L := by
  by_contra fresh
  obtain ⟨Y, XY, _, cY⟩ := exists_subsuperset_card_eq (n := X.card + m) (subset_univ X) (by omega)
    (by simpa using small)
  obtain ⟨e, out, _, _⟩ := koordinaten (n := m) XY cY
  have ne (z : Finset (Fin m)) : Nichtleer (X ∪ z.map e) := fun e' =>
    nX (subset_empty.mp (e' ▸ subset_union_left))
  refine A k _ (P \ B) (insert (c X) (L \ B)) (h.teilwuerfel out (insert_subset ?_ ?_)
    (fun z _ => ⟨ne z, mem_sdiff.mpr ⟨h.farben _ (ne z), fun m => ?_⟩⟩) fun t ht => ?_) ?_ ?_
  · exact mem_sdiff.mpr ⟨h.farben X nX, fun m => fresh (BL m)⟩
  · exact sdiff_subset_sdiff h.teilL (Subset.refl _)
  · exact h.gesperrt (BL m) (six _ m) (ne z) subset_union_left rfl
  · rcases mem_insert.mp ht with rfl | ht
    · exact .inr ⟨X, nX, rfl, Subset.refl _⟩
    · exact .inl (mem_sdiff.mp ht).1
  · rw [card_sdiff_of_subset (BL.trans h.teilL)]
  · rw [card_insert_of_notMem fun m => fresh (mem_sdiff.mp m).1, card_sdiff_of_subset BL]

end

/-- **A(7,3) from the richer local exclusion.**  A(5,2), R₄(D₆) ≤ 16 and R₅(D₆) ≤ 20 are
theorems of the kernel and no hypotheses here. -/
theorem anker73_25 (lokal : Lokal25) (h74 : Anker 7 4 23) (h63 : Anker 6 3 21) : Anker 7 3 25 := by
  classical
  intro k c P L h hP hL
  let σ : ↥L ≃ Fin 3 := equivFinOfCardEq hL
  let f (x : Finset (Fin 25)) : Option (Fin 3) := if m : c x ∈ L then some (σ ⟨c x, m⟩) else none
  let w (t : Fin 3) : Fin k := σ.symm t
  have wL (t) : w t ∈ L := (σ.symm t).property
  have winj {s t : Fin 3} (e : w s = w t) : s = t := σ.symm.injective (Subtype.ext e)
  have key (x t) : f x = some t ↔ c x = w t := by
    constructor
    · intro e
      by_cases m : c x ∈ L
      · simp only [f, dite_eq_left m, Option.some.injEq] at e
        simp only [w, ← e, Equiv.symm_apply_apply]
      · simp [f, dite_eq_right m] at e
    · intro e
      have m : c x ∈ L := e ▸ wL t
      simp only [f, dite_eq_left m, Option.some.injEq]
      exact σ.symm.injective (Subtype.ext (by simpa using e))
  have some_of {x} (m : c x ∈ L) : ∃ t, f x = some t := ⟨σ ⟨c x, m⟩, by simp [f, m]⟩
  have sechs {t X} (g : GesperrtAlle f t X) : Sechs c (w t) fun x => Nichtleer x ∧ x ⊂ X := by
    obtain ⟨F, six, hF, anti⟩ := g
    exact ⟨F, six, fun x hx => ⟨(key x t).mp (hF x hx).1, (hF x hx).2⟩,
      fun x hx y hy => anti x hx y hy⟩
  have nicht {t X} (g : GesperrtAlle f t X) : Nichtleer X := by
    rintro rfl
    obtain ⟨F, six, hF, _⟩ := g
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < F.card)
    exact not_ssubset_empty x (hF x hx).2.2
  have sperre (X t) (g : GesperrtAlle f t X) : f X ≠ some t := fun e =>
    h.gesperrt (wL t) (sechs g) (nicht g) (Subset.refl _) ((key X t).mp e)
  -- A set of at most `j` points is contained in one of `j` points, nonempty if `j` is positive.
  have voll (X : Finset (Fin 25)) (j : ℕ) (kl : X.card ≤ j) (j0 : 0 < j) (j25 : j ≤ 25) :
      ∃ Y, X ⊆ Y ∧ Y.card = j ∧ Nichtleer Y := by
    obtain ⟨Y, XY, _, cY⟩ := exists_subsuperset_card_eq (subset_univ X) kl (by simpa using j25)
    exact ⟨Y, XY, cY, fun e => by rw [e, card_empty] at cY; omega⟩
  refine lokal ⟨f, sperre, fun X nX kl => some_of ?_, fun X kl t g => ?_, fun X kl s t ne a b => ?_,
    fun X kl => ?_, fun X kl s => ?_⟩
  · exact h.gesperrt_farbe (m := 23) (B := ∅) (empty_subset _) nX (by omega) (by simp)
      (by simpa [hP, hL] using h74)
  · obtain ⟨s, fs⟩ := some_of (h.gesperrt_farbe (m := 21) (B := {w t})
      (singleton_subset_iff.mpr (wL t)) (nicht g) (by omega)
      (fun r hr => by rw [mem_singleton.mp hr]; exact sechs g) (by simpa [hP, hL] using h63))
    exact ⟨s, fun e => sperre X t g (e ▸ fs), fs⟩
  · obtain ⟨r, fr⟩ := some_of (h.gesperrt_farbe (m := 19) (B := {w s, w t})
      (insert_subset (wL s) (singleton_subset_iff.mpr (wL t))) (nicht a) (by omega)
      (fun r hr => by
        rcases mem_insert.mp hr with rfl | hr
        · exact sechs a
        · rw [mem_singleton.mp hr]; exact sechs b)
      (by rw [card_pair fun e => ne (winj e), hP, hL]; exact anker52))
    exact ⟨r, fun e => sperre X s a (e ▸ fr), fun e => sperre X t b (e ▸ fr), fr⟩
  · obtain ⟨Y, XY, cY, nY⟩ := voll X 9 kl (by omega) (by omega)
    obtain ⟨x, Yx, xL⟩ := h.sechzehn_darueber (M := L)
      (by rw [card_sdiff_of_subset h.teilL, hP, hL]) nY (by omega)
    obtain ⟨t, ft⟩ := some_of xL
    exact ⟨t, x, XY.trans Yx, ft⟩
  · obtain ⟨Y, XY, cY, nY⟩ := voll X 5 kl (by omega) (by omega)
    obtain ⟨x, Yx, xL⟩ := h.zwanzig_darueber (M := L.erase (w s))
      (by rw [card_sdiff_of_subset ((erase_subset _ _).trans h.teilL), card_erase_of_mem (wL s),
        hP, hL]) nY (by omega)
    obtain ⟨xs, xL⟩ := mem_erase.mp xL
    obtain ⟨t, ft⟩ := some_of xL
    exact ⟨t, x, fun e => xs (by rw [(key x t).mp ft, e]), XY.trans Yx, ft⟩

end Kern
