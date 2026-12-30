/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Formel

open Finset
namespace Kern
variable {n k : ℕ}

/-- The rules of `Regeln25` that pass to every subset of the points. -/
structure Regeln25b (f : Finset (Fin n) → Option (Fin 3)) : Prop where
  sperre : ∀ X t, GesperrtAlle f t X → f X ≠ some t
  klein : ∀ X, X ≠ ∅ → X.card ≤ 2 → ∃ t, f X = some t
  drei_vier : ∀ X, X.card ≤ 4 → ∀ t, GesperrtAlle f t X → ∃ s, s ≠ t ∧ f X = some s
  fuenf_sechs : ∀ X, X.card ≤ 6 → ∀ s t, s ≠ t → GesperrtAlle f s X → GesperrtAlle f t X →
    ∃ r, r ≠ s ∧ r ≠ t ∧ f X = some r
  /-- On every nine-set one colour has width at most five. -/
  neun : ∀ X, X.card ≤ 9 → ∃ t, ¬ GesperrtAlle f t X
  /-- On every five-set two colours have width at most five. -/
  zwei : ∀ X, X.card ≤ 5 → ∀ s, ∃ t, t ≠ s ∧ ¬ GesperrtAlle f t X

/-- The exclusion of the system with the inheritable rules on 25 points.  It is proved from the
bound on 24 points in `DrittSchluss` and its successors, not in this file. -/
def Lokal25b : Prop := ¬ ∃ f : Finset (Fin 25) → Option (Fin 3), Regeln25b f

/-- A colour blocked under `X` is blocked under every superset. -/
theorem GesperrtAlle.mono {f : Finset (Fin n) → Option (Fin 3)} {t : Fin 3} {X Y : Finset (Fin n)}
    (h : GesperrtAlle f t X) (XY : X ⊆ Y) : GesperrtAlle f t Y := by
  obtain ⟨F, six, hF, anti⟩ := h
  exact ⟨F, six, fun x hx => ⟨(hF x hx).1, (hF x hx).2.1, (hF x hx).2.2.trans_subset XY⟩, anti⟩

theorem Regeln25.vererbbar {f : Finset (Fin n) → Option (Fin 3)} (R : Regeln25 f) :
    Regeln25b f where
  sperre := R.sperre
  klein := R.klein
  drei_vier := R.drei_vier
  fuenf_sechs := R.fuenf_sechs
  neun X kl := by
    obtain ⟨t, Y, XY, ft⟩ := R.neun X kl
    exact ⟨t, fun g => R.sperre Y t (g.mono XY) ft⟩
  zwei X kl s := by
    obtain ⟨t, Y, ne, XY, ft⟩ := R.zwei_darueber X kl s
    exact ⟨t, ne, fun g => R.sperre Y t (g.mono XY) ft⟩

theorem Lokal25b.lokal25 (h : Lokal25b) : Lokal25 := fun ⟨f, R⟩ => h ⟨f, R.vererbbar⟩

/-- Six sets move along an embedding of the points. -/
theorem GesperrtAlle.heben {m : ℕ} (e : Fin m ↪ Fin n) {f : Finset (Fin n) → Option (Fin 3)}
    {t : Fin 3} {X : Finset (Fin m)} (h : GesperrtAlle (fun z => f (z.map e)) t X) :
    GesperrtAlle f t (X.map e) := by
  obtain ⟨F, six, hF, anti⟩ := h
  refine ⟨F.image (·.map e), by rw [card_image_of_injective _ (map_injective e), six], ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    obtain ⟨a, b, c⟩ := hF y hy
    exact ⟨a, fun e' => b (map_eq_empty.mp e'), map_ssubset_map.mpr c⟩
  · intro x hx y hy ne sub
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    exact anti a ha b hb (fun e' => ne (by rw [e'])) (map_subset_map.mp sub)

/-- **Restriction.**  The rules pass to any subset of the points. -/
theorem Regeln25b.einschraenken {m : ℕ} (e : Fin m ↪ Fin n) {f : Finset (Fin n) → Option (Fin 3)}
    (R : Regeln25b f) : Regeln25b fun z : Finset (Fin m) => f (z.map e) where
  sperre X t g := R.sperre _ t (g.heben e)
  klein X ne kl := R.klein _ (fun e' => ne (map_eq_empty.mp e')) (by rwa [card_map])
  drei_vier X kl t g := R.drei_vier _ (by rwa [card_map]) t (g.heben e)
  fuenf_sechs X kl s t ne a b := R.fuenf_sechs _ (by rwa [card_map]) s t ne (a.heben e) (b.heben e)
  neun X kl := by
    obtain ⟨t, h⟩ := R.neun (X.map e) (by rwa [card_map])
    exact ⟨t, fun g => h (g.heben e)⟩
  zwei X kl s := by
    obtain ⟨t, ne, h⟩ := R.zwei (X.map e) (by rwa [card_map]) s
    exact ⟨t, ne, fun g => h (g.heben e)⟩

theorem Regeln25b.regeln17 {f : Finset (Fin n) → Option (Fin 3)} (R : Regeln25b f) :
    Regeln17 f := by
  have alle {t X} (h : Gesperrt246 f t X) : GesperrtAlle f t X := by
    obtain ⟨F, six, hF, anti⟩ := h
    refine ⟨F, six, fun x hx => ⟨(hF x hx).1, fun e => ?_, (hF x hx).2.1⟩, anti⟩
    have := (hF x hx).2.2
    rw [e, card_empty] at this
    omega
  refine ⟨fun X two => R.klein X (fun e => by rw [e, card_empty] at two; omega) (by omega),
    fun X four t all => R.drei_vier X (by omega) t (alle ⟨powersetCard 2 X,
      by rw [card_powersetCard, four]; rfl, fun x hx => ?_, fun x hx y hy ne sub => ?_⟩),
    fun X six s t ne a b => R.fuenf_sechs X (by omega) s t ne (alle a) (alle b), fun X nine => ?_⟩
  · obtain ⟨xX, cx⟩ := mem_powersetCard.mp hx
    exact ⟨all x xX cx, Finset.ssubset_iff_subset_ne.mpr ⟨xX, fun e => by rw [e] at cx; omega⟩,
      .inl cx⟩
  · exact ne (eq_of_subset_of_card_le sub
      (by rw [(mem_powersetCard.mp hx).2, (mem_powersetCard.mp hy).2]))
  · obtain ⟨t, h⟩ := R.neun X (by omega)
    exact ⟨t, fun g => h (alle g)⟩

theorem Lokal17.lokal25b (lokal : Lokal17) : Lokal25b := fun ⟨_, R⟩ =>
  lokal ⟨_, (R.einschraenken (Fin.castLEEmb (by omega : 17 ≤ 25))).regeln17⟩

/-! ### The step for three anchors -/

/-- **The rules on all points.**  With `k = q+3`, the cases A(k,4), A(k-1,3), A(k-2,2) and the
bounds for `k-3` and `k-2` colours turn the exclusion of `Regeln25` on `4k-3` points into
A(k,3). -/
theorem Anker.drei_voll {q : ℕ} (lokal : ¬ ∃ f : Finset (Fin (4*q+9)) → Option (Fin 3), Regeln25 f)
    (h4 : Anker (q+3) 4 (4*q+7)) (h3 : Anker (q+2) 3 (4*q+5)) (h2 : Anker (q+1) 2 (4*q+3))
    (R0 : Voll q (4*q)) (R1 : Voll (q+1) (4*q+4)) : Anker (q+3) 3 (4*q+9) := by
  classical
  intro k c P L h hP hL
  let σ : ↥L ≃ Fin 3 := equivFinOfCardEq hL
  let f (x : Finset (Fin (4*q+9))) : Option (Fin 3) :=
    if m : c x ∈ L then some (σ ⟨c x, m⟩) else none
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
  have voll (X : Finset (Fin (4*q+9))) (j : ℕ) (kl : X.card ≤ j) (j0 : 0 < j) (j9 : j ≤ 9) :
      ∃ Y, X ⊆ Y ∧ Y.card = j ∧ ∀ x, Y ⊆ x → Nichtleer x := by
    obtain ⟨Y, XY, _, cY⟩ := exists_subsuperset_card_eq (subset_univ X) kl
      (by rw [card_univ, Fintype.card_fin]; omega)
    exact ⟨Y, XY, cY, fun x Yx e => by
      have := card_le_card Yx
      rw [e, card_empty] at this
      omega⟩
  refine lokal ⟨f, sperre, fun X nX kl => some_of ?_, fun X kl t g => ?_, fun X kl s t ne a b => ?_,
    fun X kl => ?_, fun X kl s => ?_⟩
  · exact h.gesperrt_farbe (m := 4*q+7) (B := ∅) (empty_subset _) nX (by omega) (by simp)
      (by simpa [hP, hL] using h4)
  · obtain ⟨s, fs⟩ := some_of (h.gesperrt_farbe (m := 4*q+5) (B := {w t})
      (singleton_subset_iff.mpr (wL t)) (nicht g) (by omega)
      (fun r hr => by rw [mem_singleton.mp hr]; exact sechs g)
      (by rw [card_singleton, hP, hL]; exact h3))
    exact ⟨s, fun e => sperre X t g (e ▸ fs), fs⟩
  · obtain ⟨r, fr⟩ := some_of (h.gesperrt_farbe (m := 4*q+3) (B := {w s, w t})
      (insert_subset (wL s) (singleton_subset_iff.mpr (wL t))) (nicht a) (by omega)
      (fun r hr => by
        rcases mem_insert.mp hr with rfl | hr
        · exact sechs a
        · rw [mem_singleton.mp hr]; exact sechs b)
      (by rw [card_pair fun e => ne (winj e), hP, hL]; exact h2))
    exact ⟨r, fun e => sperre X s a (e ▸ fr), fun e => sperre X t b (e ▸ fr), fr⟩
  · obtain ⟨Y, XY, cY, nY⟩ := voll X 9 kl (by omega) (by omega)
    obtain ⟨x, Yx, xL⟩ := h.darueber (M := L) (m := 4*q)
      (by rw [card_sdiff_of_subset h.teilL, hP, hL]; exact R0) nY (by omega)
    obtain ⟨t, ft⟩ := some_of xL
    exact ⟨t, x, XY.trans Yx, ft⟩
  · obtain ⟨Y, XY, cY, nY⟩ := voll X 5 kl (by omega) (by omega)
    obtain ⟨x, Yx, xL⟩ := h.darueber (M := L.erase (w s)) (m := 4*q+4)
      (by rw [card_sdiff_of_subset ((erase_subset _ _).trans h.teilL), card_erase_of_mem (wL s),
        hP, hL]; exact R1) nY (by omega)
    obtain ⟨xs, xL⟩ := mem_erase.mp xL
    obtain ⟨t, ft⟩ := some_of xL
    exact ⟨t, x, fun e => xs (by rw [(key x t).mp ft, e]), XY.trans Yx, ft⟩

/-- `anker73_25` is the case `q = 4`, where no point is dropped. -/
example (lokal : Lokal25) (h74 : Anker 7 4 23) (h63 : Anker 6 3 21) : Anker 7 3 25 :=
  Anker.drei_voll (q := 4) lokal h74 h63 anker52 voll4 voll5

/-- **From four anchors to three**, `k = q+3 ≥ 7`: A(k,4) in dimension `4k-5`, A(k-1,3) in
dimension `4k-7`, A(k-2,2) in dimension `4k-9` and the bounds `4(k-3)`, `4(k-2)` for `k-3`, `k-2`
colours give A(k,3) in dimension `4k-3`. -/
theorem Anker.drei (lokal : Lokal25b) {q : ℕ} (gross : 4 ≤ q) (h4 : Anker (q+3) 4 (4*q+7))
    (h3 : Anker (q+2) 3 (4*q+5)) (h2 : Anker (q+1) 2 (4*q+3)) (R0 : Voll q (4*q))
    (R1 : Voll (q+1) (4*q+4)) : Anker (q+3) 3 (4*q+9) :=
  Anker.drei_voll (fun ⟨_, R⟩ => lokal ⟨_, R.vererbbar.einschraenken
    (Fin.castLEEmb (by omega : 25 ≤ 4*q+9))⟩) h4 h3 h2 R0 R1

/-! ### The formula under A(k,4) for `k ≥ 8` -/

/-- A(k,3) and A(k,2) for every `k = r+2 ≥ 6`. -/
theorem anker32_alle (lokal : Lokal25b) (h : ∀ q, 5 ≤ q → Anker (q+3) 4 (4*q+7)) :
    ∀ r, 4 ≤ r → Anker (r+2) 3 (4*r+5) ∧ Anker (r+2) 2 (4*r+7) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro four
    rcases (by omega : r = 4 ∨ 5 ≤ r) with rfl | five
    · exact ⟨anker63voll, anker62⟩
    obtain ⟨q, rfl⟩ : ∃ q, r = q+1 := ⟨r-1, by omega⟩
    have old := ih q (by omega) (by omega)
    have bis := voll_bis (q+1) fun j a b => (ih j (by omega) a).2
    have h4 : Anker (q+3) 4 (4*q+7) := by
      rcases (by omega : q = 4 ∨ 5 ≤ q) with rfl | big
      · exact anker74voll
      · exact h q big
    have h2 : Anker (q+1) 2 (4*q+3) := by
      rcases (by omega : q = 4 ∨ 5 ≤ q) with rfl | big
      · exact anker52
      · obtain ⟨s, rfl⟩ : ∃ s, q = s+1 := ⟨q-1, by omega⟩
        exact (ih s (by omega) (by omega)).2
    have new : Anker (q+3) 3 (4*q+9) :=
      Anker.drei lokal (by omega) h4 old.1 h2 (bis q (by omega)) (bis (q+1) le_rfl)
    exact ⟨new, Anker.zwei four new old.2 (bis (q+1) le_rfl).raute⟩

/-- **`Rₖ(D₅) = Rₖ(D₆) = 4k` for every `k`**, under two hypotheses that are only assumed here: the finite exclusion
`Lokal25b` and A(k,4) for every `k = q+3 ≥ 8`. -/
theorem formel4 (lokal : Lokal25b) (h : ∀ q, 5 ≤ q → Anker (q+3) 4 (4*q+7)) (k : ℕ) :
    IsLeast (dimensionen k 5) (4*k) ∧ IsLeast (dimensionen k 6) (4*k) :=
  formel (fun q five => (anker32_alle lokal h q (by omega)).1) k

end Kern
