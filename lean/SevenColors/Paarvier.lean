/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Paarschritt

open Finset
namespace Kern

/-- The exclusion of the inheritable rules on `n` points.  This file does not prove it for any `n`. -/
def LokalB (n : ℕ) : Prop := ¬ ∃ f : Finset (Fin n) → Option (Fin 3), Regeln25b f

theorem lokalB_25 : LokalB 25 ↔ Lokal25b := Iff.rfl

/-- The exclusion passes to more points. -/
theorem LokalB.mono {m n : ℕ} (h : LokalB m) (le : m ≤ n) : LokalB n := fun ⟨_, R⟩ =>
  h ⟨_, R.einschraenken (Fin.castLEEmb le)⟩

theorem Lokal17.lokalB (lokal : Lokal17) {n : ℕ} (le : 17 ≤ n) : LokalB n :=
  LokalB.mono (m := 17) (fun ⟨_, R⟩ => lokal ⟨_, R.regeln17⟩) le

section
variable {n m k : ℕ} {c : Finset (Fin n) → Fin k} {P L H : Finset (Fin k)}

/-- Upper anchors in `B` that are blocked below the dual set `X`.  If the colour of `X` were new,
an exclusion with `|B|` colours less and `|B|-1` upper anchors less would fail below `X`. -/
theorem Auf.gesperrt_oben (h : System c P L H) {B : Finset (Fin k)} (BH : B ⊆ H)
    {X : Finset (Fin n)} (oX : Offen Xᶜ) (small : X.card + m ≤ n)
    (six : ∀ t ∈ B, Sechs c t fun y => Offen y ∧ Xᶜ ⊂ y)
    (A : ∀ s, Aus (P.card - B.card) m L.card (H.card - B.card + 1) s) : c Xᶜ ∈ H := by
  by_contra fresh
  obtain ⟨Y, YX, cY⟩ := exists_subset_card_eq (s := Xᶜ) (n := m)
    (by rw [card_compl, Fintype.card_fin]; omega)
  have LB (t) (tB : t ∈ B) : t ∉ L := fun tL =>
    h.beide t tL (BH tB) ((six t tB).mono fun y hy => hy.1)
  have weg (x) (ox : Offen x) (xX : x ⊆ Xᶜ) : c x ∉ B := fun tB =>
    h.oben x ox (BH tB) ((six _ tB).mono fun y hy => ⟨hy.1, xX.trans_ssubset hy.2⟩)
  obtain ⟨_, _, _, st⟩ := h.intervall (n := m) (P' := P \ B) (L' := L)
    (H' := insert (c Xᶜ) (H \ B)) (empty_subset Y) (by rw [cY, card_empty]; omega)
    (fun t ht => mem_sdiff.mpr ⟨h.teilL ht, fun tB => LB t tB ht⟩)
    (insert_subset (mem_sdiff.mpr ⟨h.farben _ oX, fun tB => fresh (BH tB)⟩)
      (sdiff_subset_sdiff h.teilH (Subset.refl _)))
    (fun x a b => ⟨offen_zwischen a b, mem_sdiff.mpr ⟨h.farben x (offen_zwischen a b),
      weg x (offen_zwischen a b) (b.subset.trans YX)⟩⟩)
    (fun t ht => .inl ht) (fun t ht => by
      rcases mem_insert.mp ht with rfl | ht
      · exact .inr ⟨_, oX, rfl, YX⟩
      · exact .inl (mem_sdiff.mp ht).1)
  refine A _ k _ _ _ _ st (card_sdiff_of_subset (BH.trans h.teilH)) rfl ?_ rfl
  rw [card_insert_of_notMem fun m => fresh (mem_sdiff.mp m).1, card_sdiff_of_subset BH]

/-- If A(p,b) holds without the colours of `B`, one of these upper anchors has width at most five
below the dual set `X`: it is a common anchor or occurs at the other end. -/
theorem Auf.nicht_gesperrt (h : System c P L H) {B : Finset (Fin k)} (BH : B ⊆ H)
    {X : Finset (Fin n)} (pos : 0 < X.card) (size : X.card + m = n)
    (A : Anker (P.card - B.card) L.card m) :
    ∃ t ∈ B, ¬ Sechs c t fun y => Offen y ∧ Xᶜ ⊂ y := by
  by_contra! alle
  have LB (t) (tB : t ∈ B) : t ∉ L := fun tL =>
    h.beide t tL (BH tB) ((alle t tB).mono fun y hy => hy.1)
  obtain ⟨e, out, top, _⟩ := koordinaten (n := m) (empty_subset Xᶜ)
    (by rw [card_compl, Fintype.card_fin, card_empty]; omega)
  have inn (z : Finset (Fin m)) : ∅ ∪ z.map e ⊆ Xᶜ :=
    ((hebung_sub out).mpr (subset_univ z)).trans top.subset
  have off (z : Finset (Fin m)) (z0 : z ≠ ∅) : Offen (∅ ∪ z.map e) := by
    refine ⟨by simpa using z0, fun eq => ?_⟩
    have := card_le_card (inn z)
    rw [eq, card_univ, card_compl, Fintype.card_fin] at this
    omega
  exact A k _ (P \ B) L (h.teilwuerfel out
    (fun t ht => mem_sdiff.mpr ⟨h.teilL ht, fun tB => LB t tB ht⟩)
    (fun z z0 => ⟨off z z0, mem_sdiff.mpr ⟨h.farben _ (off z z0), fun tB =>
      h.oben _ (off z z0) (BH tB) ((alle _ tB).mono fun y hy =>
        ⟨hy.1, (inn z).trans_ssubset hy.2⟩)⟩⟩)
    fun t ht => .inl ht) (card_sdiff_of_subset (BH.trans h.teilH)) rfl

end

/-- **The local system of the upper anchors.**  Every system with `l` lower and three upper
anchors in dimension `m+9` yields `Regeln25b` on all its points, given the five smaller cases. -/
theorem Aus.drei_oben {m p l : ℕ} (lokal : LokalB (m+9)) (four : ∀ s, Aus (p+3) (m+7) l 4 s)
    (three : ∀ s, Aus (p+2) (m+5) l 3 s) (two : ∀ s, Aus (p+1) (m+3) l 2 s)
    (a5 : Anker (p+1) l (m+4)) (a9 : Anker p l m) (s : ℕ) : Aus (p+3) (m+9) l 3 s := by
  classical
  intro k c P L H h hP hL hH _
  let σ : ↥H ≃ Fin 3 := equivFinOfCardEq hH
  let f (x : Finset (Fin (m+9))) : Option (Fin 3) :=
    if g : Offen x ∧ c xᶜ ∈ H then some (σ ⟨c xᶜ, g.2⟩) else none
  let w (t : Fin 3) : Fin k := σ.symm t
  have wH (t) : w t ∈ H := (σ.symm t).property
  have winj {s t : Fin 3} (e : w s = w t) : s = t := σ.symm.injective (Subtype.ext e)
  have key (x t) : f x = some t ↔ Offen x ∧ c xᶜ = w t := by
    constructor
    · intro e
      by_cases g : Offen x ∧ c xᶜ ∈ H
      · simp only [f, dite_eq_left g, Option.some.injEq] at e
        exact ⟨g.1, by simp only [w, ← e, Equiv.symm_apply_apply]⟩
      · simp [f, dite_eq_right g] at e
    · rintro ⟨o, e⟩
      have g : Offen x ∧ c xᶜ ∈ H := ⟨o, e ▸ wH t⟩
      simp only [f, dite_eq_left g, Option.some.injEq]
      exact σ.symm.injective (Subtype.ext (by simpa using e))
  have some_of {x} (o : Offen x) (g : c xᶜ ∈ H) : ∃ t, f x = some t :=
    ⟨σ ⟨c xᶜ, g⟩, by simp [f, o, g]⟩
  have sechs {t X} (g : GesperrtAlle f t X) : Sechs c (w t) fun y => Offen y ∧ Xᶜ ⊂ y := by
    obtain ⟨F, six, hF, anti⟩ := g
    have s : Sechs (Kern.dual c) (w t) fun x => Offen x ∧ x ⊂ X :=
      ⟨F, six, fun x hx => by
        obtain ⟨o, e⟩ := (key x t).mp (hF x hx).1
        exact ⟨e, o, (hF x hx).2.2⟩, fun x hx y hy => anti x hx y hy⟩
    refine s.dual.mono fun y hy => ⟨by simpa using hy.1.compl, ?_⟩
    have := compl_ssubset_compl.mpr hy.2
    rwa [compl_compl] at this
  have nicht {t X} (g : GesperrtAlle f t X) : 0 < X.card := by
    refine Finset.card_pos.mpr (ne_empty_iff_nonempty.mp ?_)
    rintro rfl
    obtain ⟨F, six, hF, _⟩ := g
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
    exact not_ssubset_empty x (hF x hx).2.2
  have off {X : Finset (Fin (m+9))} (pos : 0 < X.card) (kl : X.card ≤ 6) : Offen X :=
    offen_iff.mpr ⟨pos, by omega⟩
  have sperre (X t) (g : GesperrtAlle f t X) : f X ≠ some t := fun e => by
    obtain ⟨o, e⟩ := (key X t).mp e
    refine h.oben Xᶜ o.compl (e ▸ wH t) ?_
    rw [e]
    exact sechs g
  -- a set of at most `j` points lies in one of `j` points
  have voll (X : Finset (Fin (m+9))) (j : ℕ) (kl : X.card ≤ j) (j9 : j ≤ 9) :
      ∃ Y, X ⊆ Y ∧ Y.card = j := by
    obtain ⟨Y, XY, _, cY⟩ := exists_subsuperset_card_eq (subset_univ X) kl
      (by rw [card_univ, Fintype.card_fin]; omega)
    exact ⟨Y, XY, cY⟩
  refine lokal ⟨f, sperre, fun X nX kl => ?_, fun X kl t g => ?_, fun X kl s t ne a b => ?_,
    fun X kl => ?_, fun X kl s => ?_⟩
  · have o := off (Finset.card_pos.mpr (ne_empty_iff_nonempty.mp nX)) (by omega)
    exact some_of o (h.gesperrt_oben (m := m+7) (B := ∅) (empty_subset _) o.compl (by omega)
      (by simp) (by simpa [hP, hL, hH] using four))
  · have o := off (nicht g) (by omega)
    obtain ⟨s, fs⟩ := some_of o (h.gesperrt_oben (m := m+5) (B := {w t})
      (singleton_subset_iff.mpr (wH t)) o.compl (by omega)
      (fun r hr => by rw [mem_singleton.mp hr]; exact sechs g)
      (by rw [card_singleton, hP, hL, hH]; exact three))
    exact ⟨s, fun e => sperre X t g (e ▸ fs), fs⟩
  · have o := off (nicht a) (by omega)
    obtain ⟨r, fr⟩ := some_of o (h.gesperrt_oben (m := m+3) (B := {w s, w t})
      (insert_subset (wH s) (singleton_subset_iff.mpr (wH t))) o.compl (by omega)
      (fun r hr => by
        rcases mem_insert.mp hr with rfl | hr
        · exact sechs a
        · rw [mem_singleton.mp hr]; exact sechs b)
      (by rw [card_pair fun e => ne (winj e), hP, hL, hH]; exact two))
    exact ⟨r, fun e => sperre X s a (e ▸ fr), fun e => sperre X t b (e ▸ fr), fr⟩
  · obtain ⟨Y, XY, cY⟩ := voll X 9 kl (by omega)
    obtain ⟨t, tH, no⟩ := h.nicht_gesperrt (m := m) (Subset.refl H) (X := Y) (by omega) (by omega)
      (by rw [hP, hL, hH]; exact a9)
    refine ⟨σ ⟨t, tH⟩, fun g => no ?_⟩
    simpa only [w, Equiv.symm_apply_apply] using sechs (g.mono XY)
  · obtain ⟨Y, XY, cY⟩ := voll X 5 kl (by omega)
    obtain ⟨t, tH, no⟩ := h.nicht_gesperrt (m := m+4) (erase_subset (w s) H) (X := Y) (by omega)
      (by omega) (by rw [card_erase_of_mem (wH s), hP, hL, hH]; exact a5)
    obtain ⟨ts, tH⟩ := mem_erase.mp tH
    refine ⟨σ ⟨t, tH⟩, fun e => ts ?_, fun g => no ?_⟩
    · simp only [w, ← e, Equiv.symm_apply_apply]
    · simpa only [w, Equiv.symm_apply_apply] using sechs (g.mono XY)

/-- **P(k,3)** with `k = r+5` from P(k,4), P(k-1,3), P(k-2,2), A(k-2,4), A(k-3,4) and the local
exclusion on at most `4k-8` points. -/
theorem paar_drei {r n : ℕ} (lokal : LokalB n) (le : n ≤ 4*r+12)
    (p4 : ∀ s, Aus (r+5) (4*r+10) 4 4 s) (p3 : ∀ s, Aus (r+4) (4*r+8) 4 3 s)
    (p2 : ∀ s, Aus (r+3) (4*r+6) 4 2 s) (a2 : Anker (r+3) 4 (4*r+7))
    (a3 : Anker (r+2) 4 (4*r+3)) (s : ℕ) : Aus (r+5) (4*r+12) 4 3 s :=
  Aus.drei_oben (m := 4*r+3) (p := r+2) (lokal.mono le) p4 p3 p2 a2 a3 s

/-- P(k,3) for every `k = q+3 ≥ 8`: given directly while `4k-8 < n`, from P(k,4) afterwards. -/
theorem paar_drei_alle {n : ℕ} (lokal : LokalB n)
    (start : ∀ q, 5 ≤ q → 4*q+4 < n → ∀ s, Aus (q+3) (4*q+4) 4 3 s)
    (h : ∀ q, 5 ≤ q → n ≤ 4*q+4 → ∀ s, Aus (q+3) (4*q+2) 4 4 s) :
    ∀ q, 5 ≤ q → ∀ s, Aus (q+3) (4*q+4) 4 3 s := by
  have alle : ∀ q, 3 ≤ q → (∀ s, Aus (q+3) (4*q+6) 4 2 s) ∧ Anker (q+3) 4 (4*q+7) ∧
      (4 ≤ q → ∀ s, Aus (q+3) (4*q+4) 4 3 s) := by
    intro q
    induction q using Nat.strong_induction_on with
    | _ q ih =>
      intro three
      rcases (by omega : q = 3 ∨ 4 ≤ q) with rfl | big
      · exact ⟨sechs18, anker64, by omega⟩
      obtain ⟨r, rfl⟩ : ∃ r, q = r+1 := ⟨q-1, by omega⟩
      have old := ih r (by omega) (by omega)
      have a2 : Anker (r+2) 4 (4*r+3) := by
        rcases (by omega : r = 3 ∨ 4 ≤ r) with rfl | b
        · exact anker54
        · obtain ⟨t, rfl⟩ : ∃ t, r = t+1 := ⟨r-1, by omega⟩
          exact (ih t (by omega) (by omega)).2.1
      have p3 : ∀ s, Aus (r+4) (4*r+8) 4 3 s := by
        rcases (by omega : r = 3 ∨ 4 ≤ r) with rfl | b
        · exact sieben20voll
        by_cases lt : 4*(r+1)+4 < n
        · exact start (r+1) (by omega) lt
        obtain ⟨t, rfl⟩ : ∃ t, r = t+1 := ⟨r-1, by omega⟩
        have older := ih t (by omega) (by omega)
        have a3 : Anker (t+2) 4 (4*t+3) := by
          rcases (by omega : t = 3 ∨ 4 ≤ t) with rfl | b
          · exact anker54
          · obtain ⟨u, rfl⟩ : ∃ u, t = u+1 := ⟨t-1, by omega⟩
            exact (ih u (by omega) (by omega)).2.1
        exact paar_drei lokal (by omega) (h (t+2) (by omega) (by omega)) (old.2.2 b) older.1
          older.2.1 a3
      exact ⟨paar_zwei (by omega) p3 old.1 a2, Anker.vier (by omega) p3 old.1 old.2.1 a2,
        fun _ => p3⟩
  exact fun q five => (alle q (by omega)).2.2 (by omega)

/-- **The formula from the local exclusion on 24 points** and P(k,4), four lower and four upper
anchors in dimension `4k-10`, for every `k = q+3 ≥ 8`.  Both are only assumed here. -/
theorem formel_vier (lokal : LokalB 24) (h : ∀ q, 5 ≤ q → ∀ s, Aus (q+3) (4*q+2) 4 4 s) (k : ℕ) :
    IsLeast (dimensionen k 5) (4*k) ∧ IsLeast (dimensionen k 6) (4*k) :=
  formel_paar (lokalB_25.mp (lokal.mono (by omega)))
    (paar_drei_alle lokal (fun _ _ _ => by omega) fun q five _ => h q five) k

/-- The same from the local exclusion on 25 points, P(8,3), and P(k,4) for `k = q+3 ≥ 9`. -/
theorem formel_vier25 (lokal : LokalB 25) (p83 : ∀ s, Aus 8 24 4 3 s)
    (h : ∀ q, 6 ≤ q → ∀ s, Aus (q+3) (4*q+2) 4 4 s) (k : ℕ) :
    IsLeast (dimensionen k 5) (4*k) ∧ IsLeast (dimensionen k 6) (4*k) :=
  formel_paar (lokalB_25.mp lokal) (paar_drei_alle lokal (fun q a b => by
    obtain rfl : q = 5 := by omega
    exact p83) fun q _ b => h q (by omega)) k

/-- **Eight colours**, `R₈(D₅) = R₈(D₆) = 32`, from the local exclusion on 24 points and P(8,4). -/
theorem acht_bedingt (lokal : LokalB 24) (p84 : ∀ s, Aus 8 22 4 4 s) :
    IsLeast (dimensionen 8 5) 32 ∧ IsLeast (dimensionen 8 6) 32 := by
  have l25 : Lokal25b := lokalB_25.mp (lokal.mono (by omega))
  have p83 : ∀ s, Aus 8 24 4 3 s :=
    paar_drei (r := 3) lokal (by omega) p84 sieben20voll sechs18 anker64 anker54
  have p72 : ∀ s, Aus 7 22 4 2 s := paar_zwei (q := 3) le_rfl sieben20voll sechs18 anker54
  have a84 : Anker 8 4 27 := Anker.vier (q := 4) (by omega) p83 p72 anker74voll anker64
  have a72 : Anker 7 2 27 := anker72 l25.lokal25
  have klein (j : ℕ) (a : 4 ≤ j) (b : j ≤ 5) : Anker (j+2) 2 (4*j+7) := by
    rcases (by omega : j = 4 ∨ j = 5) with rfl | rfl
    · exact anker62
    · exact a72
  have bis := voll_bis 7 fun j a b => klein j a (by omega)
  have a83 : Anker 8 3 29 := Anker.drei l25 (q := 5) (by omega) a84
    (anker73_25 l25.lokal25 anker74voll anker63voll) anker62 (bis 5 (by omega)) (bis 6 (by omega))
  have a82 : Anker 8 2 31 := Anker.zwei (q := 6) (by omega) a83 a72 (bis 6 (by omega)).raute
  have up := (voll_bis 8 (fun j a b => by
    rcases (by omega : j ≤ 5 ∨ j = 6) with le | rfl
    · exact klein j a le
    · exact a82) 8 le_rfl).raute
  exact ⟨kleinste up (by omega) (by omega), kleinste up (by omega) (by omega)⟩

end Kern
