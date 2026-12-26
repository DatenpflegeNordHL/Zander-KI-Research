/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Kosten

/-! The local system on an open interval, for any number `k` of
colours and any dimension `d`.  Colours that no longer occur are dropped from the
palette `P`; they are never renamed.  `Auf D` is the system on a region `D`;
`System` is the case of the open cube. -/

open Finset
namespace Kern
variable {d n k : ℕ}

/-- Open cube: neither the bottom nor the top. -/
def Offen (x : Finset (Fin d)) : Prop := x ≠ ∅ ∧ x ≠ univ

instance : DecidablePred (Offen (d := d)) := fun x => by unfold Offen; infer_instance

/-- Six pairwise incomparable sets of colour `t` satisfying `Q`. -/
def Sechs (c : Finset (Fin d) → Fin k) (t : Fin k) (Q : Finset (Fin d) → Prop) : Prop :=
  ∃ F : Finset (Finset (Fin d)), F.card = 6 ∧ (∀ x ∈ F, c x = t ∧ Q x) ∧
    IsAntichain (· ⊆ ·) (F : Set (Finset (Fin d)))

/-- Palette `P`, lower anchors `L`, upper anchors `H`; all conditions refer only to
sets in the region `D`. -/
structure Auf (D : Finset (Fin d) → Prop) (c : Finset (Fin d) → Fin k)
    (P L H : Finset (Fin k)) : Prop where
  teilL : L ⊆ P
  teilH : H ⊆ P
  farben : ∀ x, D x → c x ∈ P
  frei : ∀ a b, D a → D b → c a = c b → ¬ Sechs c (c a) fun x => D x ∧ a ⊂ x ∧ x ⊂ b
  unten : ∀ b, D b → c b ∈ L → ¬ Sechs c (c b) fun x => D x ∧ x ⊂ b
  oben : ∀ a, D a → c a ∈ H → ¬ Sechs c (c a) fun x => D x ∧ a ⊂ x
  beide : ∀ t, t ∈ L → t ∈ H → ¬ Sechs c t D

abbrev System (c : Finset (Fin d) → Fin k) (P L H : Finset (Fin k)) : Prop := Auf Offen c P L H

theorem Sechs.mono {c : Finset (Fin d) → Fin k} {t : Fin k} {Q R : Finset (Fin d) → Prop}
    (h : Sechs c t Q) (qr : ∀ x, Q x → R x) : Sechs c t R := by
  obtain ⟨F, f, hF, anti⟩ := h
  exact ⟨F, f, fun x hx => ⟨(hF x hx).1, qr x (hF x hx).2⟩, anti⟩

/-! ### Duality -/

/-- Dual colouring: colour of the complement. -/
def dual (c : Finset (Fin d) → Fin k) : Finset (Fin d) → Fin k := fun x => c xᶜ

theorem dual_dual (c : Finset (Fin d) → Fin k) : dual (dual c) = c := by
  funext x; simp [dual]

theorem Offen.compl {x : Finset (Fin d)} (h : Offen x) : Offen xᶜ :=
  ⟨fun e => h.2 (by rw [← compl_compl x, e, compl_empty]),
   fun e => h.1 (by rw [← compl_compl x, e, compl_univ])⟩

theorem Sechs.dual {c : Finset (Fin d) → Fin k} {t : Fin k} {Q : Finset (Fin d) → Prop}
    (h : Sechs (dual c) t Q) : Sechs c t fun x => Q xᶜ := by
  obtain ⟨F, f, hF, anti⟩ := h
  refine ⟨F.image (·ᶜ), by rw [card_image_of_injective _ compl_injective, f], ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact ⟨(hF y hy).1, by simpa using (hF y hy).2⟩
  · intro x hx y hy ne sub
    obtain ⟨a, ha, rfl⟩ := mem_image.mp (mem_coe.mp hx)
    obtain ⟨b, hb, rfl⟩ := mem_image.mp (mem_coe.mp hy)
    exact anti hb ha (fun e => ne (by rw [e])) (compl_subset_compl.mp sub)

private theorem ssub_compl {a b : Finset (Fin d)} (h : a ⊂ bᶜ) : b ⊂ aᶜ := by
  have := compl_ssubset_compl.mpr h
  rwa [compl_compl] at this

private theorem compl_ssub {a b : Finset (Fin d)} (h : aᶜ ⊂ b) : bᶜ ⊂ a := by
  have := compl_ssubset_compl.mpr h
  rwa [compl_compl] at this

theorem Auf.dual {D : Finset (Fin d) → Prop} {c : Finset (Fin d) → Fin k} {P L H : Finset (Fin k)}
    (h : Auf D c P L H) : Auf (fun x => D xᶜ) (dual c) P H L where
  teilL := h.teilH
  teilH := h.teilL
  farben x hx := h.farben _ hx
  frei a b ha hb e s := h.frei _ _ hb ha e.symm (by
    have s := s.dual
    change Sechs c (c aᶜ) _ at s
    change c aᶜ = c bᶜ at e
    rw [e] at s
    exact s.mono fun x hx => ⟨by simpa using hx.1, compl_ssub hx.2.2, ssub_compl hx.2.1⟩)
  unten b hb m s := h.oben _ hb m (s.dual.mono fun x hx =>
    ⟨by simpa using hx.1, compl_ssub hx.2⟩)
  oben a ha m s := h.unten _ ha m (s.dual.mono fun x hx =>
    ⟨by simpa using hx.1, ssub_compl hx.2⟩)
  beide t l m s := h.beide t m l (s.dual.mono fun x hx => by simpa using hx)

theorem Auf.spiegel {c : Finset (Fin d) → Fin k} {P L H : Finset (Fin k)} (h : System c P L H) :
    System (Kern.dual c) P H L := by
  have e : (fun x : Finset (Fin d) => Offen xᶜ) = Offen := by
    funext x
    exact propext ⟨fun a => by simpa using a.compl, Offen.compl⟩
  have := h.dual
  rwa [e] at this

/-- Anchors may be forgotten. -/
theorem Auf.weniger {D : Finset (Fin d) → Prop} {c : Finset (Fin d) → Fin k}
    {P L H L' H' : Finset (Fin k)} (h : Auf D c P L H) (l : L' ⊆ L) (m : H' ⊆ H) :
    Auf D c P L' H' where
  teilL := l.trans h.teilL
  teilH := m.trans h.teilH
  farben := h.farben
  frei := h.frei
  unten b hb x := h.unten b hb (l x)
  oben a ha x := h.oben a ha (m x)
  beide t x y := h.beide t (l x) (m y)

/-! ### Restriction to an interval -/

/-- The colouring on the interval above `X` in the directions of `e`. -/
def teil (c : Finset (Fin d) → Fin k) (X : Finset (Fin d)) (e : Fin n ↪ Fin d) :
    Finset (Fin n) → Fin k := fun z => c (X ∪ z.map e)

section
variable {X : Finset (Fin d)} {e : Fin n ↪ Fin d}

private theorem dis (out : ∀ i, e i ∉ X) (z : Finset (Fin n)) : Disjoint X (z.map e) :=
  disjoint_right.mpr fun _ ha => by
    obtain ⟨i, _, rfl⟩ := mem_map.mp ha
    exact out i

theorem hebung_sub (out : ∀ i, e i ∉ X) {a b : Finset (Fin n)} :
    X ∪ a.map e ⊆ X ∪ b.map e ↔ a ⊆ b := by
  constructor
  · intro h i hi
    have := h (mem_union_right _ (mem_map_of_mem e hi))
    rcases mem_union.mp this with m | m
    · exact (out i m).elim
    · exact (mem_map' e).mp m
  · exact fun h => union_subset_union (Subset.refl _) (map_subset_map.mpr h)

theorem hebung_ssub (out : ∀ i, e i ∉ X) {a b : Finset (Fin n)} :
    X ∪ a.map e ⊂ X ∪ b.map e ↔ a ⊂ b := by
  simp only [ssubset_iff_subset_not_subset, hebung_sub out]

theorem hebung_card (out : ∀ i, e i ∉ X) (z : Finset (Fin n)) :
    (X ∪ z.map e).card = X.card + z.card := by
  rw [card_union_of_disjoint (dis out z), card_map]

private theorem ueber (out : ∀ i, e i ∉ X) {z : Finset (Fin n)} (h : Offen z) : X ⊂ X ∪ z.map e := by
  have := (hebung_ssub out (a := ∅) (b := z)).mpr (empty_ssubset.mpr (ne_empty_iff_nonempty.mp h.1))
  simpa using this

private theorem unter (out : ∀ i, e i ∉ X) {z : Finset (Fin n)} (h : Offen z) :
    X ∪ z.map e ⊂ X ∪ univ.map e :=
  (hebung_ssub out).mpr (ssubset_univ_iff.mpr h.2)

theorem Sechs.heben (out : ∀ i, e i ∉ X) {c : Finset (Fin d) → Fin k} {t : Fin k}
    {Q : Finset (Fin n) → Prop} {R : Finset (Fin d) → Prop} (h : Sechs (teil c X e) t Q)
    (qr : ∀ z, Q z → R (X ∪ z.map e)) : Sechs c t R := by
  obtain ⟨F, f, hF, anti⟩ := h
  have inj : Function.Injective fun z : Finset (Fin n) => X ∪ z.map e := fun a b eq =>
    Subset.antisymm ((hebung_sub out).mp (Eq.subset eq)) ((hebung_sub out).mp (Eq.subset eq.symm))
  refine ⟨F.image fun z => X ∪ z.map e, by rw [card_image_of_injective _ inj, f], ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact ⟨(hF y hy).1, qr y (hF y hy).2⟩
  · intro x hx y hy ne sub
    obtain ⟨a, ha, rfl⟩ := mem_image.mp (mem_coe.mp hx)
    obtain ⟨b, hb, rfl⟩ := mem_image.mp (mem_coe.mp hy)
    exact anti ha hb (fun e => ne (by rw [e])) ((hebung_sub out).mp sub)

/-- **Inheritance.**  A hit at or below `X` makes its colour a lower anchor of the
interval, a hit at or above the new top an upper anchor.  For a colour that then lies
in both lists the total width bound follows. -/
theorem Auf.einschraenken {D : Finset (Fin d) → Prop} {c : Finset (Fin d) → Fin k}
    {P L H P' L' H' : Finset (Fin k)} (h : Auf D c P L H) (out : ∀ i, e i ∉ X)
    (LP : L' ⊆ P') (HP : H' ⊆ P')
    (dom : ∀ z, Offen z → D (X ∪ z.map e) ∧ c (X ∪ z.map e) ∈ P')
    (lo : ∀ t ∈ L', t ∈ L ∨ ∃ g, D g ∧ c g = t ∧ g ⊆ X)
    (hi : ∀ t ∈ H', t ∈ H ∨ ∃ g, D g ∧ c g = t ∧ X ∪ univ.map e ⊆ g) :
    System (teil c X e) P' L' H' where
  teilL := LP
  teilH := HP
  farben z hz := (dom z hz).2
  frei a b ha hb eq s := h.frei _ _ (dom a ha).1 (dom b hb).1 eq
    (s.heben out fun z hz => ⟨(dom z hz.1).1, (hebung_ssub out).mpr hz.2.1, (hebung_ssub out).mpr hz.2.2⟩)
  unten b hb m s := by
    rcases lo _ m with old | ⟨g, Dg, cg, gX⟩
    · exact h.unten _ (dom b hb).1 old
        (s.heben out fun z hz => ⟨(dom z hz.1).1, (hebung_ssub out).mpr hz.2⟩)
    · refine h.frei g _ Dg (dom b hb).1 cg ?_
      rw [cg]
      exact s.heben out fun z hz =>
        ⟨(dom z hz.1).1, gX.trans_ssubset (ueber out hz.1), (hebung_ssub out).mpr hz.2⟩
  oben a ha m s := by
    rcases hi _ m with old | ⟨g, Dg, cg, Yg⟩
    · exact h.oben _ (dom a ha).1 old
        (s.heben out fun z hz => ⟨(dom z hz.1).1, (hebung_ssub out).mpr hz.2⟩)
    · exact h.frei _ g (dom a ha).1 Dg cg.symm (s.heben out fun z hz =>
        ⟨(dom z hz.1).1, (hebung_ssub out).mpr hz.2, (unter out hz.1).trans_subset Yg⟩)
  beide t l m s := by
    rcases lo _ l with old | ⟨g, Dg, cg, gX⟩ <;> rcases hi _ m with old' | ⟨f, Df, cf, Yf⟩
    · exact h.beide t old old' (s.heben out fun z hz => (dom z hz).1)
    · subst cf
      exact h.unten f Df old (s.heben out fun z hz =>
        ⟨(dom z hz).1, (unter out hz).trans_subset Yf⟩)
    · subst cg
      exact h.oben g Dg old' (s.heben out fun z hz =>
        ⟨(dom z hz).1, gX.trans_ssubset (ueber out hz)⟩)
    · subst cg
      exact h.frei g f Dg Df cf.symm (s.heben out fun z hz =>
        ⟨(dom z hz).1, gX.trans_ssubset (ueber out hz), (unter out hz).trans_subset Yf⟩)

end

/-- Free coordinates of the interval from `X` to `Y`, numbered by `Fin n`. -/
theorem koordinaten {X Y : Finset (Fin d)} (XY : X ⊆ Y) (size : Y.card = X.card + n) :
    ∃ e : Fin n ↪ Fin d, (∀ i, e i ∉ X) ∧ X ∪ univ.map e = Y ∧
      ∀ x, X ⊆ x → x ⊆ Y → ∃ z : Finset (Fin n), X ∪ z.map e = x := by
  have cd : (Y \ X).card = n := by rw [card_sdiff_of_subset XY]; omega
  let r : Fin n ≃ ↥(Y \ X) := (equivFinOfCardEq cd).symm
  let e : Fin n ↪ Fin d := r.toEmbedding.trans (Function.Embedding.subtype _)
  have mem (i) : e i ∈ Y \ X := (r i).property
  have sur (a) (ha : a ∈ Y \ X) : ∃ i, e i = a := ⟨r.symm ⟨a, ha⟩, by simp [e]⟩
  have all (x : Finset (Fin d)) (Xx : X ⊆ x) (xY : x ⊆ Y) :
      X ∪ (univ.filter fun i => e i ∈ x).map e = x := by
    ext a
    simp only [mem_union, mem_map, mem_filter, mem_univ, true_and]
    constructor
    · rintro (a' | ⟨i, hi, rfl⟩)
      · exact Xx a'
      · exact hi
    · intro ax
      by_cases aX : a ∈ X
      · exact .inl aX
      · obtain ⟨i, rfl⟩ := sur a (mem_sdiff.mpr ⟨xY ax, aX⟩)
        exact .inr ⟨i, ax, rfl⟩
  refine ⟨e, fun i => (mem_sdiff.mp (mem i)).2, ?_, fun x a b => ⟨_, all x a b⟩⟩
  have := all Y XY (Subset.refl _)
  rwa [filter_true_of_mem (fun i _ => (mem_sdiff.mp (mem i)).1)] at this

/-- `einschraenken` for the interval from `X` to `Y`, in the original coordinates. -/
theorem Auf.intervall {D : Finset (Fin d) → Prop} {c : Finset (Fin d) → Fin k}
    {P L H P' L' H' : Finset (Fin k)} (h : Auf D c P L H) {X Y : Finset (Fin d)} (XY : X ⊆ Y)
    (size : Y.card = X.card + n) (LP : L' ⊆ P') (HP : H' ⊆ P')
    (dom : ∀ x, X ⊂ x → x ⊂ Y → D x ∧ c x ∈ P')
    (lo : ∀ t ∈ L', t ∈ L ∨ ∃ g, D g ∧ c g = t ∧ g ⊆ X)
    (hi : ∀ t ∈ H', t ∈ H ∨ ∃ g, D g ∧ c g = t ∧ Y ⊆ g) :
    ∃ e : Fin n ↪ Fin d, (∀ i, e i ∉ X) ∧ X ∪ univ.map e = Y ∧ System (teil c X e) P' L' H' := by
  obtain ⟨e, out, top, _⟩ := koordinaten XY size
  subst top
  exact ⟨e, out, rfl, h.einschraenken out LP HP
    (fun z hz => dom _ (ueber out hz) (unter out hz)) lo hi⟩

theorem offen_zwischen {X Y x : Finset (Fin d)} (a : X ⊂ x) (b : x ⊂ Y) : Offen x :=
  ⟨fun e => by rw [e] at a; exact not_ssubset_empty _ a,
   fun e => by rw [e] at b; exact b.not_subset (subset_univ _)⟩

/-- The interval from `X` to `Y` when only anchors change. -/
theorem Auf.ausschnitt {c : Finset (Fin d) → Fin k} {P L H L' H' : Finset (Fin k)}
    (h : System c P L H) {X Y : Finset (Fin d)} (XY : X ⊆ Y) (size : Y.card = X.card + n)
    (lo : ∀ t ∈ L', t ∈ L ∨ ∃ g, Offen g ∧ c g = t ∧ g ⊆ X)
    (hi : ∀ t ∈ H', t ∈ H ∨ ∃ g, Offen g ∧ c g = t ∧ Y ⊆ g) :
    ∃ e : Fin n ↪ Fin d, (∀ i, e i ∉ X) ∧ X ∪ univ.map e = Y ∧ System (teil c X e) P L' H' := by
  refine h.intervall XY size ?_ ?_ (fun x a b => ?_) lo hi
  · intro t ht
    rcases lo t ht with a | ⟨g, Dg, rfl, _⟩
    · exact h.teilL a
    · exact h.farben g Dg
  · intro t ht
    rcases hi t ht with a | ⟨g, Dg, rfl, _⟩
    · exact h.teilH a
    · exact h.farben g Dg
  · have o := offen_zwischen a b
    exact ⟨o, h.farben x o⟩

/-! ### Blocked anchors -/

/-- Six incomparable anchor hits strictly below `X` block the colour on and above `X`. -/
theorem Auf.gesperrt {D : Finset (Fin d) → Prop} {c : Finset (Fin d) → Fin k}
    {P L H : Finset (Fin k)} (h : Auf D c P L H) {t : Fin k} (tL : t ∈ L) {X : Finset (Fin d)}
    (six : Sechs c t fun x => D x ∧ x ⊂ X) {x : Finset (Fin d)} (Dx : D x) (Xx : X ⊆ x) :
    c x ≠ t := by
  rintro rfl
  exact h.unten x Dx tL (six.mono fun y hy => ⟨hy.1, hy.2.trans_subset Xx⟩)

theorem Auf.gesperrt_einseitig {D : Finset (Fin d) → Prop} {c : Finset (Fin d) → Fin k}
    {P L H : Finset (Fin k)} (h : Auf D c P L H) {t : Fin k} (tL : t ∈ L)
    {Q : Finset (Fin d) → Prop} (six : Sechs c t fun x => D x ∧ Q x) : t ∉ H :=
  fun tH => h.beide t tL tH (six.mono fun _ hy => hy.1)

/-- **Blocking.**  The lower anchors in `B` are blocked at the hit `X`.  Above `X` they
disappear from the palette, and the colour of `X` is a lower anchor. -/
theorem Auf.sperren {c : Finset (Fin d) → Fin k} {P L H : Finset (Fin k)} (h : System c P L H)
    {B : Finset (Fin k)} (BL : B ⊆ L) {X : Finset (Fin d)} (oX : Offen X) (size : d = X.card + n)
    (six : ∀ t ∈ B, Sechs c t fun x => Offen x ∧ x ⊂ X) :
    Disjoint B H ∧ c X ∉ B ∧ ∃ e : Fin n ↪ Fin d, (∀ i, e i ∉ X) ∧ X ∪ univ.map e = univ ∧
      System (teil c X e) (P \ B) (insert (c X) (L \ B)) H := by
  have BH : Disjoint B H := disjoint_left.mpr fun t tB => h.gesperrt_einseitig (BL tB) (six t tB)
  have cB (x) (ox : Offen x) (Xx : X ⊆ x) : c x ∉ B := fun m =>
    h.gesperrt (BL m) (six _ m) ox Xx rfl
  refine ⟨BH, cB X oX (Subset.refl _), ?_⟩
  refine h.intervall (subset_univ X) (by rw [card_univ, Fintype.card_fin]; exact size) ?_ ?_ ?_ ?_
    (fun t ht => .inl ht)
  · exact insert_subset (mem_sdiff.mpr ⟨h.farben X oX, cB X oX (Subset.refl _)⟩)
      (sdiff_subset_sdiff h.teilL (Subset.refl _))
  · exact fun t ht => mem_sdiff.mpr ⟨h.teilH ht, disjoint_right.mp BH ht⟩
  · intro x a b
    have ox := offen_zwischen a b
    exact ⟨ox, mem_sdiff.mpr ⟨h.farben x ox, cB x ox a.subset⟩⟩
  · intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · exact .inr ⟨X, oX, rfl, Subset.refl _⟩
    · exact .inl (mem_sdiff.mp ht).1

/-! ### Entry from a colouring of the full cube -/

/-- A monochromatic induced copy of `D_j`. -/
def Raute (j : ℕ) (c : Finset (Fin d) → Fin k) : Prop :=
  ∃ (lo hi : Finset (Fin d)) (m : Fin j → Finset (Fin d)),
    c lo = c hi ∧ (∀ i, c (m i) = c lo) ∧ (∀ i, lo ⊂ m i ∧ m i ⊂ hi) ∧
    ∀ i j, i ≠ j → ¬ m i ⊆ m j

/-- A colouring without `D₆` is a system without anchors on the whole cube.  Together with
`Auf.intervall` this yields the open interval between actual hits. -/
theorem Auf.wuerfel {c : Finset (Fin d) → Fin k} (h : ¬ Raute 6 c) :
    Auf (fun _ => True) c univ ∅ ∅ where
  teilL := empty_subset _
  teilH := empty_subset _
  farben _ _ := mem_univ _
  frei a b _ _ e s := by
    obtain ⟨F, f, hF, anti⟩ := s
    let r := (equivFinOfCardEq f).symm
    exact h ⟨a, b, fun i => r i, e, fun i => (hF _ (r i).property).1,
      fun i => (hF _ (r i).property).2.2, fun i j ne sub => anti (r i).property (r j).property
        (fun eq => ne (r.injective (Subtype.ext eq))) sub⟩
  unten _ _ m := by simp at m
  oben _ _ m := by simp at m
  beide _ m := by simp at m

end Kern
