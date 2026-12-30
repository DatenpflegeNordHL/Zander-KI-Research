/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.Eins8b

open Finset
namespace Kern

set_option maxRecDepth 8192

theorem eins8_vierer_ueber {α : Type*} [DecidableEq α] {A p : Finset α} (pA : p ⊆ A) {n m : ℕ}
    (cA : A.card = n + p.card) :
    ((A.powersetCard (m + p.card)).filter fun Q => p ⊆ Q).card ≤ n.choose m := by
  have e : (A \ p).card = n := by rw [card_sdiff_of_subset pA]; omega
  rw [← e, ← card_powersetCard]
  refine card_le_card_of_injOn (fun Q => Q \ p) (fun Q hQ => ?_) fun Q hQ R hR eq => ?_
  · obtain ⟨hQ, pQ⟩ := mem_filter.mp (mem_coe.mp hQ)
    obtain ⟨QA, cQ⟩ := mem_powersetCard.mp hQ
    exact mem_coe.mpr (mem_powersetCard.mpr ⟨sdiff_subset_sdiff QA (Subset.refl _), by
      rw [card_sdiff_of_subset pQ]; omega⟩)
  · rw [← union_sdiff_of_subset (mem_filter.mp (mem_coe.mp hQ)).2,
      ← union_sdiff_of_subset (mem_filter.mp (mem_coe.mp hR)).2]
    exact congrArg (p ∪ ·) eq

section
variable {k : ℕ} {c : Finset (Fin 22) → Fin k} {P L H : Finset (Fin k)} {t : Fin k}

theorem eins8_eq {a s : Fin k} (hs : s ∈ insert a (∅ : Finset (Fin k))) : a = s := by
  simpa using (show a = s ↔ s = a from eq_comm).mpr (by simpa using hs)

/-- `X` blocks all colours that are only lower anchors. -/
def Eins8Sperrt (c : Finset (Fin 22) → Fin k) (L H : Finset (Fin k)) (X : Finset (Fin 22)) : Prop :=
  ∀ s ∈ L \ H, Sechs c s fun y => Offen y ∧ y ⊂ X

theorem Eins8.palette (h : Eins8 c P L H) : (P \ (L \ H)).card = 5 := by
  have := card_sdiff_add_card_inter L H
  rw [card_sdiff_of_subset (sdiff_subset.trans h.st.teilL), h.p8]
  have := h.l4; have := h.s1
  omega

theorem Eins8.oben_drin (h : Eins8 c P L H) : H ⊆ P \ (L \ H) := fun _ hs =>
  mem_sdiff.mpr ⟨h.st.teilH hs, fun m => (mem_sdiff.mp m).2 hs⟩

theorem Eins8.darueber (h : Eins8 c P L H) {X : Finset (Fin 22)} (sp : Eins8Sperrt c L H X)
    {x : Finset (Fin 22)} (ox : Offen x) (Xx : X ⊆ x) : c x ∈ P \ (L \ H) :=
  mem_sdiff.mpr ⟨h.st.farben x ox, fun m =>
    h.st.gesperrt (mem_sdiff.mp m).1 (sp _ m) ox Xx rfl⟩

theorem Eins8.t_mem (hT : L ∩ H = {t}) : t ∈ L ∧ t ∈ H :=
  mem_inter.mp (hT ▸ mem_singleton_self t)

theorem Eins8.t_fuenf (h : Eins8 c P L H) (hT : L ∩ H = {t}) {F : Finset (Finset (Fin 22))} {r : ℕ}
    (hF : ∀ x ∈ F, c x = t ∧ Offen x) (rk : ∀ x ∈ F, x.card = r) : F.card ≤ 5 :=
  eins8_fuenf (h.st.beide t (Eins8.t_mem hT).1 (Eins8.t_mem hT).2) hF rk

theorem Eins8.t_ueber (h : Eins8 c P L H) (hT : L ∩ H = {t}) (Z : Finset (Fin 22)) (q : ℕ) :
    (eins8Ueber c Z t q).card ≤ 5 :=
  h.t_fuenf hT (r := Z.card + q) (fun _ hx => ((mem_filter.mp hx).2.1).symm)
    fun _ hx => (mem_filter.mp hx).2.2.2

theorem Eins8.rechnung (h : Eins8 c P L H) (hT : L ∩ H = {t}) {X Z : Finset (Fin 22)}
    (sp : Eins8Sperrt c L H X) (XZ : X ⊆ Z) {n : ℕ} (size : Z.card + n = 22)
    {b : Fin k} {A : Finset (Fin k)} (B R : Finset (Fin k)) (bH : b ∈ H) (bt : b ≠ t)
    (tA : t ∉ A) (AH : ∀ a ∈ A, a ∉ H) (hB : ∀ s ∈ B, s ∈ P ∧ s ∉ L ∧ s ∉ H ∧ s ∉ A)
    (weg : ∀ x, Offen x → Z ⊂ x → c x ∉ B)
    (lo : ∀ a ∈ insert b A, ∃ g, Offen g ∧ X ⊆ g ∧ g ⊆ Z ∧ c g = a)
    (hR : ∀ s ∈ R, s ∈ P ∧ s ∉ L ∧ s ∉ H ∧ s ∉ A ∧ s ∉ B)
    (m : Fin k → ℕ → ℕ)
    (lim : ∀ s ∈ insert t R, ∀ q, 0 < q → q < n → (eins8Ueber c Z s q).card ≤ m s q)
    {α β γ : ℕ} (zA : A.card = α) (zB : B.card = β) (zR : R.card = γ)
    {u : ℕ} {w : List ℕ} {V : ℕ} (hV : ∑ s ∈ insert t R, eins8Direkt u n w (m s) ≤ V)
    (z : (decide (w.length + 1 = n ∧ kosten u (4 - β - γ) n (1 + α) 3 1
      false false w + V < u * w.sum)) = true) : False := by
  subst zA zB zR
  obtain ⟨tL, tH⟩ := Eins8.t_mem hT
  have tP := h.st.teilH tH
  have pal := h.palette
  have bL : b ∉ L := fun m => bt (mem_singleton.mp (hT ▸ mem_inter.mpr ⟨m, bH⟩))
  have inP {s} (hs : s ∈ insert b A) : s ∈ P \ (L \ H) := by
    obtain ⟨g, og, Xg, _, rfl⟩ := lo s hs
    exact h.darueber sp og Xg
  have BP : B ⊆ P \ (L \ H) := fun s hs =>
    mem_sdiff.mpr ⟨(hB s hs).1, fun m => (hB s hs).2.1 (mem_sdiff.mp m).1⟩
  have tB : t ∉ B := fun m => (hB t m).2.2.1 tH
  have tR : t ∉ R := fun m => (hR t m).2.2.1 tH
  have bA : b ∉ A := fun m => AH b m bH
  have bR : b ∉ R := fun m => (hR b m).2.2.1 bH
  have eL : insert t (insert b A) \ insert t R = insert b A := by
    ext s
    simp only [mem_sdiff, mem_insert]
    constructor
    · rintro ⟨rfl | r, a⟩
      · exact (a (.inl rfl)).elim
      · exact r
    · intro r
      refine ⟨.inr r, ?_⟩
      rintro (rfl | m)
      · rcases r with r | r
        · exact bt r.symm
        · exact tA r
      · rcases r with rfl | r
        · exact bR m
        · exact (hR s m).2.2.2.1 r
  have eH : H \ insert t R = H.erase t := by
    ext s
    simp only [mem_sdiff, mem_insert, mem_erase]
    constructor
    · rintro ⟨a, b⟩
      exact ⟨fun e => b (.inl e), a⟩
    · rintro ⟨a, b⟩
      exact ⟨b, fun e => e.elim a fun m => (hR s m).2.2.1 b⟩
  refine h.st.eins8_ueber (Z := Z) (n := n) (P' := (P \ (L \ H)) \ B)
    (L' := insert t (insert b A)) (R := insert t R) size.symm ?_ ?_ ?_ ?_ ?_ m lim (p := 4 - B.card - R.card)
    (l := 1 + A.card) (j := 3) (s := 1) ?_ ?_ ?_ ?_ hV z
  · refine insert_subset (mem_sdiff.mpr ⟨h.oben_drin tH, tB⟩) fun s hs =>
      mem_sdiff.mpr ⟨inP hs, fun m => ?_⟩
    rcases mem_insert.mp hs with rfl | hs
    · exact (hB s m).2.2.1 bH
    · exact (hB s m).2.2.2 hs
  · exact fun s hs => mem_sdiff.mpr ⟨h.oben_drin hs, fun m => (hB s m).2.2.1 hs⟩
  · exact fun x ox Zx => mem_sdiff.mpr ⟨h.darueber sp ox (XZ.trans Zx.subset), weg x ox Zx⟩
  · intro s hs
    rcases mem_insert.mp hs with rfl | hs
    · exact .inl tL
    · obtain ⟨g, og, _, gZ, e⟩ := lo s hs
      exact .inr ⟨g, og, e, gZ⟩
  · refine insert_subset (mem_sdiff.mpr ⟨h.oben_drin tH, tB⟩) fun s hs => ?_
    obtain ⟨a, b, _, _, e⟩ := hR s hs
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨a, fun m => b (mem_sdiff.mp m).1⟩, e⟩
  · have sub : insert t R ⊆ (P \ (L \ H)) \ B := by
      refine insert_subset (mem_sdiff.mpr ⟨h.oben_drin tH, tB⟩) fun s hs => ?_
      obtain ⟨a, b, _, _, e⟩ := hR s hs
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨a, fun m => b (mem_sdiff.mp m).1⟩, e⟩
    rw [card_sdiff_of_subset sub, card_sdiff_of_subset BP, card_insert_of_notMem tR, pal]
    omega
  · rw [eL, card_insert_of_notMem bA]; omega
  · rw [eH, card_erase_of_mem tH, h.h4]
  · rw [eL, eH, insert_inter_of_mem (mem_erase.mpr ⟨bt, bH⟩),
      show A ∩ H.erase t = ∅ from disjoint_iff_inter_eq_empty.mp (disjoint_left.mpr fun a ha m =>
        AH a ha (mem_of_mem_erase m))]
    simp

theorem Eins8.nah (h : Eins8 c P L H) (hT : L ∩ H = {t}) {X : Finset (Fin 22)} (X9 : X.card = 9)
    (sp : Eins8Sperrt c L H X) (cX : c X ≠ t)
    (one : (Xᶜ.filter fun a => c (insert a X) = t).card ≤ 1) : False := by
  obtain ⟨tL, tH⟩ := Eins8.t_mem hT
  have oX : Offen X := offen_iff.mpr (by omega)
  have Xc : Xᶜ.card = 13 := by rw [card_compl, Fintype.card_fin, X9]
  have og {Z} (XZ : X ⊆ Z) (Z15 : Z.card < 22) : Offen Z :=
    offen_iff.mpr ⟨by have := card_le_card XZ; omega, Z15⟩

  have UH : c X ∉ H := fun m => by
    refine h.rechnung hT sp (Subset.refl X) (n := 13) (by omega) (b := c X) (A := ∅) ∅ ∅ m cX
      (by simp) (by simp) (by simp) (by simp) (fun s hs => ⟨X, oX, Subset.refl _, Subset.refl _, eins8_eq hs⟩) (by simp) (fun _ q => if q = 1 then 1 else 5) (fun s hs q _ _ => ?_)
      (α := 0) (β := 0) (γ := 0) (by simp) (by simp) (by simp) (u := einheit) (w := [6,6,7,7,5,6,4,6,0,12,0,0])
      (V := eins8Direkt einheit 13 [6,6,7,7,5,6,4,6,0,12,0,0] fun q => if q = 1 then 1 else 5)
      (by simp) (by decide +kernel)
    obtain rfl : s = t := by simpa using hs
    by_cases q1 : q = 1
    · subst q1
      refine le_trans (card_le_card_of_surjOn (fun a => insert a X) fun x hx => ?_) one
      obtain ⟨_, ⟨ox, cx⟩, Xx, xc⟩ := mem_filter.mp (mem_coe.mp hx)
      obtain ⟨a, ha⟩ := card_eq_one.mp (show (x \ X).card = 1 by
        rw [card_sdiff_of_subset Xx.subset]; omega)
      have e : insert a X = x := by
        rw [insert_eq, ← ha, sdiff_union_of_subset Xx.subset]
      have ax : a ∈ x \ X := by simp [ha]
      exact ⟨a, mem_coe.mpr (mem_filter.mpr ⟨mem_compl.mpr (mem_sdiff.mp ax).2, by rw [e, cx]⟩), e⟩
    · rw [ite_eq_right q1]; exact h.t_ueber hT X q
  have UP := h.st.farben X oX
  have UL : c X ∉ L := fun m =>
    (mem_sdiff.mp (h.darueber sp oX (Subset.refl _))).2 (mem_sdiff.mpr ⟨m, UH⟩)
  have Ut : t ≠ c X := cX.symm

  have drei {x} (ox : Offen x) (Xx : X ⊆ x) (ne : c x ≠ c X) : c x ∈ H := by
    by_contra xH
    have p1 := h.darueber sp ox Xx
    have p2 := h.darueber sp oX (Subset.refl _)
    have sub : insert (c x) (insert (c X) H) ⊆ P \ (L \ H) :=
      insert_subset p1 (insert_subset p2 h.oben_drin)
    have := card_le_card sub
    rw [h.palette, card_insert_of_notMem (by simp [ne, xH]), card_insert_of_notMem UH, h.h4] at this
    omega

  have eins (a) (ha : a ∈ Xᶜ) (ne : c (insert a X) ≠ t) : c (insert a X) = c X := by
    by_contra nU
    have Zc : (insert a X).card = 10 := by rw [card_insert_of_notMem (mem_compl.mp ha), X9]
    have XZ := subset_insert a X
    have oZ := og XZ (by omega)
    refine h.rechnung hT sp XZ (n := 12) (by omega) (b := c (insert a X)) (A := {c X}) ∅ ∅
      (drei oZ XZ nU) ne (by simpa using Ut) (by simpa using UH) (by simp) (by simp) (fun s hs => ?_)
      (by simp) (fun _ _ => 5) (fun s hs q _ _ => ?_)
      (α := 1) (β := 0) (γ := 0) (by simp) (by simp) (by simp) (u := einheit) (w := [0,2,2,0,2,1,2,0,2,2,0])
      (V := eins8Direkt einheit 12 [0,2,2,0,2,1,2,0,2,2,0] fun _ => 5)
      (by simp) (by decide +kernel)
    · rcases mem_insert.mp hs with rfl | hs
      · exact ⟨_, oZ, XZ, Subset.refl _, rfl⟩
      · exact ⟨X, oX, Subset.refl _, XZ, (mem_singleton.mp hs).symm⟩
    · obtain rfl : s = t := by simpa using hs
      exact h.t_ueber hT _ q

  obtain ⟨A, x₀, x₀X, x₀A, AX, A12, hA⟩ : ∃ (A : Finset (Fin 22)) (x₀ : Fin 22), x₀ ∈ Xᶜ ∧ x₀ ∉ A ∧
      insert x₀ A = Xᶜ ∧ A.card = 12 ∧ ∀ a ∈ A, c (insert a X) = c X := by
    have : ∃ x₀ ∈ Xᶜ, (Xᶜ.filter fun a => c (insert a X) = t) ⊆ {x₀} := by
      rcases (Xᶜ.filter fun a => c (insert a X) = t).eq_empty_or_nonempty with e | ⟨a, ha⟩
      · obtain ⟨a, ha⟩ := card_pos.mp (show 0 < Xᶜ.card by omega)
        exact ⟨a, ha, by rw [e]; exact empty_subset _⟩
      · exact ⟨a, (mem_filter.mp ha).1, fun b hb => mem_singleton.mpr (card_le_one.mp one b hb a ha)⟩
    obtain ⟨x₀, m, sub⟩ := this
    refine ⟨Xᶜ.erase x₀, x₀, m, notMem_erase _ _, insert_erase m, by
      rw [card_erase_of_mem m, Xc], fun a ha => ?_⟩
    obtain ⟨ne, aX⟩ := mem_erase.mp ha
    exact eins a aX fun e => ne (mem_singleton.mp (sub (mem_filter.mpr ⟨aX, e⟩)))
  have AXc : A ⊆ Xᶜ := AX ▸ subset_insert _ _
  have aus {a} (ha : a ∈ A) : a ∉ X := mem_compl.mp (AXc ha)

  have sechsA {x} (ox : Offen x) (Xx : X ⊆ x) (six : 6 ≤ (x ∩ A).card)
      (groesser : 16 ≤ x.card ∨ x₀ ∉ x ∧ 15 ≤ x.card) : c x ≠ c X := by
    intro e
    refine h.st.frei X x oX ox e.symm (sechs_ebene (F := (x ∩ A).image fun a => insert a X) (r := 10)
      ?_ (fun y hy => ?_) fun y hy => ?_)
    · rw [card_image_of_injOn]
      · exact six
      · intro a ha b hb eq
        have aA := (mem_inter.mp (mem_coe.mp ha)).2
        have : a ∈ insert b X := by rw [← show insert a X = insert b X from eq]; exact mem_insert_self _ _
        exact (mem_insert.mp this).resolve_right (aus aA)
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
      obtain ⟨ax, aA⟩ := mem_inter.mp ha
      have cd : (insert a X).card = 10 := by rw [card_insert_of_notMem (aus aA), X9]
      exact ⟨hA a aA, og (subset_insert _ _) (by omega), ssubset_insert (aus aA),
        Finset.ssubset_iff_subset_ne.mpr ⟨insert_subset ax Xx, fun eq => by rw [eq] at cd; omega⟩⟩
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
      rw [card_insert_of_notMem (aus (mem_inter.mp ha).2), X9]

  have teile {x} (Xx : X ⊆ x) : x.card = 9 + (x ∩ A).card + (if x₀ ∈ x then 1 else 0) := by
    have e : x \ X = if x₀ ∈ x then insert x₀ (x ∩ A) else x ∩ A := by
      ext a
      have : a ∉ X ↔ a = x₀ ∨ a ∈ A := by rw [← mem_insert, AX, mem_compl]
      split <;> rename_i m <;> simp only [mem_sdiff, mem_insert, mem_inter, this]
      · constructor
        · rintro ⟨p, r | r⟩
          · exact .inl r
          · exact .inr ⟨p, r⟩
        · rintro (rfl | ⟨p, r⟩)
          · exact ⟨m, .inl rfl⟩
          · exact ⟨p, .inr r⟩
      · constructor
        · rintro ⟨p, rfl | r⟩
          · exact (m p).elim
          · exact ⟨p, r⟩
        · exact fun ⟨p, r⟩ => ⟨p, .inr r⟩
    have cd := card_sdiff_add_card_eq_card Xx
    rw [e, X9] at cd
    split at cd <;> rename_i m
    · rw [card_insert_of_notMem fun a => x₀A (mem_inter.mp a).2] at cd
      simp only [m, ite_true]; omega
    · simp only [m, ite_false]; omega

  have zwei (p) (pA : p ⊆ A) (p2 : p.card = 2) (ne : c (X ∪ p) ≠ t) : c (X ∪ p) = c X := by
    by_contra nU
    have dis : Disjoint X p := disjoint_right.mpr fun a ha => aus (pA ha)
    have Zc : (X ∪ p).card = 11 := by rw [card_union_of_disjoint dis, X9, p2]
    have XZ : X ⊆ X ∪ p := subset_union_left
    have oZ := og XZ (by omega)
    have x₀Z : x₀ ∉ X ∪ p := fun m =>
      (mem_union.mp m).elim (mem_compl.mp x₀X) fun m => x₀A (pA m)
    refine h.rechnung hT sp XZ (n := 11) (by omega) (b := c (X ∪ p)) (A := ∅) ∅ {c X}
      (drei oZ XZ nU) ne (by simp) (by simp) (by simp) (by simp) (fun s hs => ⟨_, oZ, XZ,
        Subset.refl _, eins8_eq hs⟩) (by simp [UP, UL, UH])
      (fun s q => if s = t then 5 else if q = 4 then 120 else if q ≤ 3 then 1000 else 0)
      (fun s hs q _ _ => ?_)
      (α := 0) (β := 0) (γ := 1) (by simp) (by simp) (by simp) (u := einheit) (w := [0,0,0,3,2,3,0,6,0,0])
      (V := (eins8Direkt einheit 11 [0,0,0,3,2,3,0,6,0,0] fun _ => 5) +
        eins8Direkt einheit 11 [0,0,0,3,2,3,0,6,0,0] fun q =>
          if q = 4 then 120 else if q ≤ 3 then 1000 else 0)
      (by rw [sum_insert (by simpa using Ut), sum_singleton]; simp [cX]) (by decide +kernel)
    by_cases st : s = t
    · subst st
      simp only [ite_true]
      exact h.t_ueber hT _ q
    obtain rfl : s = c X := by simpa [st] using hs
    simp only [cX, ite_false]
    have info {x} (hx : x ∈ eins8Ueber c (X ∪ p) (c X) q) :
        Offen x ∧ c x = c X ∧ X ∪ p ⊂ x ∧ x.card = 11 + q := by
      obtain ⟨_, ⟨a, b⟩, d, e⟩ := mem_filter.mp hx
      exact ⟨a, b, d, by rw [e, Zc]⟩
    by_cases q4 : q = 4
    · subst q4
      simp only [ite_true]
      have W12 : (insert x₀ (X ∪ p)).card = 12 := by rw [card_insert_of_notMem x₀Z, Zc]
      have ten : (insert x₀ (X ∪ p))ᶜ.card = 10 := by rw [card_compl, Fintype.card_fin, W12]
      have wahl : ((insert x₀ (X ∪ p))ᶜ.powersetCard 3).card = 120 := by
        rw [card_powersetCard, ten]; rfl
      rw [← wahl]
      have drin {x} (hx : x ∈ eins8Ueber c (X ∪ p) (c X) 4) : insert x₀ (X ∪ p) ⊆ x := by
        obtain ⟨ox, cx, Zx, xc⟩ := info hx
        refine insert_subset ?_ Zx.subset
        by_contra no
        have tl := teile (XZ.trans Zx.subset)
        simp only [no, ite_false] at tl
        exact sechsA ox (XZ.trans Zx.subset) (by omega) (.inr ⟨no, by omega⟩) cx
      refine card_le_card_of_injOn (fun x => x \ insert x₀ (X ∪ p)) (fun x hx => ?_)
        fun x hx y hy eq => ?_
      · have d := drin (mem_coe.mp hx)
        obtain ⟨_, _, _, xc⟩ := info (mem_coe.mp hx)
        exact mem_coe.mpr (mem_powersetCard.mpr ⟨fun a ha => mem_compl.mpr (mem_sdiff.mp ha).2, by
          rw [card_sdiff_of_subset d]; omega⟩)
      · rw [← union_sdiff_of_subset (drin (mem_coe.mp hx)),
          ← union_sdiff_of_subset (drin (mem_coe.mp hy))]
        exact congrArg (insert x₀ (X ∪ p) ∪ ·) eq
    · simp only [q4, ite_false]
      by_cases q3 : q ≤ 3
      · simp only [q3, ite_true]
        have : (eins8Ueber c (X ∪ p) (c X) q).card ≤ ((X ∪ p)ᶜ.powersetCard q).card := by
          refine card_le_card_of_injOn (fun x => x \ (X ∪ p)) (fun x hx => ?_) fun x hx y hy eq => ?_
          · obtain ⟨_, _, d, xc⟩ := info (mem_coe.mp hx)
            exact mem_coe.mpr (mem_powersetCard.mpr ⟨fun a ha => mem_compl.mpr (mem_sdiff.mp ha).2, by
              rw [card_sdiff_of_subset d.subset]; omega⟩)
          · rw [← union_sdiff_of_subset (info (mem_coe.mp hx)).2.2.1.subset,
              ← union_sdiff_of_subset (info (mem_coe.mp hy)).2.2.1.subset]
            exact congrArg ((X ∪ p) ∪ ·) eq
        rw [card_powersetCard, card_compl, Fintype.card_fin, Zc] at this
        refine this.trans ?_
        interval_cases q <;> decide
      · simp only [q3, ite_false, nonpos_iff_eq_zero, card_eq_zero]
        refine eq_empty_of_forall_notMem fun x hx => ?_
        obtain ⟨ox, cx, Zx, xc⟩ := info hx
        have tl := teile (XZ.trans Zx.subset)
        refine sechsA ox (XZ.trans Zx.subset) ?_ (.inl (by omega)) cx
        split at tl <;> omega

  have ver (S : Finset (Fin 22)) (SX : S ⊆ Xᶜ) : Disjoint X S := disjoint_right.mpr fun a ha =>
    mem_compl.mp (SX ha)
  have hoechstens (r : ℕ) (r0 : r < 13) : ((Xᶜ.powersetCard r).filter fun S => c (X ∪ S) = t).card ≤ 5 := by
    have inj : Set.InjOn (fun S => X ∪ S)
        ((Xᶜ.powersetCard r).filter fun S => c (X ∪ S) = t : Set (Finset (Fin 22))) := by
      intro S hS R hR eq
      have a := (mem_powersetCard.mp (mem_filter.mp hS).1).1
      have b := (mem_powersetCard.mp (mem_filter.mp hR).1).1
      rw [← union_sdiff_cancel_left (ver S a), ← union_sdiff_cancel_left (ver R b)]
      exact congrArg (· \ X) eq
    rw [← card_image_of_injOn inj]
    refine h.t_fuenf hT (r := 9 + r) (fun x hx => ?_) fun x hx => ?_
    all_goals
      obtain ⟨S, hS, rfl⟩ := mem_image.mp hx
      obtain ⟨hS, cS⟩ := mem_filter.mp hS
      obtain ⟨SX, Sr⟩ := mem_powersetCard.mp hS
      have cd : (X ∪ S).card = 9 + r := by rw [card_union_of_disjoint (ver S SX), X9, Sr]
    · exact ⟨cS, og subset_union_left (by omega)⟩
    · exact cd
  let T (r : ℕ) := (Xᶜ.powersetCard r).filter fun S => c (X ∪ S) = t
  have memT {r S} : S ∈ T r ↔ (S ⊆ Xᶜ ∧ S.card = r) ∧ c (X ∪ S) = t := by
    simp only [T, mem_filter, mem_powersetCard]
  obtain ⟨Q, hQ, gut⟩ : ∃ Q ∈ A.powersetCard 4, Q ∉
      ((T 2).biUnion fun p => (A.powersetCard 4).filter fun Q => p ⊆ Q) ∪ T 4 ∪
        (T 5).biUnion fun W => W.powersetCard 4 := by
    refine exists_mem_notMem_of_card_lt_card ?_
    have b2 : ((T 2).biUnion fun p => (A.powersetCard 4).filter fun Q => p ⊆ Q).card ≤ 5 * 45 := by
      refine (card_biUnion_le_card_mul _ _ 45 fun p hp => ?_).trans
        (Nat.mul_le_mul_right _ (hoechstens 2 (by omega)))
      have p2 := (memT.mp hp).1.2
      by_cases pA : p ⊆ A
      · have := eins8_vierer_ueber (n := 10) (m := 2) pA (by rw [A12, p2])
        rwa [p2] at this
      · rw [filter_eq_empty_iff.mpr fun Q hQ s => pA (s.trans (mem_powersetCard.mp hQ).1)]
        simp
    have b5 : ((T 5).biUnion fun W => W.powersetCard 4).card ≤ 5 * 5 :=
      (card_biUnion_le_card_mul _ _ 5 fun W hW => by
        rw [card_powersetCard, (memT.mp hW).1.2]; decide).trans
        (Nat.mul_le_mul_right _ (hoechstens 5 (by omega)))
    have b4 : (T 4).card ≤ 5 := hoechstens 4 (by omega)
    have a := card_union_le (((T 2).biUnion fun p => (A.powersetCard 4).filter fun Q => p ⊆ Q) ∪ T 4)
      ((T 5).biUnion fun W => W.powersetCard 4)
    have b := card_union_le ((T 2).biUnion fun p => (A.powersetCard 4).filter fun Q => p ⊆ Q) (T 4)
    rw [card_powersetCard, A12, show Nat.choose 12 4 = 495 from rfl]
    omega
  obtain ⟨QA, Q4⟩ := mem_powersetCard.mp hQ
  simp only [mem_union, mem_biUnion, not_or, not_exists, not_and] at gut
  obtain ⟨⟨g2, g4⟩, g5⟩ := gut
  have QX := QA.trans AXc
  have cd : (X ∪ Q).card = 13 := by rw [card_union_of_disjoint (ver Q QX), X9, Q4]
  have XZ : X ⊆ X ∪ Q := subset_union_left
  have oZ := og XZ (by omega)
  have six : Sechs c (c X) fun y => Offen y ∧ X ⊂ y ∧ y ⊂ X ∪ Q := by
    have inj : Set.InjOn (fun p => X ∪ p) (Q.powersetCard 2 : Set (Finset (Fin 22))) := by
      intro S hS R hR eq
      have a := (mem_powersetCard.mp hS).1.trans QX
      have b := (mem_powersetCard.mp hR).1.trans QX
      rw [← union_sdiff_cancel_left (ver S a), ← union_sdiff_cancel_left (ver R b)]
      exact congrArg (· \ X) eq
    refine sechs_ebene (F := (Q.powersetCard 2).image fun p => X ∪ p) (r := 11)
      (by rw [card_image_of_injOn inj, card_powersetCard, Q4]; decide) (fun y hy => ?_) fun y hy => ?_
    all_goals
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
      obtain ⟨pQ, p2⟩ := mem_powersetCard.mp hp
      have cp : (X ∪ p).card = 11 := by rw [card_union_of_disjoint (ver p (pQ.trans QX)), X9, p2]
    · refine ⟨zwei p (pQ.trans QA) p2 fun e => ?_, og subset_union_left (by omega),
        Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left, fun e => by rw [← e] at cp; omega⟩,
        Finset.ssubset_iff_subset_ne.mpr ⟨union_subset_union (Subset.refl _) pQ, fun e => by
          rw [e] at cp; omega⟩⟩
      exact g2 p (memT.mpr ⟨⟨pQ.trans QX, p2⟩, e⟩) (mem_filter.mpr ⟨hQ, pQ⟩)
    · exact cp
  have weg (x) (ox : Offen x) (Zx : X ∪ Q ⊆ x) : c x ≠ c X := fun e =>
    h.st.frei X x oX ox e.symm (six.mono fun y hy => ⟨hy.1, hy.2.1, hy.2.2.trans_subset Zx⟩)
  refine h.rechnung hT sp XZ (n := 9) (by omega) (b := c (X ∪ Q)) (A := ∅) {c X} ∅
    (drei oZ XZ (weg _ oZ (Subset.refl _))) (fun e => g4 (memT.mpr ⟨⟨QX, Q4⟩, e⟩))
    (by simp) (by simp) (by simp [UP, UL, UH])
    (fun x ox Zx => by simpa using weg x ox Zx.subset)
    (fun s hs => ⟨_, oZ, XZ, Subset.refl _, eins8_eq hs⟩)
    (by simp) (fun _ q => if q = 1 then 0 else 5) (fun s hs q _ _ => ?_)
    (α := 0) (β := 1) (γ := 0) (by simp) (by simp) (by simp) (u := einheit) (w := [2,3,2,3,0,6,0,0])
    (V := eins8Direkt einheit 9 [2,3,2,3,0,6,0,0] fun q => if q = 1 then 0 else 5)
    (by simp) (by decide +kernel)
  obtain rfl : s = t := by simpa using hs
  by_cases q1 : q = 1
  · subst q1
    simp only [ite_true, nonpos_iff_eq_zero, card_eq_zero]
    refine eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨_, ⟨ox, cx⟩, Zx, xc⟩ := mem_filter.mp hx
    have Xx := XZ.trans Zx.subset
    have e : X ∪ x \ X = x := union_sdiff_of_subset Xx
    refine g5 (x \ X) (memT.mpr ⟨⟨fun a ha => mem_compl.mpr (mem_sdiff.mp ha).2, by
      rw [card_sdiff_of_subset Xx]; omega⟩, by rw [e, cx]⟩) (mem_powersetCard.mpr ⟨fun a ha =>
        mem_sdiff.mpr ⟨Zx.subset (mem_union_right _ ha), aus (QA ha)⟩, Q4⟩)
  · rw [ite_eq_right q1]; exact h.t_ueber hT _ q

end
end Kern
