/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Mehrheit
import Mathlib.Data.Finset.Max

/-! The count on twenty points and the two general steps that end with it: a nonblue dual singleton
(`Auf.einer_oben`) and the step from three anchors to two (`Anker.zwei`). -/

open Finset
namespace Kern

/-! ### The count -/

/-- Number of sets of the family inside `W`. -/
def drin {α : Type} [DecidableEq α] (F : Finset (Finset α)) (W : Finset α) : ℕ :=
  (F.filter (· ⊆ W)).card

section
variable {α : Type} [DecidableEq α]

theorem drin_summe {Z : Finset α} {F : Finset (Finset α)} {k r : ℕ}
    (hk : k ≤ r) (sub : F ⊆ powersetCard k Z) :
    ∑ W ∈ powersetCard r Z, drin F W = F.card * (Z.card-k).choose (r-k) := by
  have swap : (∑ W ∈ powersetCard r Z, drin F W) =
      ∑ t ∈ F, ((powersetCard r Z).filter (t ⊆ ·)).card := by
    simp only [drin, card_filter]
    rw [sum_comm]
  rw [swap]
  apply sum_const_nat
  intro t ht
  obtain ⟨tz, ct⟩ := mem_powersetCard.mp (sub ht)
  rw [card_filter_powersetCard_subset _ _ _ tz (ct.le.trans hk), ct]

/-- At most five edges on every seven points give at most `5/4` edges per point. -/
theorem kantenzahl (G : Finset (Finset α)) (pair : ∀ p ∈ G, p.card = 2)
    (V : Finset α) (cap : ∀ U ⊆ V, U.card ≤ 7 → drin G U ≤ 5) :
    4 * drin G V ≤ 5 * V.card := by
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    rcases V.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · have eq : G.filter (· ⊆ V) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro p hp
        obtain ⟨pg, pv⟩ := mem_filter.mp hp
        have := card_le_card pv
        rw [pair p pg, h, card_empty] at this
        omega
      simp [drin, eq]
    let F := V.powerset.filter fun T => T.card ≤ 7 ∧ T.card ≤ drin G T + 1
    have ne : F.Nonempty := ⟨{x}, mem_filter.mpr
      ⟨mem_powerset.mpr (singleton_subset_iff.mpr hx), by simp⟩⟩
    obtain ⟨T, ht, mx⟩ := exists_max_image F card ne
    obtain ⟨tv, small, lower⟩ := mem_filter.mp ht
    have sub := mem_powerset.mp tv
    have pos := mx {x} (mem_filter.mpr
      ⟨mem_powerset.mpr (singleton_subset_iff.mpr hx), by simp⟩)
    rw [card_singleton] at pos
    have upper := cap T sub small
    have bound : 4 * drin G T ≤ 5 * T.card := by
      by_cases ct : T.card ≤ 3
      · have edges : G.filter (· ⊆ T) ⊆ powersetCard 2 T := by
          intro p hp
          exact mem_powersetCard.mpr ⟨(mem_filter.mp hp).2, pair p (mem_filter.mp hp).1⟩
        have le := card_le_card edges
        rw [card_powersetCard] at le
        change drin G T ≤ _ at le
        have step : ∀ n : Fin 4, Nat.choose n.val 2 ≤ n.val := by decide
        have : Nat.choose T.card 2 ≤ T.card := step ⟨T.card, by omega⟩
        omega
      omega
    have split : G.filter (· ⊆ V) ⊆ G.filter (· ⊆ T) ∪ G.filter (· ⊆ V \ T) := by
      intro p hp
      obtain ⟨pg, pv⟩ := mem_filter.mp hp
      by_cases pt : p ⊆ T
      · exact mem_union_left _ (mem_filter.mpr ⟨pg, pt⟩)
      refine mem_union_right _ (mem_filter.mpr ⟨pg, ?_⟩)
      intro a ha
      refine mem_sdiff.mpr ⟨pv ha, ?_⟩
      intro atT
      obtain ⟨b, hb, bt⟩ := not_subset.mp pt
      have ab : a ≠ b := by rintro rfl; contradiction
      have eq : p = {a, b} := by
        symm
        exact eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb))
          (by simp [pair p pg, ab])
      have add : insert p (G.filter (· ⊆ T)) ⊆ G.filter (· ⊆ insert b T) := by
        refine insert_subset (mem_filter.mpr ⟨pg, by
          rw [eq]
          exact insert_subset (mem_insert_of_mem atT)
            (singleton_subset_iff.mpr (mem_insert_self _ _))⟩) ?_
        intro u hu
        exact mem_filter.mpr
          ⟨(mem_filter.mp hu).1, (mem_filter.mp hu).2.trans (subset_insert _ _)⟩
      have le := card_le_card add
      rw [card_insert_of_notMem (by simp [pt])] at le
      change drin G T + 1 ≤ drin G (insert b T) at le
      have sz := card_insert_of_notMem bt
      have maxle := mx (insert b T) (mem_filter.mpr
        ⟨mem_powerset.mpr (insert_subset (pv hb) sub), by omega⟩)
      omega
    have total := (card_le_card split).trans (card_union_le _ _)
    change drin G V ≤ drin G T + drin G (V \ T) at total
    have le := card_le_card sub
    have sz := card_sdiff_of_subset sub
    have ssub : V \ T ⊂ V := ssubset_iff_of_subset sdiff_subset |>.mpr
      (by obtain ⟨a, ha⟩ := card_pos.mp pos; exact ⟨a, sub ha, by simp [ha]⟩)
    have rest := ih _ ssub (fun U h => cap U (h.trans sdiff_subset))
    omega

/-- `G` are the minority pairs and `F` the minority four-sets: no such families on twenty points. -/
theorem zwanzig_zaehlung (V : Finset α) (size : V.card = 20)
    (G F : Finset (Finset α)) (pairs : G ⊆ powersetCard 2 V) (four : F ⊆ powersetCard 4 V)
    (cover : ∀ U ∈ powersetCard 4 V, U ∈ F ∨ 1 ≤ drin G U)
    (cap : ∀ W ∈ powersetCard 7 V, drin G W ≤ 5 ∧ drin F W ≤ 5) : False := by
  have bound := kantenzahl G (fun p hp => (mem_powersetCard.mp (pairs hp)).2) V
    (by
      intro U uv cu
      obtain ⟨W, uw, wv, cw⟩ := exists_subsuperset_card_eq uv cu (by omega)
      apply le_trans _ (cap W (mem_powersetCard.mpr ⟨wv, cw⟩)).1
      apply card_le_card
      exact fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.trans uw⟩)
  have eq : drin G V = G.card := by
    unfold drin
    rw [filter_true_of_mem (fun p hp => (mem_powersetCard.mp (pairs hp)).1)]
  rw [eq, size] at bound
  have q := sum_le_card_nsmul (powersetCard 7 V) (drin F) 5 (fun W h => (cap W h).2)
  rw [drin_summe (by decide : 4 ≤ 7) four, card_powersetCard, size,
    show Nat.choose (20-4) (7-4) = 560 by decide,
    show Nat.choose 20 7 = 77520 by decide] at q
  simp only [nsmul_eq_mul, Nat.cast_id] at q
  have point (U) (hu : U ∈ powersetCard 4 V) :
      1 ≤ (if U ∈ F then 1 else 0) + drin G U := by
    rcases cover U hu with h | h
    · simp [h]
    omega
  have total := sum_le_sum point
  have same : (powersetCard 4 V).filter (· ∈ F) = F := by
    ext x
    simp only [mem_filter, and_iff_right_of_imp
      (show x ∈ F → x ∈ powersetCard 4 V from fun h => four h)]
  rw [sum_add_distrib, drin_summe (by decide : 2 ≤ 4) pairs, ← card_filter, same, sum_const,
    card_powersetCard, size, show Nat.choose (20-2) (4-2) = 153 by decide,
    show Nat.choose 20 4 = 4845 by decide] at total
  simp only [nsmul_eq_mul, Nat.cast_id, mul_one] at total
  omega

end

/-- **Twenty points.**  All pairs have colour `a` or `b`; on every seven-set one of the two takes
at most five pairs and at most five four-sets; a four-set whose six pairs have one of the colours
has the other one. -/
theorem zwanzig {k : ℕ} {c : Finset (Fin 20) → Fin k} {a b : Fin k}
    (paar : ∀ x : Finset (Fin 20), x.card = 2 → c x = a ∨ c x = b)
    (sieben : ∀ w : Finset (Fin 20), w.card = 7 → ∃ t, (t = a ∨ t = b) ∧
      ∀ r, r = 2 ∨ r = 4 → ((powersetCard r w).filter (c · = t)).card ≤ 5)
    (vier : ∀ s t, s = a ∧ t = b ∨ s = b ∧ t = a → ∀ F : Finset (Fin 20), F.card = 4 →
      (∀ Q ⊆ F, Q.card = 2 → c Q = s) → c F = t) : False := by
  obtain ⟨M, hM, maj⟩ := mehrheit (by omega) paar fun w cw => by
    obtain ⟨t, rfl | rfl, h⟩ := sieben w cw
    · exact .inl (h 2 (by omega))
    · exact .inr (h 2 (by omega))
  obtain ⟨N, hN⟩ : ∃ N, M = a ∧ N = b ∨ M = b ∧ N = a := by
    rcases hM with rfl | rfl
    · exact ⟨b, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨a, .inr ⟨rfl, rfl⟩⟩
  refine zwanzig_zaehlung univ (by simp) (fremd c M univ)
    ((powersetCard 4 univ).filter (c · = N)) (filter_subset _ _) (filter_subset _ _) ?_ ?_
  · intro U hU
    by_cases all : ∀ Q ⊆ U, Q.card = 2 → c Q = M
    · exact .inl (mem_filter.mpr ⟨hU, vier M N hN U (mem_powersetCard.mp hU).2 all⟩)
    · push Not at all
      obtain ⟨Q, QU, cQ, nQ⟩ := all
      exact .inr (card_pos.mpr ⟨Q, mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨subset_univ _, cQ⟩, nQ⟩, QU⟩⟩)
  · intro W hW
    have cW := (mem_powersetCard.mp hW).2
    have few := maj W cW
    refine ⟨le_trans (card_le_card fun p hp => ?_) few, ?_⟩
    · obtain ⟨p1, pW⟩ := mem_filter.mp hp
      obtain ⟨p1, np⟩ := mem_filter.mp p1
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨pW, (mem_powersetCard.mp p1).2⟩, np⟩
    · obtain ⟨t, ht, le⟩ := sieben W cW
      have tN : t = N := by
        by_cases tM : t = M
        · have := fremd_add c M W
          have two := le 2 (by omega)
          rw [tM] at two
          rw [cW, show Nat.choose 7 2 = 21 by decide] at this
          omega
        · rcases hN with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
      refine le_trans (card_le_card fun p hp => ?_) (le 4 (by omega))
      obtain ⟨p1, pW⟩ := mem_filter.mp hp
      obtain ⟨p1, np⟩ := mem_filter.mp p1
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨pW, (mem_powersetCard.mp p1).2⟩, tN ▸ np⟩

/-! ### A nonblue dual singleton -/

/-- Upper anchors with hits at or above `Y` on the interval below `Y`. -/
private theorem nach_oben {n k p b q m : ℕ} {c : Finset (Fin n) → Fin k} {P L P' H : Finset (Fin k)}
    (A : ∀ s, Aus p m b q s) (h : Auf Nichtleer c P L ∅) (LP : L ⊆ P') (hP : P'.card = p)
    (hL : L.card = b) (hH : H.card = q) {Y : Finset (Fin n)} (cY : Y.card = m)
    (dom : ∀ x, x ≠ ∅ → x ⊂ Y → c x ∈ P')
    (hi : ∀ t ∈ H, t ∈ P' ∧ ∃ g, Nichtleer g ∧ c g = t ∧ Y ⊆ g) : False := by
  obtain ⟨e, _, _, st⟩ := h.intervall (n := m) (P' := P') (L' := L) (H' := H)
    (empty_subset Y) (by simp [cY]) LP (fun t ht => (hi t ht).1)
    (fun x a b => ⟨fun e => by simp [e] at a, dom x (fun e => by simp [e] at a) b⟩)
    (fun t ht => .inl ht) (fun t ht => .inr (hi t ht).2)
  exact A _ k _ _ _ _ st hP hL hH rfl

/-- **All dual singletons are blue.**  `drei` excludes a third colour on a dual triple through the
exceptional point, `zwei` a third colour on a dual five-set through it, `acht` an interval below a
dual eight-set missing both colours. -/
theorem Auf.einer_oben {m k p : ℕ} (gross : 13 ≤ m) {c : Finset (Fin (m+8)) → Fin k}
    {P L : Finset (Fin k)} (h : Auf (fun x => x ≠ ∅) c P L ∅) (cP : P.card = p+2)
    (drei : ∀ s, Aus (p+2) (m+5) L.card 3 s) (zwei : ∀ s, Aus (p+1) (m+3) L.card 2 s)
    (acht : Anker p L.card m) : EinerOben c := by
  intro j
  by_contra ne
  have cc (x : Finset (Fin (m+8))) : xᶜ.card = m + 8 - x.card := by
    rw [card_compl, Fintype.card_fin]
  have nl {x : Finset (Fin (m+8))} (a : x.card ≤ 8) : xᶜ ≠ ∅ := compl_nichtleer (by omega)
  have u0 : (univ : Finset (Fin (m+8))) ≠ ∅ := univ_nichtleer (by omega)
  have j0 : ({j}ᶜ : Finset (Fin (m+8))) ≠ ∅ := nl (by simp)
  -- actual hits of both colours above everything that avoids `j`
  have dach (t) (ht : t = c univ ∨ t = c {j}ᶜ) : ∃ U, U ≠ ∅ ∧ c U = t ∧ {j}ᶜ ⊆ U := by
    rcases ht with rfl | rfl
    · exact ⟨univ, u0, rfl, subset_univ _⟩
    · exact ⟨_, j0, rfl, Subset.refl _⟩
  have tP (t) (ht : t = c univ ∨ t = c {j}ᶜ) : t ∈ P := by
    obtain ⟨U, U0, rfl, _⟩ := dach t ht
    exact h.farben U U0
  obtain ⟨V, Vj, cV⟩ := exists_subset_card_eq (show 20 ≤ ({j}ᶜ : Finset (Fin (m+8))).card by
    rw [cc, card_singleton]; omega)
  obtain ⟨e, _, eV, _⟩ := koordinaten (n := 20) (empty_subset V) (by simp [cV])
  have ej (z : Finset (Fin 20)) : j ∉ z.map e := fun hj => by
    have : j ∈ V := eV ▸ mem_union_right _ (map_subset_map.mpr (subset_univ z) hj)
    exact mem_compl.mp (Vj this) (mem_singleton_self j)
  let g := fun z : Finset (Fin 20) => insert j (z.map e)
  have cg (z) : (g z).card = z.card + 1 := by
    rw [card_insert_of_notMem (ej z), card_map]
  have gsub {x z : Finset (Fin 20)} (s : x ⊆ z) : g x ⊆ g z :=
    insert_subset_insert _ (map_subset_map.mpr s)
  have ginj : Function.Injective g := fun x z eq => by
    have := congrArg (fun y => y.erase j) eq
    simp only [g, erase_insert (ej _)] at this
    exact map_injective e this
  have gj (z) (U : Finset (Fin (m+8))) (jU : {j}ᶜ ⊆ U) : (g z)ᶜ ⊆ U :=
    (compl_subset_compl.mpr (singleton_subset_iff.mpr (mem_insert_self _ _))).trans jU
  -- six sets of one rank and colour
  have sechser {t : Fin k} {r : ℕ} (r0 : 0 < r) (r7 : r ≤ 7) {U : Finset (Fin (m+8))}
      (jU : {j}ᶜ ⊆ U) (G : Finset (Finset (Fin 20))) (cG : G.card = 6)
      (hG : ∀ z ∈ G, z.card = r ∧ c (g z)ᶜ = t) :
      Sechs c t fun y => y ≠ ∅ ∧ (∃ z ∈ G, y = (g z)ᶜ) ∧ y ⊂ U := by
    refine sechs_dual (j := r+1) (G.image g) (by rw [card_image_of_injective _ ginj, cG]) ?_
    intro x hx
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
    obtain ⟨cz, tz⟩ := hG z hz
    refine ⟨by rw [cg, cz], tz, nl (by rw [cg, cz]; omega), ⟨z, hz, rfl⟩,
      Finset.ssubset_iff_subset_ne.mpr ⟨gj z U jU, fun e => ?_⟩⟩
    have := card_le_card jU
    rw [← e, cc, cc, cg, cz, card_singleton] at this
    omega
  refine zwanzig (c := fun z => c (g z)ᶜ) (a := c univ) (b := c {j}ᶜ) ?_ ?_ ?_
  · -- no third colour on a pair
    intro x cx
    by_contra! no
    refine nach_oben (Y := (g x)ᶜ) (H := {c (g x)ᶜ, c univ, c {j}ᶜ}) drei h h.teilL cP rfl ?_
      (by rw [cc, cg, cx]; rfl) (fun y y0 _ => h.farben y y0) ?_
    · rw [card_insert_of_notMem (by simp [no.1, no.2]), card_pair (Ne.symm ne)]
    · have x0 := nl (x := g x) (by rw [cg]; omega)
      intro t ht
      rcases mem_insert.mp ht with rfl | ht
      · exact ⟨h.farben _ x0, _, x0, rfl, Subset.refl _⟩
      · have ht : t = c univ ∨ t = c {j}ᶜ := by simpa using ht
        obtain ⟨U, U0, cU, jU⟩ := dach t ht
        exact ⟨tP t ht, U, U0, cU, gj x U jU⟩
  · -- one of the two colours is bounded on every seven-set
    intro w cw
    have ex : ∃ t, (t = c univ ∨ t = c {j}ᶜ) ∧
        (t ∈ L ∨ ∃ Y, Y ≠ ∅ ∧ Y ⊆ (g w)ᶜ ∧ c Y = t) := by
      by_contra! no
      have a := no _ (.inl rfl)
      have b := no _ (.inr rfl)
      refine h.unter_menge (Y := (g w)ᶜ) (P' := (P.erase (c univ)).erase (c {j}ᶜ))
        (fun t ht => mem_erase.mpr ⟨fun e => b.1 (e ▸ ht), mem_erase.mpr
          ⟨fun e => a.1 (e ▸ ht), h.teilL ht⟩⟩)
        (fun x x0 xw => mem_erase.mpr ⟨b.2 x (ne_empty_iff_nonempty.mp x0) xw, mem_erase.mpr
          ⟨a.2 x (ne_empty_iff_nonempty.mp x0) xw, h.farben x x0⟩⟩) ?_
      rw [card_erase_of_mem (mem_erase.mpr ⟨ne, tP _ (.inr rfl)⟩),
        card_erase_of_mem (tP _ (.inl rfl)), cP, cc, cg, cw]
      exact acht
    obtain ⟨t, ht, tL⟩ := ex
    refine ⟨t, ht, fun r hr => ?_⟩
    by_contra! big
    obtain ⟨G, Gs, cG⟩ := exists_subset_card_eq (Nat.succ_le_of_lt big)
    have inf (z) (hz : z ∈ G) : (z ⊆ w ∧ z.card = r) ∧ c (g z)ᶜ = t := by
      obtain ⟨a, b⟩ := mem_filter.mp (Gs hz)
      exact ⟨mem_powersetCard.mp a, b⟩
    obtain ⟨U, U0, cU, jU⟩ := dach t ht
    have six := sechser (t := t) (r := r) (by omega) (by omega) jU G cG
      fun z hz => ⟨(inf z hz).1.2, (inf z hz).2⟩
    rcases tL with l | ⟨Y, Y0, Yw, cY⟩
    · refine h.unten U U0 (cU ▸ l) ?_
      rw [cU]
      exact six.mono fun y hy => ⟨hy.1, hy.2.2⟩
    · refine h.frei Y U Y0 U0 (cY.trans cU.symm) ?_
      rw [cY]
      refine six.mono fun y hy => ⟨hy.1, ?_, hy.2.2⟩
      obtain ⟨z, hz, rfl⟩ := hy.2.1
      refine Finset.ssubset_iff_subset_ne.mpr
        ⟨Yw.trans (compl_subset_compl.mpr (gsub (inf z hz).1.1)), fun e => ?_⟩
      have := card_le_card Yw
      rw [e, cc, cc, cg, cg, cw, (inf z hz).1.2] at this
      omega
  · -- a four-set with six pairs of one colour has the other colour
    intro s t hst F cF all
    have hs : s = c univ ∨ s = c {j}ᶜ := by tauto
    have ht : t = c univ ∨ t = c {j}ᶜ := by tauto
    have st : t ≠ s := by
      rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ne
      · exact Ne.symm ne
    obtain ⟨U, U0, cU, jU⟩ := dach s hs
    have six := sechser (t := s) (r := 2) (by omega) (by omega) jU (powersetCard 2 F)
      (by rw [card_powersetCard, cF]; rfl) fun z hz =>
        ⟨(mem_powersetCard.mp hz).2, all z (mem_powersetCard.mp hz).1 (mem_powersetCard.mp hz).2⟩
    have sL : s ∉ L := fun l => h.unten U U0 (cU ▸ l) (by
      rw [cU]
      exact six.mono fun y hy => ⟨hy.1, hy.2.2⟩)
    have fehlt (x) (x0 : x ≠ ∅) (xF : x ⊆ (g F)ᶜ) : c x ≠ s := by
      intro cx
      refine h.frei x U x0 U0 (cx.trans cU.symm) ?_
      rw [cx]
      refine six.mono fun y hy => ⟨hy.1, ?_, hy.2.2⟩
      obtain ⟨z, hz, rfl⟩ := hy.2.1
      obtain ⟨zF, cz⟩ := mem_powersetCard.mp hz
      refine Finset.ssubset_iff_subset_ne.mpr
        ⟨xF.trans (compl_subset_compl.mpr (gsub zF)), fun e => ?_⟩
      have := card_le_card xF
      rw [e, cc, cc, cg, cg, cF, cz] at this
      omega
    by_contra E
    have F0 := nl (x := g F) (by rw [cg]; omega)
    refine nach_oben (Y := (g F)ᶜ) (P' := P.erase s) (H := {c (g F)ᶜ, t}) zwei h
      (fun l hl => mem_erase.mpr ⟨fun e => sL (e ▸ hl), h.teilL hl⟩)
      (by rw [card_erase_of_mem (tP s hs), cP]; rfl) rfl (card_pair E) (by rw [cc, cg, cF]; rfl)
      (fun x x0 xF => mem_erase.mpr ⟨fehlt x x0 xF.subset, h.farben x x0⟩) ?_
    intro l hl
    rcases mem_insert.mp hl with rfl | hl
    · exact ⟨mem_erase.mpr ⟨fehlt _ F0 (Subset.refl _), h.farben _ F0⟩, _, F0, rfl, Subset.refl _⟩
    · obtain rfl := mem_singleton.mp hl
      obtain ⟨T, T0, cT, jT⟩ := dach l ht
      exact ⟨mem_erase.mpr ⟨st, tP l ht⟩, T, T0, cT, gj F T jT⟩

/-! ### From two anchors to three -/

/-- A smaller case applies above a nonempty `X` whose supersets have colours in `P'`. -/
private theorem nach_unten {n k p b m : ℕ} {c : Finset (Fin n) → Fin k}
    {P L P' L' : Finset (Fin k)} (A : Anker p b m) (h : Auf Nichtleer c P L ∅) (LP : L' ⊆ P')
    (hP : P'.card = p) (hL : L'.card = b) {X : Finset (Fin n)} (X0 : X ≠ ∅) (cX : n = X.card + m)
    (dom : ∀ x, X ⊆ x → c x ∈ P') (lo : ∀ t ∈ L', t ∈ L ∨ c X = t) : False := by
  obtain ⟨e, out, _, _⟩ := koordinaten (n := m) (subset_univ X) (by simpa using cX)
  refine A k _ P' L' (h.teilwuerfel out LP (fun z _ => ⟨fun e => X0 ?_, dom _ subset_union_left⟩)
    fun t ht => (lo t ht).imp_right fun a => ⟨X, X0, a, Subset.refl _⟩) hP hL
  exact subset_empty.mp (e ▸ subset_union_left)

/-- A Ramsey bound for `D₆` with `q` colours forbids a palette of `q` colours above `X`. -/
private theorem ramsey_oben {n k q m : ℕ} {c : Finset (Fin n) → Fin k} {P L P' : Finset (Fin k)}
    (R : ∀ f : Finset (Fin m) → Fin q, Raute 6 f) (h : Auf Nichtleer c P L ∅) (hP : P'.card = q)
    {X : Finset (Fin n)} (X0 : X ≠ ∅) (cX : n = X.card + m) (dom : ∀ x, X ⊆ x → c x ∈ P') :
    False := by
  obtain ⟨e, out, _, _⟩ := koordinaten (n := m) (subset_univ X) (by simpa using cX)
  let r := equivFinOfCardEq hP
  obtain ⟨lo, hi, f, eq, mid, zw, anti⟩ :=
    R fun z => r ⟨c (X ∪ z.map e), dom _ subset_union_left⟩
  have col {a b : Finset (Fin m)} (s : r ⟨c (X ∪ a.map e), dom _ subset_union_left⟩ =
      r ⟨c (X ∪ b.map e), dom _ subset_union_left⟩) : c (X ∪ a.map e) = c (X ∪ b.map e) :=
    congrArg Subtype.val (r.injective s)
  have ne (z : Finset (Fin m)) : X ∪ z.map e ≠ ∅ := fun e' =>
    X0 (subset_empty.mp (e' ▸ subset_union_left))
  have inj : Function.Injective f := fun i l s => by
    by_contra il
    exact anti i l il s.subset
  have six : Sechs (teil c X e) (c (X ∪ lo.map e)) fun z => lo ⊂ z ∧ z ⊂ hi := by
    refine ⟨univ.image f, by rw [card_image_of_injective _ inj]; simp, ?_, ?_⟩
    · intro x hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact ⟨col (mid i), zw i⟩
    · intro x hx y hy ne s
      obtain ⟨i, _, rfl⟩ := mem_image.mp (mem_coe.mp hx)
      obtain ⟨l, _, rfl⟩ := mem_image.mp (mem_coe.mp hy)
      exact anti i l (fun e => ne (by rw [e])) s
  exact h.frei _ _ (ne lo) (ne hi) (col eq) (six.heben out fun z hz =>
    ⟨ne z, (hebung_ssub out).mpr hz.1, (hebung_ssub out).mpr hz.2⟩)

/-- **From three anchors to two**, with `k = q+2 ≥ 6`: A(k,3) in dimension `4k-3`,
A(k-1,2) in dimension `4k-5` and the Ramsey bound `4(k-2)` for `k-2` colours give A(k,2) in
dimension `4k-1`. -/
theorem Anker.zwei {q : ℕ} (gross : 4 ≤ q) (h3 : Anker (q+2) 3 (4*q+5))
    (h2 : Anker (q+1) 2 (4*q+3)) (R : ∀ f : Finset (Fin (4*q)) → Fin q, Raute 6 f) :
    Anker (q+2) 2 (4*q+7) := by
  intro k c P L h hP hL
  have nl {x : Finset (Fin (4*q+7))} (a : 0 < x.card) : x ≠ ∅ := fun e => by simp [e] at a
  obtain ⟨a, b, ab, rfl⟩ := card_eq_two.mp hL
  let e : Fin 20 ↪ Fin (4*q+7) := Fin.castLEEmb (by omega)
  -- six sets of one rank and colour strictly below a set of that colour
  have sechser {t : Fin k} {r : ℕ} (r0 : 0 < r) (tL : t ∈ ({a, b} : Finset (Fin k)))
      {w : Finset (Fin 20)} (rw' : r < w.card) (G : Finset (Finset (Fin 20))) (cG : G.card = 6)
      (hG : ∀ z ∈ G, (z ⊆ w ∧ z.card = r) ∧ c (z.map e) = t) {x : Finset (Fin (4*q+7))}
      (wx : w.map e ⊆ x) : c x ≠ t := by
    intro cx
    have x0 : x ≠ ∅ := nl (lt_of_lt_of_le (by rw [card_map]; omega) (card_le_card wx))
    refine h.unten x x0 (cx ▸ tL) ?_
    rw [cx]
    refine sechs_rang (j := r) (G.image (·.map e))
      (by rw [card_image_of_injective _ (map_injective e), cG]) ?_
    intro y hy
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    obtain ⟨⟨zw, cz⟩, tz⟩ := hG z hz
    refine ⟨by rw [card_map, cz], tz, nl (by rw [card_map]; omega),
      Finset.ssubset_iff_subset_ne.mpr ⟨(map_subset_map.mpr zw).trans wx, fun e' => ?_⟩⟩
    have := card_le_card wx
    rw [← e', card_map, card_map] at this
    omega
  refine zwanzig (c := fun z => c (z.map e)) (a := a) (b := b) ?_ ?_ ?_
  · -- every pair has an anchor colour
    intro x cx
    by_contra! no
    have x0 : x.map e ≠ ∅ := nl (by rw [card_map]; omega)
    have fresh : c (x.map e) ∉ ({a, b} : Finset (Fin k)) := by simp [no.1, no.2]
    refine nach_unten (X := x.map e) (P' := P) (L' := insert (c (x.map e)) {a, b}) h3 h
      (insert_subset (h.farben _ x0) h.teilL) hP (by rw [card_insert_of_notMem fresh, hL]) x0
      (by rw [card_map, cx]; omega) (fun y xy => h.farben y fun e' => x0 ?_) fun t ht => ?_
    · exact subset_empty.mp (e' ▸ xy)
    · rcases mem_insert.mp ht with rfl | ht
      · exact .inr rfl
      · exact .inl ht
  · -- an anchor colour occurs on or above every seven-set
    intro w cw
    have w0 : w.map e ≠ ∅ := nl (by rw [card_map]; omega)
    have ex : ∃ x, w.map e ⊆ x ∧ c x ∈ ({a, b} : Finset (Fin k)) := by
      by_contra! no
      refine ramsey_oben (X := w.map e) (P' := P \ {a, b}) R h
        (by rw [card_sdiff_of_subset h.teilL, hP, hL]; rfl) w0 (by rw [card_map, cw]; omega)
        fun x wx => mem_sdiff.mpr ⟨h.farben x fun e' => w0 (subset_empty.mp (e' ▸ wx)), no x wx⟩
    obtain ⟨x, wx, xL⟩ := ex
    refine ⟨c x, by simpa using xL, fun r hr => ?_⟩
    by_contra! big
    obtain ⟨G, Gs, cG⟩ := exists_subset_card_eq (Nat.succ_le_of_lt big)
    refine sechser (r := r) (by omega) xL (w := w) (by omega) G cG (fun z hz => ?_) wx rfl
    obtain ⟨a, b⟩ := mem_filter.mp (Gs hz)
    exact ⟨mem_powersetCard.mp a, b⟩
  · -- a four-set with six pairs of one anchor colour has the other one
    intro s t hst F cF all
    have hs : s ∈ ({a, b} : Finset (Fin k)) := by simp; tauto
    have ht : t ∈ ({a, b} : Finset (Fin k)) := by simp; tauto
    have st : t ≠ s := by
      rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Ne.symm ab
      · exact ab
    have F0 : F.map e ≠ ∅ := nl (by rw [card_map]; omega)
    have fehlt (x) (Fx : F.map e ⊆ x) : c x ≠ s :=
      sechser (r := 2) (by omega) hs (w := F) (by omega) (powersetCard 2 F)
        (by rw [card_powersetCard, cF]; rfl) (fun z hz => ⟨mem_powersetCard.mp hz,
          all z (mem_powersetCard.mp hz).1 (mem_powersetCard.mp hz).2⟩) Fx
    have dom (x) (Fx : F.map e ⊆ x) : c x ∈ P.erase s :=
      mem_erase.mpr ⟨fehlt x Fx, h.farben x fun e' => F0 (subset_empty.mp (e' ▸ Fx))⟩
    by_contra E
    refine nach_unten (X := F.map e) (P' := P.erase s) (L' := {c (F.map e), t}) h2 h
      (insert_subset (dom _ (Subset.refl _)) (singleton_subset_iff.mpr
        (mem_erase.mpr ⟨st, h.teilL ht⟩)))
      (by rw [card_erase_of_mem (h.teilL hs), hP]; rfl) (card_pair E) F0
      (by rw [card_map, cF]; omega) dom fun l hl => ?_
    rcases mem_insert.mp hl with rfl | hl
    · exact .inr rfl
    · exact .inl (mem_singleton.mp hl ▸ ht)

end Kern
