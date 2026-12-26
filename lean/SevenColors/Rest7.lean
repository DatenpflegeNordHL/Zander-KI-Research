/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Neun
import SevenColors.Abstieg
import SevenColors.Sechs

/-! The remaining overlaps and the full statements in dimensions 18 and 20 for seven colours.

`rest` is the common final step on the lower side.  The case (20,4,3) appears here mirrored as
(20,3,4).  The case of overlap three uses the same clean set. -/

open Finset
namespace Kern

section
variable {d k : ℕ}

/-- Points hitting every pair of `Q`; more than `d/2` pairs cannot be disjoint, which saves
one point. -/
theorem treffpunkte (Q : Finset (Finset (Fin d))) (two : ∀ P ∈ Q, P.card = 2) {q z : ℕ}
    (Qq : Q.card ≤ q) (qz : q ≤ z ∨ q ≤ z + 1 ∧ d < 2 * q) :
    ∃ Z : Finset (Fin d), Z.card ≤ z ∧ ∀ P ∈ Q, ∃ x ∈ P, x ∈ Z := by
  have pick : ∀ P : Finset (Fin d), ∃ x : Option (Fin d), P ∈ Q → ∃ y ∈ P, x = some y := by
    intro P
    by_cases h : P ∈ Q
    · obtain ⟨y, hy⟩ := card_pos.mp (show 0 < P.card by rw [two P h]; omega)
      exact ⟨some y, fun _ => ⟨y, hy, rfl⟩⟩
    · exact ⟨none, fun a => (h a).elim⟩
  choose p hp using pick
  have simple (R : Finset (Finset (Fin d))) (RQ : R ⊆ Q) :
      ∃ Z : Finset (Fin d), Z.card ≤ R.card ∧ ∀ P ∈ R, ∃ x ∈ P, x ∈ Z := by
    refine ⟨R.biUnion fun P => (p P).toFinset, ?_, fun P hP => ?_⟩
    · refine (card_biUnion_le_card_mul R _ 1 fun P hP => ?_).trans (by omega)
      obtain ⟨y, _, e⟩ := hp P (RQ hP)
      simp [e]
    · obtain ⟨y, hy, e⟩ := hp P (RQ hP)
      exact ⟨y, hy, mem_biUnion.mpr ⟨P, hP, by simp [e]⟩⟩
  by_cases easy : Q.card ≤ z
  · obtain ⟨Z, a, b⟩ := simple Q (Subset.refl _)
    exact ⟨Z, a.trans easy, b⟩
  have : ∃ P ∈ Q, ∃ R ∈ Q, P ≠ R ∧ ¬ Disjoint P R := by
    by_contra! dis
    have := card_biUnion (s := Q) (t := id) fun P hP R hR ne => dis P hP R hR ne
    simp only [id] at this
    rw [sum_congr rfl (fun P hP => two P hP), sum_const, nsmul_eq_mul, Nat.cast_id] at this
    have := card_le_univ (Q.biUnion id)
    rw [Fintype.card_fin] at this
    omega
  obtain ⟨P, hP, R, hR, ne, meet⟩ := this
  obtain ⟨x, xP, xR⟩ := not_disjoint_iff.mp meet
  obtain ⟨Z, a, b⟩ := simple ((Q.erase P).erase R) ((erase_subset _ _).trans (erase_subset _ _))
  refine ⟨insert x Z, ?_, fun S hS => ?_⟩
  · have := card_insert_le x Z
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm, hR⟩), card_erase_of_mem hP] at a
    have := card_le_card (insert_subset hP (singleton_subset_iff.mpr hR))
    rw [card_pair ne] at this
    omega
  · by_cases e : S = P
    · exact ⟨x, e ▸ xP, mem_insert_self _ _⟩
    by_cases e' : S = R
    · exact ⟨x, e' ▸ xR, mem_insert_self _ _⟩
    obtain ⟨y, yS, yZ⟩ := b S (mem_erase.mpr ⟨e', mem_erase.mpr ⟨e, hS⟩⟩)
    exact ⟨y, yS, mem_insert_of_mem yZ⟩

/-- The ranks two, four and six. -/
def Stelle (T : Finset (Fin d)) : Prop := T.card = 2 ∨ T.card = 4 ∨ T.card = 6

instance : DecidablePred (Stelle (d := d)) := fun T => by unfold Stelle; infer_instance

/-- **Clean set**: no subset on ranks two, four, six has a common anchor colour. -/
theorem sauber {c : Finset (Fin d) → Fin k} {P L H : Finset (Fin k)} (h : System c P L H)
    (d6 : 6 < d) {n z : ℕ} (nz : n + z ≤ d)
    (few : 5 * (L ∩ H).card ≤ z ∨ 5 * (L ∩ H).card ≤ z + 1 ∧ d < 2 * (5 * (L ∩ H).card)) :
    ∃ Y : Finset (Fin d), Y.card = n ∧ ∀ T ⊆ Y, Stelle T → c T ∉ L ∩ H := by
  let M (t : Fin k) : Finset (Finset (Fin d)) := univ.filter fun T =>
    c T = t ∧ Stelle T ∧ ∀ U, U ⊂ T → Stelle U → c U ≠ t
  have memM {t T} : T ∈ M t ↔ c T = t ∧ Stelle T ∧ ∀ U, U ⊂ T → Stelle U → c U ≠ t := by
    simp [M]
  have M5 (t) (ht : t ∈ L ∩ H) : (M t).card ≤ 5 := by
    by_contra! big
    obtain ⟨F, sub, F6⟩ := exists_subset_card_eq (show 6 ≤ _ from big)
    obtain ⟨tL, tH⟩ := mem_inter.mp ht
    refine h.beide t tL tH ⟨F, F6, fun T hT => ?_, fun T hT U hU ne s => ?_⟩
    · obtain ⟨e, r, _⟩ := memM.mp (sub hT)
      exact ⟨e, offen_iff.mpr (by rcases r with r | r | r <;> omega)⟩
    · obtain ⟨e, r, _⟩ := memM.mp (sub (mem_coe.mp hT))
      exact (memM.mp (sub (mem_coe.mp hU))).2.2 T (Finset.ssubset_iff_subset_ne.mpr ⟨s, ne⟩) r e
  have pick : ∀ T : Finset (Fin d), ∃ U ⊆ T, Stelle T → U.card = 2 := by
    intro T
    by_cases r : Stelle T
    · obtain ⟨U, a, b⟩ := exists_subset_card_eq (s := T) (n := 2) (by
        rcases r with r | r | r <;> omega)
      exact ⟨U, a, fun _ => b⟩
    · exact ⟨T, Subset.refl _, fun a => (r a).elim⟩
  choose p pT p2 using pick
  obtain ⟨Z, Zz, hit⟩ := treffpunkte (((L ∩ H).biUnion M).image p) (by
    intro U hU
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hU
    obtain ⟨t, _, hT⟩ := mem_biUnion.mp hT
    exact p2 T (memM.mp hT).2.1) (card_image_le.trans ((card_biUnion_le_card_mul _ _ 5 M5).trans
      (Nat.mul_comm _ _).le)) few
  obtain ⟨Y, YZ, Yn⟩ := exists_subset_card_eq (s := Zᶜ) (n := n) (by
    rw [card_compl, Fintype.card_fin]; omega)
  refine ⟨Y, Yn, fun T TY r m => ?_⟩
  obtain ⟨U, hU, min⟩ := exists_min_image
    (T.powerset.filter fun U => Stelle U ∧ c U = c T) card ⟨T, by simp [r]⟩
  obtain ⟨UT, rU, cU⟩ := by simpa using hU
  have UM : U ∈ M (c T) := memM.mpr ⟨cU, rU, fun V VU rV cV => by
    have := min V (mem_filter.mpr ⟨mem_powerset.mpr (VU.subset.trans UT), rV, cV⟩)
    have := card_lt_card VU
    omega⟩
  obtain ⟨x, xU, xZ⟩ := hit (p U) (mem_image_of_mem p (mem_biUnion.mpr ⟨_, m, UM⟩))
  exact mem_compl.mp (YZ (TY (UT (pT U xU)))) xZ

/-- **The lower side.**  At most two lower anchors are exclusive.  `four` excludes the
system above a blocking four-set, `six` the one above a six-set blocking two colours. -/
theorem rest {m l h s : ℕ} (excl : l ≤ s + 2) (m12 : 12 ≤ m) (gross : s ≤ 2 ∨ s = l ∧ 5 * s ≤ m + 4)
    (st : Stufe 7 (m+4) l h s) (four : ∀ s, Aus 6 (m+2) l h s) (six : ∀ s, Aus 5 m (l-1) h s) :
    Aus 7 (m+6) l h s := by
  rintro k c P L H sys p7 rfl rfl rfl
  have EL : (L \ H).card + (L ∩ H).card = L.card := card_sdiff_add_card_inter L H
  have offen (T : Finset (Fin (m+6))) (r : Stelle T) : Offen T :=
    offen_iff.mpr (by rcases r with r | r | r <;> omega)
  have wacht (T : Finset (Fin (m+6))) (T2 : T.card = 2) : c T ∈ L :=
    sys.schutz (d := m+4) (by rw [p7]; exact st) T (offen T (.inl T2)) T2.le
  -- No exclusive colour: a clean pair has no possible colour.
  by_cases E0 : (L \ H).card = 0
  · obtain ⟨Y, Y2, cl⟩ := sauber sys (by omega) (n := 2) (z := m+4) (by omega) (by omega)
    have := wacht Y Y2
    exact cl Y (Subset.refl _) (.inl Y2) (mem_inter.mpr ⟨this, by
      by_contra n
      exact notMem_empty _ (card_eq_zero.mp E0 ▸ mem_sdiff.mpr ⟨this, n⟩)⟩)
  obtain ⟨Y, Y9, cl⟩ := sauber sys (by omega) (n := 9) (z := m-3) (by omega) (by omega)
  have eigen (T) (TY : T ⊆ Y) (r : Stelle T) (tL : c T ∈ L) : c T ∈ L \ H :=
    mem_sdiff.mpr ⟨tL, fun tH => cl T TY r (mem_inter.mpr ⟨tL, tH⟩)⟩
  -- A four-set with all pairs of colour a has another exclusive colour.
  have vier (T) (TY : T ⊆ Y) (T4 : T.card = 4) (a) (aE : a ∈ L \ H)
      (mono : ∀ U ⊆ T, U.card = 2 → c U = a) : c T ∈ L \ H ∧ c T ≠ a := by
    have aL := (mem_sdiff.mp aE).1
    have rT : Stelle T := .inr (.inl T4)
    obtain ⟨_, nB, e, _, _, sys'⟩ := sys.sperren (B := {a}) (singleton_subset_iff.mpr aL)
      (offen T rT) (n := m+2) (by omega) (by
        intro t ht
        rw [mem_singleton.mp ht]
        refine ⟨powersetCard 2 T, by rw [card_powersetCard, T4]; rfl, fun U hU => ?_, ?_⟩
        · obtain ⟨UT, U2⟩ := mem_powersetCard.mp hU
          exact ⟨mono U UT U2, offen U (.inl U2), Finset.ssubset_iff_subset_ne.mpr
            ⟨UT, fun e => by rw [e] at U2; omega⟩⟩
        · intro U hU V hV ne sub
          have a := (mem_powersetCard.mp (mem_coe.mp hU)).2
          have b := (mem_powersetCard.mp (mem_coe.mp hV)).2
          exact ne (eq_of_subset_of_card_le sub (by omega)))
    have ne : c T ≠ a := fun e => nB (mem_singleton.mpr e)
    refine ⟨eigen T TY rT ?_, ne⟩
    by_contra new
    have lp : 0 < L.card := card_pos.mpr ⟨a, aL⟩
    exact four _ k _ _ _ _ sys'
      (by rw [card_sdiff_of_subset (singleton_subset_iff.mpr (sys.teilL aL)), p7, card_singleton])
      (by rw [card_insert_of_notMem fun h => new (mem_sdiff.mp h).1,
            card_sdiff_of_subset (singleton_subset_iff.mpr aL), card_singleton]; omega) rfl rfl
  by_cases E1 : (L \ H).card = 1
  · obtain ⟨a, Ea⟩ := card_eq_one.mp E1
    obtain ⟨T, TY, T4⟩ := exists_subset_card_eq (show 4 ≤ Y.card by omega)
    obtain ⟨x, y⟩ := vier T TY T4 a (by simp [Ea]) fun U UT U2 => by
      simpa [Ea] using eigen U (UT.trans TY) (.inl U2) (wacht U U2)
    exact y (by simpa [Ea] using x)
  obtain ⟨a, b, ab, Eab⟩ := card_eq_two.mp (show (L \ H).card = 2 by omega)
  have aE : a ∈ L \ H := by simp [Eab]
  have bE : b ∈ L \ H := by simp [Eab]
  obtain ⟨S, SY, S6, hT, hF⟩ := neun (fun T => decide (c T = a)) Y9
  have rS : Stelle S := .inr (.inr S6)
  have paar (U) (US : U ⊆ S) (U2 : U.card = 2) : c U = a ∨ c U = b := by
    simpa [Eab] using eigen U (US.trans SY) (.inl U2) (wacht U U2)
  -- Six hits of one colour are six incomparable hits.
  have sechs (v : Bool) (t u : Fin k) (uE : u ∈ L \ H)
      (tv : ∀ T, c T = a ∨ c T = b → (decide (c T = a) = v → c T = t) ∧
        (decide (c T = a) = !v → c T = u) ∧ (c T ≠ u → c T = t))
      (big : 6 ≤ (Zwei (fun T => decide (c T = a)) v S).card) :
      Sechs c t fun x => Offen x ∧ x ⊂ S := by
    obtain ⟨F, sub, F6⟩ := exists_subset_card_eq big
    refine ⟨F, F6, fun T hT => ?_, fun T hT U hU ne s => ?_⟩
    · obtain ⟨TS, h⟩ := mem_zwei.mp (sub hT)
      have pr (n : T.card < 6) : T ⊂ S :=
        Finset.ssubset_iff_subset_ne.mpr ⟨TS, fun e => by rw [e] at n; omega⟩
      rcases h with ⟨T2, e⟩ | ⟨T4, e⟩
      · exact ⟨(tv T (paar T TS T2)).1 e, offen T (.inl T2), pr (by omega)⟩
      · obtain ⟨x, y⟩ := vier T (TS.trans SY) T4 u uE fun U UT U2 =>
          (tv U (paar U (UT.trans TS) U2)).2.1 (e U UT U2)
        exact ⟨(tv T (by simpa [Eab] using x)).2.2 y, offen T (.inr (.inl T4)), pr (by omega)⟩
    · obtain ⟨_, h⟩ := mem_zwei.mp (sub (mem_coe.mp hT))
      obtain ⟨_, h'⟩ := mem_zwei.mp (sub (mem_coe.mp hU))
      have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨s, ne⟩)
      rcases h with ⟨T2, e⟩ | ⟨T4, _⟩ <;> rcases h' with ⟨U2, _⟩ | ⟨U4, e'⟩
      · omega
      · have := e' T s T2
        rw [e] at this
        cases v <;> simp at this
      · omega
      · omega
  have BL : ({a, b} : Finset (Fin k)) ⊆ L := by rw [← Eab]; exact sdiff_subset
  obtain ⟨_, nB, e, _, _, sys'⟩ := sys.sperren BL (offen S rS) (n := m) (by omega) (by
    intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · exact sechs true t b bE (fun T h => by rcases h with h | h <;> simp [h, ab, ab.symm]) hT
    · rw [mem_singleton.mp ht]
      exact sechs false b a aE (fun T h => by rcases h with h | h <;> simp [h, ab, ab.symm]) hF)
  have new : c S ∉ L := fun h => nB (Eab ▸ eigen S SY rS h)
  have L2 := card_le_card BL
  rw [card_pair ab] at L2
  exact six _ k _ _ _ _ sys' (by rw [card_sdiff_of_subset (BL.trans sys.teilL), p7, card_pair ab])
    (by rw [card_insert_of_notMem fun h => new (mem_sdiff.mp h).1, card_sdiff_of_subset BL,
          card_pair ab]; omega) rfl rfl

end

/-- Dimension 18 with four lower and four upper anchors, every overlap. -/
theorem sieben18voll (s : ℕ) : Aus 7 18 4 4 s := by
  by_cases e : s = 2
  · subst e
    exact rest (m := 12) (by omega) (by omega) (by omega) (.alle sieben16) sechs14m fun s => (fuenf12 s).dual
  · exact sieben18 s e

/-- Dimension 20 with four lower and three upper anchors, every overlap. -/
theorem sieben20voll (s : ℕ) : Aus 7 20 4 3 s := by
  rcases (by omega : s = 0 ∨ (1 ≤ s ∧ s ≤ 3) ∨ 3 < s) with rfl | b | b
  · exact sieben20
  · exact (rest (m := 14) (by omega) (by omega) (by omega) (.alle sieben18voll)
      (fun s => (sechs16 s).dual) fun s => (fuenf14 s).dual).dual
  · exact .leer (by omega)

end Kern
