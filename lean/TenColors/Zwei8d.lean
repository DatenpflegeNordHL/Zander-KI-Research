/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.Zwei8c

open Finset
namespace Kern

set_option maxRecDepth 4096

/-- Row 1. -/
theorem zwei8_z1 : Aus 8 18 5 5 2 :=
  .frei einheit [0,1,11,0,6,4,6,6,6,6,6,4,6,0,11,1,0] (by decide +kernel)
/-- Row 2. -/
theorem zwei8_z2 : Aus 8 18 6 4 2 :=
  .frei einheit [0,0,6,3,3,4,4,5,5,5,6,4,5,1,6,6,0] (by decide +kernel)

/-- Number of `i`-sets on `n` points that meet each of `j` disjoint pairs. -/
def zwei8_deck : ℕ → ℕ → ℕ → ℕ
  | 0, n, i => binom n i
  | j+1, n, i => zwei8_deck j n i - zwei8_deck j (n-2) i

theorem zwei8_deck_eq {α : Type*} [DecidableEq α] (i : ℕ) (F : Finset (Finset α)) :
    ∀ W : Finset α, (∀ e ∈ F, e ⊆ W ∧ e.card = 2) → (∀ e ∈ F, ∀ f ∈ F, e ≠ f → Disjoint e f) →
    ((W.powersetCard i).filter fun x => ∀ e ∈ F, ¬ Disjoint x e).card =
      zwei8_deck F.card W.card i := by
  induction F using Finset.induction_on with
  | empty => intro W _ _; simp [zwei8_deck, binom_eq, card_powersetCard]
  | insert e F eF ih =>
    intro W hF dis
    obtain ⟨eW, e2⟩ := hF e (mem_insert_self _ _)
    have a := ih W (fun f hf => hF f (mem_insert_of_mem hf)) fun f hf g hg =>
      dis f (mem_insert_of_mem hf) g (mem_insert_of_mem hg)
    have b := ih (W \ e) (fun f hf => by
        obtain ⟨x, y⟩ := hF f (mem_insert_of_mem hf)
        exact ⟨fun p hp => mem_sdiff.mpr ⟨x hp, fun pe => disjoint_left.mp (dis e
          (mem_insert_self _ _) f (mem_insert_of_mem hf) fun h => eF (h ▸ hf)) pe hp⟩, y⟩)
      fun f hf g hg => dis f (mem_insert_of_mem hf) g (mem_insert_of_mem hg)
    rw [card_sdiff_of_subset eW, e2] at b
    rw [card_insert_of_notMem eF, zwei8_deck, ← a, ← b]
    have split := card_filter_add_card_filter_not
      (s := (W.powersetCard i).filter fun x => ∀ f ∈ F, ¬ Disjoint x f) (fun x => ¬ Disjoint x e)
    have e1 : ((W.powersetCard i).filter fun x => ∀ f ∈ F, ¬ Disjoint x f).filter
        (fun x => ¬ Disjoint x e) =
        (W.powersetCard i).filter fun x => ∀ f ∈ insert e F, ¬ Disjoint x f := by
      ext x; simp only [mem_filter, forall_mem_insert]; tauto
    have e2 : ((W.powersetCard i).filter fun x => ∀ f ∈ F, ¬ Disjoint x f).filter
        (fun x => ¬ ¬ Disjoint x e) =
        ((W \ e).powersetCard i).filter fun x => ∀ f ∈ F, ¬ Disjoint x f := by
      ext x
      simp only [mem_filter, mem_powersetCard, not_not, subset_sdiff]
      tauto
    rw [e1, e2] at split
    omega

/-- **Direct payment on several ranks.** -/
theorem zwei8_direkt {d : ℕ} (u : ℕ) (s : ℕ → ℕ) {M : Finset (Finset (Fin d))} (m v : ℕ → ℕ)
    (few : ∀ r ≤ d, s r ≠ 0 → (M.filter fun x => x.card = r).card ≤ m r)
    (small : ∀ r ≤ d, u * (s r * m r) ≤ v r * d.choose r) :
    u * masse M s ≤ (∑ r ∈ range (d+1), v r) * (univ : Finset (Equiv.Perm (Fin d))).card := by
  unfold masse
  rw [mul_sum, sum_mul]
  refine sum_le_sum fun r hr => ?_
  have rd : r ≤ d := by have := mem_range.mp hr; omega
  by_cases z : s r = 0
  · simp [z]
  have un := uniform M rd
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.choose_pos rd)
  set N := (univ : Finset (Equiv.Perm (Fin d))).card
  calc d.choose r * (u * (s r * freq univ M r)) = u * s r * (d.choose r * freq univ M r) := by ring
    _ = u * s r * ((M.filter fun x => x.card = r).card * N) := by rw [un]
    _ ≤ u * s r * (m r * N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (few r rd z))
    _ = u * (s r * m r) * N := by ring
    _ ≤ v r * d.choose r * N := Nat.mul_le_mul_right _ (small r rd)
    _ = _ := by ring

/-- The bound for a colour below four disjoint complements. -/
def zwei8_m (r : ℕ) : ℕ := 20 + zwei8_deck 4 18 r

def zwei8_v (s : List ℕ) (r : ℕ) : ℕ :=
  (einheit * (gew s r * zwei8_m r) + binom 18 r - 1) / binom 18 r

/-- Weights `w`, split into the rest `r` and the directly paid part `s`. -/
def zwei8_test (o : ℕ) (w r s : List ℕ) : Bool :=
  decide (w.length = 17 ∧ r.length = 17 ∧ s.length = 17) &&
    (List.range 18).all (fun i => decide (gew w i = gew r i + gew s i)) &&
    (List.range 19).all (fun i =>
      decide (einheit * (gew s i * zwei8_m i) ≤ zwei8_v s i * binom 18 i)) &&
    decide (kosten einheit 7 18 5 4 o false false w + (hoechst einheit (gew r) [0] (letzte 18 false) +
      ((List.range 19).map (zwei8_v s)).sum) < einheit * w.sum)

theorem zwei8_test3 : zwei8_test 3
    [0,0,500,0,250,167,250,236,241,313,239,237,249,107,321,265,0]
    [0,0,0,0,16,167,250,185,224,225,239,237,249,107,321,265,0]
    [0,0,500,0,234,0,0,51,17,88,0,0,0,0,0,0,0] = true := by decide +kernel

theorem zwei8_test4 : zwei8_test 4
    [0,16,20,7,15,15,16,20,14,15,15,9,19,17,17,18,0]
    [0,16,0,0,0,15,11,13,13,15,15,9,19,17,17,18,0]
    [0,0,20,7,15,0,5,7,1,0,0,0,0,0,0,0,0] = true := by decide +kernel

theorem zwei8_gew_lang {w : List ℕ} {i : ℕ} (h : w.length < i) : gew w i = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
  exact List.getD_eq_default _ _ (by omega)

theorem zwei8_direkt18 {k o : ℕ} {c : Finset (Fin 18) → Fin k} {P L H : Finset (Fin k)}
    (st : System c P L H) (p8 : P.card = 8) (l6 : L.card = 6) (h4 : H.card = 4)
    (so : (L ∩ H).card = o) {V : Fin k} (VL : V ∈ L) (VH : V ∉ H) (F : Finset (Finset (Fin 18)))
    (F4 : F.card = 4) (two : ∀ e ∈ F, e.card = 2) (dis : ∀ e ∈ F, ∀ f ∈ F, e ≠ f → Disjoint e f)
    (hit : ∀ e ∈ F, c eᶜ = V) {w r s : List ℕ} (z : zwei8_test o w r s = true) : False := by
  simp only [zwei8_test, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at z
  obtain ⟨⟨⟨⟨w17, r17, s17⟩, sum⟩, small⟩, lt⟩ := z
  have sum' (i : ℕ) : gew w i = gew r i + gew s i := by
    by_cases h : i < 18
    · exact sum i h
    · rw [zwei8_gew_lang (by omega), zwei8_gew_lang (by omega), zwei8_gew_lang (by omega)]

  have few : ∀ i ≤ 18, gew s i ≠ 0 →
      ((treffer c V).filter fun x => x.card = i).card ≤ zwei8_m i := by
    intro i _ _
    have sub : (treffer c V).filter (fun x => x.card = i) ⊆
        (F.biUnion fun e => ((treffer c V).filter fun x => x.card = i ∧ Disjoint x e)) ∪
          ((univ.powersetCard i).filter fun x => ∀ e ∈ F, ¬ Disjoint x e) := by
      intro x hx
      obtain ⟨a, b⟩ := mem_filter.mp hx
      by_cases all : ∀ e ∈ F, ¬ Disjoint x e
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, b⟩, all⟩)
      · push Not at all
        obtain ⟨e, he, d⟩ := all
        exact mem_union_left _ (mem_biUnion.mpr ⟨e, he, mem_filter.mpr ⟨a, b, d⟩⟩)
    have five : ∀ e ∈ F, ((treffer c V).filter fun x => x.card = i ∧ Disjoint x e).card ≤ 5 := by
      intro e he
      by_contra! big
      have ec : eᶜ.card = 16 := by rw [card_compl, Fintype.card_fin, two e he]

      have xe (x) (hx : x ∈ (treffer c V).filter fun x => x.card = i ∧ Disjoint x e) : x ⊆ eᶜ :=
        fun p hp => mem_compl.mpr (disjoint_left.mp (mem_filter.mp hx).2.2 hp)
      have i16 : i < 16 := by
        by_contra ge
        have : (treffer c V).filter (fun x => x.card = i ∧ Disjoint x e) ⊆ {eᶜ} := fun x hx =>
          mem_singleton.mpr (eq_of_subset_of_card_le (xe x hx) (by
            rw [ec, (mem_filter.mp hx).2.1]; omega))
        have := card_le_card this
        rw [card_singleton] at this
        omega
      refine st.unten eᶜ (offen_iff.mpr (by omega)) (by rw [hit e he]; exact VL)
        (sechs_ebene (r := i) big (fun x hx => ?_) fun x hx => (mem_filter.mp hx).2.1)
      obtain ⟨a, b⟩ := mem_treffer.mp (mem_filter.mp hx).1
      exact ⟨b.trans (hit e he).symm, a, Finset.ssubset_iff_subset_ne.mpr
        ⟨xe x hx, fun h => by have := (mem_filter.mp hx).2.1; rw [h] at this; omega⟩⟩
    have a := card_biUnion_le_card_mul F _ 5 five
    have b : (((univ : Finset (Fin 18)).powersetCard i).filter
        fun x => ∀ e ∈ F, ¬ Disjoint x e).card = zwei8_deck 4 18 i := by
      have b := zwei8_deck_eq i F univ (fun e he => ⟨subset_univ _, two e he⟩) dis
      rw [F4, card_univ, Fintype.card_fin] at b
      convert b
    refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
    rw [b]
    unfold zwei8_m
    omega
  let K := hoechst einheit (gew r) [0] (letzte 18 false) + ((List.range 19).map (zwei8_v s)).sum
  let R (t : Fin k) := rolle einheit 18 false false w (decide (t ∈ L)) (decide (t ∈ H))
  have VP := st.teilL VL
  have := bilanz einheit w (d := 18) (by omega) (fun x o _ => st.farben x o)
    (fun t => if t = V then K else R t) (fun t _ => ?_)
  · rw [← add_sum_erase P _ VP, ite_eq_left rfl, sum_congr rfl (fun t ht =>
      ite_eq_right (ne_of_mem_erase ht))] at this
    have e : ∑ t ∈ P.erase V, R t = ∑ t ∈ P.erase V,
        rolle einheit 18 false false w (decide (t ∈ L.erase V)) (decide (t ∈ H)) :=
      sum_congr rfl fun t ht => by
        have : (t ∈ L.erase V) = (t ∈ L) := by simp [ne_of_mem_erase ht]
        simp only [R, this]
    have i : (L.erase V ∩ H) = L ∩ H := by
      ext t; simp only [mem_inter, mem_erase]
      exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨fun e => VH (e ▸ h.2), h.1⟩, h.2⟩⟩
    rw [e, rollen_summe (erase_subset_erase V st.teilL) (fun t ht => mem_erase.mpr
      ⟨fun e => VH (e ▸ ht), st.teilH ht⟩) (rolle einheit 18 false false w), i, so,
      card_erase_of_mem VL, card_erase_of_mem VP, p8, l6, h4] at this
    simp only [kosten, mal_eq, Nat.reduceAdd] at lt
    simp only [Nat.reduceSub, Nat.reduceAdd, rolle, ite_true, Bool.false_eq_true, ite_false, K] at this
    omega
  · by_cases tV : t = V
    · subst tV
      rw [ite_eq_left rfl]
      have sch := st.schmal t
      simp only [VL, VH, decide_true, decide_false] at sch
      have a := masse_le einheit (gew r) sch (A := [0]) (B := letzte 18 false) (by simp) (by simp)
        (by simp) (fun _ x hx => by
          obtain ⟨o, _⟩ := mem_treffer.mp hx
          have := o.card_pos
          have := o.card_lt
          simp only [letzte, Bool.false_eq_true, ite_false, List.mem_filter, List.mem_range,
            decide_eq_true_eq]
          omega)
      have b := zwei8_direkt (d := 18) einheit (gew s) (M := treffer c t) zwei8_m (zwei8_v s) few
        fun i hi => by have := small i (by omega); rwa [binom_eq] at this
      have e : masse (treffer c t) (gew w) =
          masse (treffer c t) (gew r) + masse (treffer c t) (gew s) := by
        unfold masse
        rw [← sum_add_distrib]
        exact sum_congr rfl fun i _ => by rw [sum', Nat.add_mul]
      have f : ∑ i ∈ range (18+1), zwei8_v s i = ((List.range 19).map (zwei8_v s)).sum := rfl
      rw [f] at b
      rw [e, Nat.mul_add, Nat.add_mul]
      exact Nat.add_le_add a b
    · rw [ite_eq_right tV]
      exact rolle_le st einheit w t (by simp) (by simp)

theorem zwei8_vierpaare {k : ℕ} {c : Finset (Fin 18) → Fin k} {P L H : Finset (Fin k)}
    (st : System c P L H) (h4 : H.card = 4) (s3 : 3 ≤ (L ∩ H).card) {V : Fin k}
    (neu : ∀ e : Finset (Fin 18), e.card = 2 → c eᶜ ∉ H → c eᶜ = V)
    (vier : ∀ t ∈ H, t ∉ L → ∀ T : Finset (Fin 18), T.card = 4 →
      (∀ U ⊆ T, U.card = 2 → c Uᶜ = t) → c Tᶜ ∈ H ∧ c Tᶜ ≠ t) :
    ∃ F : Finset (Finset (Fin 18)), F.card = 4 ∧ (∀ e ∈ F, e.card = 2) ∧
      (∀ e ∈ F, ∀ f ∈ F, e ≠ f → Disjoint e f) ∧ ∀ e ∈ F, c eᶜ = V := by
  have s4 := card_le_card (inter_subset_right : L ∩ H ⊆ H)
  have eins (M : Finset (Fin 18)) (M12 : 12 ≤ M.card) : ∃ e ⊆ M, e.card = 2 ∧ c eᶜ = V := by
    obtain ⟨M', sub, M'12⟩ := exists_subset_card_eq M12
    obtain ⟨K, KD, K5, _, unter⟩ := zwei8_minimal (c := dual c)
      ((univ : Finset (Finset (Fin 18))).filter fun x =>
        (x.card = 2 ∨ x.card = 4) ∧ dual c x ∈ L ∩ H) (L ∩ H)
      (fun x hx => (mem_filter.mp hx).2.2) fun t ht s =>
        st.spiegel.beide t (mem_inter.mp ht).2 (mem_inter.mp ht).1 (s.mono fun x hx =>
          offen_iff.mpr (by have := (mem_filter.mp hx).2.1; omega))
    have K2 (x) (hx : x ∈ K) : 2 ≤ x.card := by have := (mem_filter.mp (KD hx)).2.1; omega
    by_contra! alt
    have altH (e) (eM : e ⊆ M') (e2 : e.card = 2) : c eᶜ ∈ H := by
      by_contra n
      exact alt e (eM.trans sub) e2 (neu e e2 n)
    by_cases all : (L ∩ H).card = 4
    · obtain ⟨S, SM, S2, frei⟩ := zwei8_frei K K2 1 M' (by
        rw [M'12]; exact lt_of_le_of_lt (K5.trans (by omega)) (by decide : 20 < zwei8_turan 1 12))
      have : c Sᶜ ∈ L ∩ H := by
        rw [eq_of_subset_of_card_le inter_subset_right (show H.card ≤ (L ∩ H).card by omega)]
        exact altH S SM S2
      obtain ⟨x, hx, xS⟩ := unter S (mem_filter.mpr ⟨mem_univ _, .inl S2, this⟩)
      exact frei x hx xS
    · obtain ⟨T, TM, T4, frei⟩ := zwei8_frei K K2 3 M' (by
        rw [M'12]; exact lt_of_le_of_lt (K5.trans (by omega)) (by decide : 15 < zwei8_turan 3 12))
      have no (U) (UT : U ⊆ T) (r : U.card = 2 ∨ U.card = 4) : c Uᶜ ∉ L ∩ H := fun m => by
        obtain ⟨x, hx, xS⟩ := unter U (mem_filter.mpr ⟨mem_univ _, r, m⟩)
        exact frei x hx (xS.trans UT)
      have e := card_sdiff_add_card_inter H L
      rw [inter_comm] at e
      obtain ⟨t, ht⟩ := card_eq_one.mp (show (H \ L).card = 1 by omega)
      have tm : t ∈ H \ L := by simp [ht]
      have nur (y) (yH : y ∈ H) (n : y ∉ L ∩ H) : y = t := by
        have : y ∈ H \ L := mem_sdiff.mpr ⟨yH, fun yL => n (mem_inter.mpr ⟨yL, yH⟩)⟩
        rw [ht] at this
        exact mem_singleton.mp this
      obtain ⟨a, b⟩ := vier t (mem_sdiff.mp tm).1 (mem_sdiff.mp tm).2 T T4 fun U UT U2 =>
        nur _ (altH U (UT.trans TM) U2) (no U UT (.inl U2))
      exact b (nur _ a (no T (Subset.refl _) (.inr T4)))
  have weiter : ∀ n ≤ 4, ∃ F : Finset (Finset (Fin 18)), F.card = n ∧ (∀ e ∈ F, e.card = 2) ∧
      (∀ e ∈ F, ∀ f ∈ F, e ≠ f → Disjoint e f) ∧ ∀ e ∈ F, c eᶜ = V := by
    intro n
    induction n with
    | zero => intro _; exact ⟨∅, by simp⟩
    | succ n ih =>
      intro n4
      obtain ⟨F, Fn, two, dis, hit⟩ := ih (by omega)
      have u := card_biUnion_le_card_mul F id 2 fun e he => (two e he).le
      obtain ⟨e, eM, e2, ce⟩ := eins (F.biUnion id)ᶜ (by
        rw [card_compl, Fintype.card_fin]; omega)
      have de (f) (hf : f ∈ F) : Disjoint e f := disjoint_left.mpr fun p pe pf =>
        mem_compl.mp (eM pe) (mem_biUnion.mpr ⟨f, hf, pf⟩)
      have eF : e ∉ F := fun m => by
        have := de e m
        rw [disjoint_self_iff_empty] at this
        rw [this] at e2; simp at e2
      refine ⟨insert e F, by rw [card_insert_of_notMem eF, Fn], ?_, ?_, ?_⟩
      · intro f hf
        rcases mem_insert.mp hf with rfl | hf
        · exact e2
        · exact two f hf
      · intro f hf g hg ne
        rcases mem_insert.mp hf with ef | hf' <;> rcases mem_insert.mp hg with eg | hg'
        · exact (ne (ef.trans eg.symm)).elim
        · exact ef ▸ de g hg'
        · exact eg ▸ (de f hf').symm
        · exact dis f hf' g hg' ne
      · intro f hf
        rcases mem_insert.mp hf with rfl | hf
        · exact ce
        · exact hit f hf
  exact weiter 4 le_rfl

section
variable {k : ℕ} {c : Finset (Fin 22) → Fin k} {P L H : Finset (Fin k)} {A B : Fin k}

theorem Zwei8.viererregel (h : Zwei8 c P L H A B) {w z : Finset (Fin 22)} (w2 : w.card = 2)
    (z2 : z.card = 2) (cw : c w ∉ L) (cz : c zᶜ ∉ H) (bed : c zᶜ ∈ L ∨ c zᶜ = c w)
    {Q a : Finset (Fin 22)} (Q4 : Q.card = 4) (wQ : w ⊆ Q) (aQ : a ⊆ Q) (oa : Offen a)
    (ca : c a ∉ L) : c a = c w := by
  by_contra ne
  have ow : Offen w := offen_iff.mpr (by omega)
  obtain ⟨A', B', h'⟩ := h.spiegel
  obtain ⟨e, out, top, st⟩ := h.st.ausschnitt (n := 18) (X := Q) (Y := univ)
    (L' := insert (c a) (insert (c w) L)) (H' := H) (subset_univ _)
    (by rw [card_univ, Fintype.card_fin, Q4]) (fun t ht => by
      rcases mem_insert.mp ht with rfl | ht
      · exact .inr ⟨a, oa, rfl, aQ⟩
      · rcases mem_insert.mp ht with rfl | ht
        · exact .inr ⟨w, ow, rfl, wQ⟩
        · exact .inl ht) (fun t ht => .inl ht)
  have LL : L ⊆ insert (c a) (insert (c w) L) := (subset_insert _ _).trans (subset_insert _ _)
  have l6 : (insert (c a) (insert (c w) L)).card = 6 := by
    rw [card_insert_of_notMem (fun m => (mem_insert.mp m).elim ne ca), card_insert_of_notMem cw,
      h.l4]
  have s2 := card_le_card (inter_subset_inter_right LL : L ∩ H ⊆ _ ∩ H)
  have s4 := card_le_card (inter_subset_right : insert (c a) (insert (c w) L) ∩ H ⊆ H)
  rw [h.s2] at s2
  rw [h.h4] at s4
  by_cases eq2 : (insert (c a) (insert (c w) L) ∩ H).card = 2
  · exact zwei8_z2 _ _ _ _ _ st h.p8 l6 h.h4 eq2
  have hebe (x : Finset (Fin 18)) : teil c Q e xᶜ = c (x.map e)ᶜ := by
    unfold teil
    congr 1
    ext i
    have : i ∈ Q ∪ univ.map e := top ▸ mem_univ i
    rcases mem_union.mp this with m | m
    · have : i ∉ x.map e := fun n => by
        obtain ⟨j, _, rfl⟩ := mem_map.mp n
        exact out j m
      simp [m, this]
    · obtain ⟨j, _, rfl⟩ := mem_map.mp m
      simp [out j]
  obtain ⟨F, F4, two, dis, hit⟩ := zwei8_vierpaare st h.h4 (by omega) (V := c zᶜ)
    (fun x x2 n => by
      rw [hebe] at n ⊢
      exact h'.eine (by rw [card_map, x2]) z2 n cz)
    (fun t tH tL T T4 mono => by
      rw [hebe]
      have key {A' B' : Fin k} (h' : Zwei8 (dual c) P H L A' B') (e' : t = A') :
          c (T.map e)ᶜ ∈ H ∧ c (T.map e)ᶜ ≠ t := by
        subst e'
        refine h'.vierer (T := T.map e) (by rw [card_map, T4]) fun U UT U2 => ?_
        obtain ⟨U', U'T, rfl⟩ := subset_map_iff.mp UT
        rw [card_map] at U2
        have := mono U' U'T U2
        rwa [hebe] at this
      rcases h'.rest t tH with m | m | m
      · exact (tL (LL (mem_inter.mp m).2)).elim
      · exact key h' m
      · exact key h'.tausch m)
  have VL : c zᶜ ∈ insert (c a) (insert (c w) L) := by
    rcases bed with m | m
    · exact LL m
    · rw [m]; exact mem_insert_of_mem (mem_insert_self _ _)
  rcases (by omega : (insert (c a) (insert (c w) L) ∩ H).card = 3 ∨
    (insert (c a) (insert (c w) L) ∩ H).card = 4) with s | s
  · exact zwei8_direkt18 st h.p8 l6 h.h4 s VL cz F F4 two dis hit zwei8_test3
  · exact zwei8_direkt18 st h.p8 l6 h.h4 s VL cz F F4 two dis hit zwei8_test4

end
end Kern
