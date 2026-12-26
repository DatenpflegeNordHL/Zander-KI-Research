/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Anker2

/-! The majority on seven-sets, for any number of colours and
any dimension, and the cost of a colour paid outside the chain partition.  The combinatorial part
speaks about a colouring alone; systems enter only through `Knapp`. -/

open Finset
namespace Kern
variable {n m d k : ℕ}

/-! ### Two colours on the pairs -/

/-- Pairs inside `w` whose colour is not `t`. -/
def fremd (c : Finset (Fin d) → Fin k) (t : Fin k) (w : Finset (Fin d)) : Finset (Finset (Fin d)) :=
  (powersetCard 2 w).filter (c · ≠ t)

/-- At most five pairs inside `w` have colour `t`. -/
def Knapp (c : Finset (Fin d) → Fin k) (t : Fin k) (w : Finset (Fin d)) : Prop :=
  ((powersetCard 2 w).filter (c · = t)).card ≤ 5

/-- `t` is the majority on every seven-set: at most five of the 21 pairs have another colour. -/
def Mehrheit (c : Finset (Fin d) → Fin k) (t : Fin k) : Prop :=
  ∀ w : Finset (Fin d), w.card = 7 → (fremd c t w).card ≤ 5

theorem fremd_mono {c : Finset (Fin d) → Fin k} {t : Fin k} {u v : Finset (Fin d)} (uv : u ⊆ v) :
    fremd c t u ⊆ fremd c t v := filter_subset_filter _ (powersetCard_mono uv)

theorem fremd_add (c : Finset (Fin d) → Fin k) (t : Fin k) (w : Finset (Fin d)) :
    ((powersetCard 2 w).filter (c · = t)).card + (fremd c t w).card = w.card.choose 2 := by
  rw [← card_powersetCard]
  exact card_filter_add_card_filter_not (fun p => c p = t)

private theorem einig {c : Finset (Fin d) → Fin k} {a b z : Finset (Fin d)} {s t : Fin k}
    (za : z ⊆ a) (zb : z ⊆ b) (cz : z.card = 6)
    (ha : (fremd c s a).card ≤ 5) (hb : (fremd c t b).card ≤ 5) : s = t := by
  by_contra ne
  have cover : powersetCard 2 z ⊆ fremd c s a ∪ fremd c t b := by
    intro p hp
    by_cases h : c p = s
    · exact mem_union_right _ (mem_filter.mpr ⟨powersetCard_mono zb hp, h ▸ ne⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨powersetCard_mono za hp, h⟩)
  have bound := (card_le_card cover).trans (card_union_le _ _)
  rw [card_powersetCard, cz, show Nat.choose 6 2 = 15 by decide] at bound
  omega

/-- **Common majority.**  All pairs have colour `a` or `b`, and on every seven-set one of the two
has at most five pairs.  Then the majority is the same on all seven-sets. -/
theorem mehrheit {c : Finset (Fin d) → Fin k} {a b : Fin k} (big : 7 ≤ d)
    (paar : ∀ x : Finset (Fin d), x.card = 2 → c x = a ∨ c x = b)
    (sieben : ∀ w : Finset (Fin d), w.card = 7 → Knapp c a w ∨ Knapp c b w) :
    ∃ t, (t = a ∨ t = b) ∧ Mehrheit c t := by
  have lokal (w : Finset (Fin d)) (cw : w.card = 7) :
      ∃ t, (t = a ∨ t = b) ∧ (fremd c t w).card ≤ 5 := by
    have sub {s t : Fin k} (st : ∀ x : Finset (Fin d), x.card = 2 → c x = s ∨ c x = t)
        (h : Knapp c s w) : (fremd c t w).card ≤ 5 := (card_le_card fun p hp => by
      obtain ⟨hp, ne⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hp, (st p (mem_powersetCard.mp hp).2).resolve_right ne⟩).trans h
    rcases sieben w cw with h | h
    · exact ⟨b, .inr rfl, sub paar h⟩
    · exact ⟨a, .inl rfl, sub (fun x cx => (paar x cx).symm) h⟩
  obtain ⟨v, _, cv⟩ := exists_subset_card_eq (s := (univ : Finset (Fin d))) (n := 7) (by simpa)
  obtain ⟨t, tl, base⟩ := lokal v cv
  refine ⟨t, tl, ?_⟩
  -- Exchange a point outside the fixed seven-set `v` for a missing point of `v`.
  suffices go : ∀ j : ℕ, ∀ w : Finset (Fin d), w.card = 7 → (w \ v).card = j →
      (fremd c t w).card ≤ 5 from fun w cw => go _ w cw rfl
  intro j
  refine Nat.strong_induction_on j ?_
  intro j ih w cw dist
  by_cases sub : w ⊆ v
  · rwa [eq_of_subset_of_card_le sub (by omega)]
  have revsub : ¬ v ⊆ w := fun vw => sub (eq_of_subset_of_card_le vw (by omega)).symm.subset
  obtain ⟨x, xw, xv⟩ := not_subset.mp sub
  obtain ⟨y, yv, yw⟩ := not_subset.mp revsub
  have zw : w.erase x ⊆ w := erase_subset _ _
  have cz : (w.erase x).card = 6 := by rw [card_erase_of_mem xw, cw]
  have closer : (insert y (w.erase x) \ v).card < j := by
    rw [insert_sdiff_of_mem _ yv, ← dist]
    refine card_lt_card ((ssubset_iff_of_subset (sdiff_subset_sdiff zw (Subset.refl _))).mpr ?_)
    exact ⟨x, mem_sdiff.mpr ⟨xw, xv⟩, fun h => notMem_erase x w (mem_sdiff.mp h).1⟩
  have next := ih _ closer _ (by rw [card_insert_of_notMem (fun h => yw (zw h)), cz]) rfl
  obtain ⟨s, _, hs⟩ := lokal w cw
  rwa [← einig zw (subset_insert y _) cz hs next]

/-! ### Hits of the majority -/

private theorem Mehrheit.klein {c : Finset (Fin d) → Fin k} {t : Fin k} (h : Mehrheit c t)
    (big : 7 ≤ d) {u : Finset (Fin d)} (cu : u.card ≤ 7) : (fremd c t u).card ≤ 5 := by
  obtain ⟨w, uw, _, cw⟩ := exists_subsuperset_card_eq (subset_univ u) cu (by simpa)
  exact (card_le_card (fremd_mono uw)).trans (h w cw)

/-- A set below which the majority has at most five pairs has at most five points. -/
theorem Mehrheit.rang {c : Finset (Fin d) → Fin k} {t : Fin k} (h : Mehrheit c t)
    (big : 7 ≤ d) {x : Finset (Fin d)} (kn : Knapp c t x) : x.card ≤ 5 := by
  by_contra! six
  obtain ⟨u, ux, cu⟩ := exists_subset_card_eq (show 6 ≤ x.card from six)
  have low : ((powersetCard 2 u).filter (c · = t)).card ≤ 5 :=
    (card_le_card (filter_subset_filter _ (powersetCard_mono ux))).trans kn
  have := fremd_add c t u
  rw [cu, show Nat.choose 6 2 = 15 by decide] at this
  have := h.klein big (u := u) (by omega)
  omega

private theorem vier_punkte (E : Finset (Finset (Fin d))) (ce : E.card = 5)
    (pairs : ∀ p ∈ E, p.card = 2) : ∃ a : Finset (Fin d), a ⊆ E.biUnion id ∧ a.card = 4 := by
  apply exists_subset_card_eq
  have sub : E ⊆ powersetCard 2 (E.biUnion id) := fun p hp =>
    mem_powersetCard.mpr ⟨subset_biUnion_of_mem id hp, pairs p hp⟩
  have le := card_le_card sub
  rw [ce, card_powersetCard] at le
  by_contra! h
  have := le.trans (Nat.choose_le_choose 2 (show (E.biUnion id).card ≤ 3 by omega))
  exact (by decide : ¬ 5 ≤ Nat.choose 3 2) this

/-- **Rank five.**  All such sets of size five contain the support of the same five minority
pairs, so there are at most `d-4`. -/
theorem Mehrheit.fuenfer {c : Finset (Fin d) → Fin k} {t : Fin k} (h : Mehrheit c t)
    (big : 7 ≤ d) (F : Finset (Finset (Fin d))) (hF : ∀ x ∈ F, x.card = 5 ∧ Knapp c t x) :
    F.card ≤ d-4 := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
  · simp
  have five {z : Finset (Fin d)} (hz : z ∈ F) : (fremd c t z).card = 5 := by
    obtain ⟨cz, kn⟩ := hF z hz
    have := fremd_add c t z
    rw [cz, show Nat.choose 5 2 = 10 by decide] at this
    have := h.klein big (u := z) (by omega)
    unfold Knapp at kn
    omega
  obtain ⟨a, ha, ca⟩ := vier_punkte _ (five hb)
    (fun _ hp => (mem_powersetCard.mp (mem_filter.mp hp).1).2)
  have common {z : Finset (Fin d)} (hz : z ∈ F) : a ⊆ z := by
    refine ha.trans fun x hx => ?_
    obtain ⟨p, hp, xp⟩ := mem_biUnion.mp hx
    have cp := (mem_powersetCard.mp (mem_filter.mp hp).1).2
    have cz := (hF z hz).1
    have lim := h.klein big (u := z ∪ p) ((card_union_le _ _).trans (by omega))
    have eq : fremd c t z = fremd c t (z ∪ p) :=
      eq_of_subset_of_card_le (fremd_mono subset_union_left) (lim.trans_eq (five hz).symm)
    have pm : p ∈ fremd c t z := by
      rw [eq]
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_union_right, cp⟩, (mem_filter.mp hp).2⟩
    exact (mem_powersetCard.mp (mem_filter.mp pm).1).1 xp
  have sub : F ⊆ band a univ 5 := fun z hz =>
    mem_band.mpr ⟨common hz, subset_univ z, (hF z hz).1⟩
  refine (card_le_card sub).trans ?_
  rw [card_band (subset_univ a) (by omega), card_univ, Fintype.card_fin, ca, Nat.choose_one_right]

/-! ### Systems -/

/-- Six pairs of colour `t` strictly below a set are forbidden by any width condition. -/
theorem knapp_von {c : Finset (Fin d) → Fin k} {t : Fin k} {w : Finset (Fin d)}
    (h : ¬ Sechs c t fun p => p.card = 2 ∧ p ⊆ w) : Knapp c t w := by
  by_contra big
  obtain ⟨F, sub, six⟩ := exists_subset_card_eq (show 6 ≤ _ from Nat.lt_of_not_le big)
  have inf (p) (hp : p ∈ F) := mem_filter.mp (sub hp)
  refine h ⟨F, six, fun p hp => ⟨(inf p hp).2, (mem_powersetCard.mp (inf p hp).1).symm⟩, ?_⟩
  exact fun p hp q hq ne s => ne (eq_of_subset_of_card_le s (by
    rw [(mem_powersetCard.mp (inf p hp).1).2, (mem_powersetCard.mp (inf q hq).1).2]))

/-- Below a hit of a lower anchor with more than two points its colour has at most five pairs. -/
theorem Auf.knapp {c : Finset (Fin d) → Fin k} {P L H : Finset (Fin k)} (st : System c P L H)
    {x : Finset (Fin d)} (ox : Offen x) (xL : c x ∈ L) (gr : 2 < x.card) : Knapp c (c x) x :=
  knapp_von fun s => st.unten x ox xL (s.mono fun p hp => by
    have lt := ox.card_lt
    exact ⟨offen_iff.mpr ⟨by omega, by omega⟩, Finset.ssubset_iff_subset_ne.mpr
      ⟨hp.2, fun e => by rw [e] at hp; omega⟩⟩)

/-- A majority that is a lower anchor has no hit above rank five and at most
`d-4` hits on rank five. -/
theorem Auf.vierling {c : Finset (Fin d) → Fin k} {P L H : Finset (Fin k)} (st : System c P L H)
    (big : 7 ≤ d) {t : Fin k} (tL : t ∈ L) (maj : Mehrheit c t) :
    (∀ x, Offen x → c x = t → x.card ≤ 5) ∧
      ((treffer c t).filter (·.card = 5)).card ≤ d-4 := by
  constructor
  · rintro x ox rfl
    by_contra! gr
    have := maj.rang big (st.knapp ox tL (by omega))
    omega
  · refine maj.fuenfer big _ fun x hx => ?_
    obtain ⟨hx, five⟩ := mem_filter.mp hx
    obtain ⟨ox, rfl⟩ := mem_treffer.mp hx
    exact ⟨five, st.knapp ox tL (by omega)⟩

/-- The dual statement. -/
theorem Auf.vierling_oben {c : Finset (Fin d) → Fin k} {P L H : Finset (Fin k)}
    (st : System c P L H) (big : 7 ≤ d) {t : Fin k} (tH : t ∈ H) (maj : Mehrheit (Kern.dual c) t) :
    (∀ x, Offen x → c x = t → d ≤ x.card + 5) ∧
      ((treffer c t).filter (·.card = d-5)).card ≤ d-4 := by
  obtain ⟨a, b⟩ := st.spiegel.vierling big tH maj
  constructor
  · intro x ox cx
    have := a xᶜ ox.compl (by simpa [Kern.dual] using cx)
    rw [card_compl, Fintype.card_fin] at this
    omega
  · refine (card_le_card_of_injOn (·ᶜ) (fun x hx => ?_) compl_injective.injOn).trans b
    obtain ⟨hx, cx⟩ := mem_filter.mp (mem_coe.mp hx)
    obtain ⟨ox, ex⟩ := mem_treffer.mp hx
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_treffer.mpr
      ⟨ox.compl, by simpa [Kern.dual] using ex⟩, ?_⟩)
    rw [card_compl, Fintype.card_fin, cx]
    omega

/-- Majority among two lower anchors that carry all pairs. -/
theorem mehrheit_anker {c : Finset (Fin d) → Fin k} {L : Finset (Fin k)} (big : 7 ≤ d)
    (two : L.card = 2) (paar : ∀ x : Finset (Fin d), x.card = 2 → c x ∈ L)
    (sieben : ∀ w : Finset (Fin d), w.card = 7 → ∃ t ∈ L, Knapp c t w) :
    ∃ t ∈ L, Mehrheit c t := by
  obtain ⟨a, b, _, rfl⟩ := card_eq_two.mp two
  simp only [mem_insert, mem_singleton] at paar sieben ⊢
  refine mehrheit big paar fun w cw => ?_
  obtain ⟨t, rfl | rfl, h⟩ := sieben w cw
  · exact .inl h
  · exact .inr h

/-- **Seven-sets inside an interval.**  If the colours outside `L` with the upper anchors `H`
are excluded on `d-7` points, a lower anchor occurs on or above every seven-set, still inside
the interval. -/
theorem Auf.sieben {c : Finset (Fin d) → Fin k} {P L H : Finset (Fin k)} (st : System c P L H)
    (LH : Disjoint L H) (A : Anker (P \ L).card H.card (d-7)) {S : Finset (Fin d)}
    (cS : S.card = 7) : ∃ t ∈ L, Knapp c t S := by
  by_cases ex : ∃ x, Offen x ∧ S ⊆ x ∧ c x ∈ L
  · obtain ⟨x, ox, Sx, xL⟩ := ex
    have := card_le_card Sx
    exact ⟨_, xL, (card_le_card (filter_subset_filter _ (powersetCard_mono Sx))).trans
      (st.knapp ox xL (by omega))⟩
  push Not at ex
  exfalso
  have size : (Sᶜ).card = d-7 := by rw [card_compl, Fintype.card_fin, cS]
  obtain ⟨e, out, top, _⟩ := koordinaten (n := d-7) (empty_subset Sᶜ) (by simp [size])
  refine A k _ (P \ L) H (st.spiegel.teilwuerfel out
    (fun t ht => mem_sdiff.mpr ⟨st.teilH ht, disjoint_right.mp LH ht⟩) (fun z hz => ?_)
    fun t ht => .inl ht) rfl rfl
  have sub : ∅ ∪ z.map e ⊆ Sᶜ := ((hebung_sub out).mpr (subset_univ z)).trans top.subset
  have oz : Offen (∅ ∪ z.map e) := by
    refine ⟨by simpa [Nichtleer] using hz, fun e' => ?_⟩
    rw [e', univ_subset_iff] at sub
    have := congrArg card sub
    rw [size, card_univ, Fintype.card_fin] at this
    have := card_le_univ S
    rw [cS, Fintype.card_fin] at this
    omega
  exact ⟨oz, mem_sdiff.mpr ⟨st.farben _ oz.compl,
    ex _ oz.compl (subset_compl_comm.mp sub)⟩⟩

/-! ### Colours paid outside the chain partition -/

/-- A colour whose weighted hits lie on one rank is paid there directly. -/
theorem masse_rang (u : ℕ) (w : ℕ → ℕ) {M : Finset (Finset (Fin d))} {q r v : ℕ} (hq : q ≤ d)
    (rang : ∀ x ∈ M, w x.card ≠ 0 → x.card = q) (few : (M.filter (·.card = q)).card ≤ r)
    (small : u * (w q * r) ≤ v * d.choose q) :
    u * masse M w ≤ v * (univ : Finset (Equiv.Perm (Fin d))).card := by
  have e : masse M w = masse (M.filter (·.card = q)) w := by
    unfold masse
    refine sum_congr rfl fun i hi => ?_
    have cut (p : Equiv.Perm (Fin d)) := cut_size p i (Nat.le_of_lt_succ (mem_range.mp hi))
    by_cases zero : w i = 0
    · simp [zero]
    congr 1
    unfold freq
    refine congrArg card (filter_congr fun p _ => ?_)
    rw [mem_filter]
    exact ⟨fun h => ⟨h, rang _ h (by rwa [cut p])⟩, fun h => h.1⟩
  rw [e]
  exact masse_einzeln u w hq (fun x hx => (mem_filter.mp hx).2) few small

/-- `ausschluss` with a set `E` of colours that cost at most `v` each by a direct argument. -/
theorem Auf.ausschluss_direkt {c : Finset (Fin d) → Fin k} {P L H Q E : Finset (Fin k)}
    (h : System c P L H) (LQ : L ⊆ Q) (HQ : H ⊆ Q) (EQ : E ⊆ Q) {u v : ℕ} {w : List ℕ} {g₁ g₂ : Bool}
    (used : ∀ x, Offen x → gew w x.card ≠ 0 → c x ∈ Q)
    (schutz₁ : g₁ = true → ∀ x, Offen x → x.card ≤ 2 → c x ∈ Q → c x ∈ L)
    (schutz₂ : g₂ = true → ∀ x, Offen x → d ≤ x.card + 2 → c x ∈ Q → c x ∈ H)
    (direkt : ∀ t ∈ E, u * masse (treffer c t) (gew w) ≤
      v * (univ : Finset (Equiv.Perm (Fin d))).card) (len : w.length + 1 = d)
    (z : E.card * v + kosten u (Q \ E).card d (L \ E).card (H \ E).card
      ((L \ E) ∩ (H \ E)).card g₁ g₂ w < u * w.sum) : False := by
  have h' := h.weniger (sdiff_subset : L \ E ⊆ L) (sdiff_subset : H \ E ⊆ H)
  let r (t : Fin k) := rolle u d g₁ g₂ w (decide (t ∈ L \ E)) (decide (t ∈ H \ E))
  have := bilanz u w len used (fun t => if t ∈ E then v else r t) (fun t ht => by
    by_cases tE : t ∈ E
    · simpa only [tE, ite_true] using direkt t tE
    · simp only [tE, ite_false]
      exact rolle_le h' u w t
        (fun g x o s e => mem_sdiff.mpr ⟨e ▸ schutz₁ g x o s (e ▸ ht), tE⟩)
        (fun g x o s e => mem_sdiff.mpr ⟨e ▸ schutz₂ g x o s (e ▸ ht), tE⟩))
  rw [← sum_sdiff EQ, sum_congr rfl (fun t ht => ite_eq_left ht : ∀ t ∈ E, _ = v), sum_const,
    nsmul_eq_mul, Nat.cast_id, sum_congr rfl
      (fun t ht => ite_eq_right (mem_sdiff.mp ht).2 : ∀ t ∈ Q \ E, _ = r t),
    rollen_summe (sdiff_subset_sdiff LQ (Subset.refl _)) (sdiff_subset_sdiff HQ (Subset.refl _))
      (rolle u d g₁ g₂ w)] at this
  simp only [kosten, mal_eq] at z
  simp only [rolle, ite_true, Bool.false_eq_true, ite_false] at this
  omega

/-! ### Three colours on twelve points: R₃(D₆) ≤ 12 -/

/-- Six sets of one size are pairwise incomparable. -/
theorem sechs_rang {c : Finset (Fin n) → Fin k} {t : Fin k} {Q : Finset (Fin n) → Prop} {j : ℕ}
    (G : Finset (Finset (Fin n))) (six : G.card = 6)
    (hG : ∀ g ∈ G, g.card = j ∧ c g = t ∧ Q g) : Sechs c t Q :=
  ⟨G, six, fun g hg => (hG g hg).2, fun a ha b hb ne s =>
    ne (eq_of_subset_of_card_le s (by rw [(hG a ha).1, (hG b hb).1]))⟩

private theorem einer12 {c : Finset (Fin 12) → Fin k} {P : Finset (Fin k)}
    (h : Auf (fun _ => True) c P ∅ ∅) (three : P.card = 3) (i : Fin 12) : c {i} = c ∅ := by
  by_contra ne
  obtain ⟨e, out, _, _⟩ := koordinaten (n := 11) (subset_univ ({i} : Finset (Fin 12))) (by simp)
  refine anker32 k _ P {c {i}, c ∅} (h.teilwuerfel out ?_ (fun z _ => ⟨trivial, h.farben _ trivial⟩)
    fun t ht => .inr ?_) three (card_pair ne)
  · exact insert_subset (h.farben _ trivial) (singleton_subset_iff.mpr (h.farben _ trivial))
  · rcases mem_insert.mp ht with rfl | ht
    · exact ⟨{i}, trivial, rfl, Subset.refl _⟩
    · exact ⟨∅, trivial, (mem_singleton.mp ht).symm, empty_subset _⟩

private theorem rot12 {c : Finset (Fin 12) → Fin k} {P : Finset (Fin k)}
    (h : Auf (fun _ => True) c P ∅ ∅) (three : P.card = 3) {x : Finset (Fin 12)}
    (gr : 6 ≤ x.card) : c x ≠ c ∅ := by
  intro eq
  obtain ⟨S, Sx, cS⟩ := exists_subset_card_eq gr
  refine h.frei ∅ x trivial trivial eq.symm (sechs_rang (j := 1) (S.image fun j => {j})
    (by rw [card_image_of_injective _ singleton_injective, cS]) fun g hg => ?_)
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hg
  refine ⟨card_singleton j, einer12 h three j, trivial, by simp, ?_⟩
  exact Finset.ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr (Sx hj), fun e => by
    rw [← e, card_singleton] at gr; omega⟩

/-- Three colours on the full cube of dimension twelve, without anchors.  From A(3,2): all
singletons have the bottom colour and all dual singletons the top colour, so rank six is
monochromatic and all sets of size at most four have the bottom colour. -/
theorem drei12 {c : Finset (Fin 12) → Fin k} {P : Finset (Fin k)}
    (h : Auf (fun _ => True) c P ∅ ∅) (three : P.card = 3) : False := by
  have red {x : Finset (Fin 12)} (gr : 6 ≤ x.card) := rot12 h three gr
  have blue {x : Finset (Fin 12)} (kl : x.card ≤ 6) : c x ≠ c univ := by
    have := rot12 (c := dual c) (P := P) h.dual three (x := xᶜ)
      (by rw [card_compl, Fintype.card_fin]; omega)
    simpa [dual] using this
  have rest : ((P.erase (c ∅)).erase (c univ)).card = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨red (by simp), h.farben _ trivial⟩),
      card_erase_of_mem (h.farben _ trivial), three]
  have third {x y : Finset (Fin 12)} (a : c x ≠ c ∅) (b : c x ≠ c univ) (a' : c y ≠ c ∅)
      (b' : c y ≠ c univ) : c x = c y := card_le_one.mp rest.le _
    (mem_erase.mpr ⟨b, mem_erase.mpr ⟨a, h.farben _ trivial⟩⟩) _
    (mem_erase.mpr ⟨b', mem_erase.mpr ⟨a', h.farben _ trivial⟩⟩)
  have low {x : Finset (Fin 12)} (kl : x.card ≤ 4) : c x = c ∅ := by
    by_contra nr
    obtain ⟨T, xT, _, cT⟩ := exists_subsuperset_card_eq (subset_univ x) kl (by simp)
    obtain ⟨Y, TY, _, cY⟩ := exists_subsuperset_card_eq (subset_univ T) (show T.card ≤ 8 by omega)
      (by simp)
    have top {z : Finset (Fin 12)} (Yz : Y ⊆ z) : c z = c univ := by
      by_contra nb
      have cz := card_le_card Yz
      refine h.frei x z trivial trivial (third nr (blue (by omega)) (red (by omega)) nb)
        (sechs_rang (j := 6) (band T Y 6) (by rw [card_band TY (by omega), cT, cY]; rfl)
          fun g hg => ?_)
      obtain ⟨Tg, gY, cg⟩ := mem_band.mp hg
      refine ⟨cg, third (red (by omega)) (blue (by omega)) nr (blue (by omega)), trivial, ?_, ?_⟩
      · exact Finset.ssubset_iff_subset_ne.mpr ⟨xT.trans Tg, fun e => by rw [e] at kl; omega⟩
      · exact Finset.ssubset_iff_subset_ne.mpr ⟨gY.trans Yz, fun e => by rw [e] at cg; omega⟩
    refine h.frei Y univ trivial trivial (top (Subset.refl _))
      (sechs_rang (j := 10) (band Y univ 10)
        (by rw [card_band (subset_univ _) (by omega), cY, card_univ, Fintype.card_fin]; rfl)
        fun g hg => ?_)
    obtain ⟨Yg, _, cg⟩ := mem_band.mp hg
    refine ⟨cg, (top Yg).trans (top (Subset.refl _)).symm, trivial, ?_, ?_⟩
    · exact Finset.ssubset_iff_subset_ne.mpr ⟨Yg, fun e => by rw [e] at cY; omega⟩
    · exact ssubset_univ_iff.mpr fun e => by simp [e] at cg
  obtain ⟨T, _, cT⟩ := exists_subset_card_eq (s := (univ : Finset (Fin 12))) (n := 4) (by simp)
  refine h.frei ∅ T trivial trivial (low (by omega)).symm
    (sechs_rang (j := 2) (powersetCard 2 T) (by rw [card_powersetCard, cT]; rfl) fun g hg => ?_)
  obtain ⟨gT, cg⟩ := mem_powersetCard.mp hg
  refine ⟨cg, low (by omega), trivial, ?_, ?_⟩
  · exact empty_ssubset.mpr (card_pos.mp (by omega))
  · exact Finset.ssubset_iff_subset_ne.mpr ⟨gT, fun e => by rw [e] at cg; omega⟩

/-- Among any colours all but three, one occurs on or above every nonempty set missing
twelve points. -/
theorem Auf.zwoelf_darueber {c : Finset (Fin n) → Fin k} {P L M : Finset (Fin k)}
    (h : Auf Nichtleer c P L ∅) (three : (P \ M).card = 3) {S : Finset (Fin n)}
    (ne : Nichtleer S) (size : n = S.card + 12) : ∃ x, S ⊆ x ∧ c x ∈ M := by
  by_contra! ex
  obtain ⟨e, out, _, _⟩ := koordinaten (n := 12) (subset_univ S) (by simpa using size)
  have nx (z : Finset (Fin 12)) : Nichtleer (S ∪ z.map e) := fun e' =>
    ne (subset_empty.mp (e' ▸ subset_union_left))
  refine drei12 (c := teil c S e) (P := P \ M) ?_ three
  exact {
    teilL := empty_subset _
    teilH := empty_subset _
    farben := fun z _ => mem_sdiff.mpr ⟨h.farben _ (nx z), ex _ subset_union_left⟩
    frei := fun a b _ _ eq s => h.frei _ _ (nx a) (nx b) eq (s.heben out fun z hz =>
      ⟨nx z, (hebung_ssub out).mpr hz.2.1, (hebung_ssub out).mpr hz.2.2⟩)
    unten := fun _ _ x => by simp at x
    oben := fun _ _ x => by simp at x
    beide := fun _ x => by simp at x }

end Kern
