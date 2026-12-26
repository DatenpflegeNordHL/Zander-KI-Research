/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Sechs
import SevenColors.Anker2
import SevenColors.Letzter
import SevenColors.ThinFive

/-! Six colours, dimension 18, three anchors on each side and
exactly one common.  The edge counts are the general `Common` modules (structure
`Common.World`); here they are attached to a system with width conditions only. -/

open Finset
namespace Kern
variable {k : ℕ}

/-- Indicator of a colour, in the form used by `Common.World`. -/
private def ind (c : Finset (Fin 18) → Fin k) (t : Fin k) : Finset (Fin 18) → ℕ :=
  fun p => if c p = t then 1 else 0

private def gewichte : List ℕ := [0,0,0,0,500,141,370,289,350,289,370,141,500,0,0,0,0]

private theorem offen18 {x : Finset (Fin 18)} (a : 0 < x.card) (b : x.card < 18) : Offen x :=
  offen_iff.mpr ⟨a, b⟩

/-- At most five pairs of a lower colour below one of its hits, or in total if it is common. -/
private theorem paare {c : Finset (Fin 18) → Fin k} {P L H : Finset (Fin k)} (h : System c P L H)
    {t : Fin k} (tL : t ∈ L) {Q U : Finset (Fin 18)} (QU : Q ⊆ U) (cU : 2 < U.card)
    (hU : U ∈ treffer c t ∨ (U = univ ∧ t ∈ H)) : Common.nE (ind c t) Q ≤ 5 := by
  unfold ind
  rw [Common.nE_def, ← card_filter]
  refine le_trans (card_le_card fun p hp => ?_) (h.schmal t ∅ U (empty_subset _)
    (.inr ⟨rfl, by simpa using tL⟩) (by simpa using hU) 2 (by simp) cU)
  obtain ⟨m, e⟩ := mem_filter.mp hp
  obtain ⟨pQ, cp⟩ := mem_powersetCard.mp m
  exact mem_filter.mpr ⟨mem_band.mpr ⟨empty_subset _, pQ.trans QU, cp⟩,
    mem_treffer.mpr ⟨offen18 (by omega) (by omega), e⟩⟩

/-- A six-set without the common colour has one of the two other lower colours on or above it.
Otherwise the interval above it is (12,2,3) with four colours. -/
private theorem darueber {c : Finset (Fin 18) → Fin k} {P L H : Finset (Fin k)}
    (h : System c P L H) (cP : P.card = 6) (cH : H.card = 3) {s a y : Fin k} (sL : s ∈ L)
    (sH : s ∈ H) (aL : a ∈ L) (yL : y ∈ L) (aH : a ∉ H) (yH : y ∉ H) (ay : a ≠ y)
    {E : Finset (Fin 18)} (cE : E.card = 6) (ne : c E ≠ s) :
    ∃ U, Offen U ∧ E ⊆ U ∧ (c U = a ∨ c U = y) := by
  by_contra! no
  have oE : Offen E := offen18 (by omega) (by omega)
  have drin {x} (o : Offen x) (Ex : E ⊆ x) : c x ∈ P \ {a, y} := by
    obtain ⟨h1, h2⟩ := no x o Ex
    simp [h.farben x o, h1, h2]
  have HP : H ⊆ P \ {a, y} := fun t ht => by
    have h1 : t ≠ a := fun e => aH (e ▸ ht)
    have h2 : t ≠ y := fun e => yH (e ▸ ht)
    simp [h.teilH ht, h1, h2]
  obtain ⟨e, -, -, st⟩ := h.intervall (n := 12) (P' := P \ {a, y}) (L' := {s, c E}) (H' := H)
    (subset_univ E) (by rw [card_univ, Fintype.card_fin, cE])
    (insert_subset (HP sH) (singleton_subset_iff.mpr (drin oE (Subset.refl _)))) HP
    (fun x a b => ⟨offen_zwischen a b, drin (offen_zwischen a b) a.subset⟩)
    (fun t ht => by
      rcases mem_insert.mp ht with rfl | ht
      · exact .inl sL
      · exact .inr ⟨E, oE, (mem_singleton.mp ht).symm, Subset.refl _⟩)
    (fun t ht => .inl ht)
  refine (vier12 _).dual k _ _ _ _ st ?_ (card_pair ne.symm) cH rfl
  rw [card_sdiff_of_subset (insert_subset (h.teilL aL) (singleton_subset_iff.mpr (h.teilL yL))),
    card_pair ay, cP]

/-- The graph data of a system. -/
private theorem welt {c : Finset (Fin 18) → Fin k} {P L H : Finset (Fin k)} (h : System c P L H)
    (cP : P.card = 6) (cH : H.card = 3) (paar : ∀ x, x.card = 2 → c x ∈ L) {a y s : Fin k}
    (hL : L = {a, y, s}) (ay : a ≠ y) (as : a ≠ s) (ys : y ≠ s) (sH : s ∈ H) (aH : a ∉ H)
    (yH : y ∉ H) : ∃ W : Common.World, W.a = ind c a ∧ W.y = ind c y := by
  classical
  have aL : a ∈ L := by simp [hL]
  have yL : y ∈ L := by simp [hL]
  have sL : s ∈ L := by simp [hL]
  refine ⟨{
    a := ind c a
    y := ind c y
    s := ind c s
    tot := ?_
    few := paare h sL (Subset.refl _) (by simp) (.inr ⟨rfl, sH⟩)
    Ex := (powersetCard 6 univ).filter fun Q =>
      ¬ (Common.nE (ind c a) Q ≤ 5 ∨ Common.nE (ind c y) Q ≤ 5)
    exc := ?_
    six := fun E hE => (mem_powersetCard.mp (mem_filter.mp hE).1).2
    good := ?_ }, rfl, rfl⟩
  · intro i j ij
    have m := paar {i, j} (card_pair ij)
    rw [hL] at m
    simp only [mem_insert, mem_singleton] at m
    rcases m with e | e | e
    · simp [ind, e, ay, as]
    · simp [ind, e, ay.symm, ys]
    · simp [ind, e, as.symm, ys.symm]
  · refine le_trans (card_le_card fun Q hQ => ?_) (h.schmal s ∅ univ (empty_subset _)
      (.inr ⟨rfl, by simpa using sL⟩) (.inr ⟨rfl, by simpa using sH⟩) 6 (by simp) (by simp))
    obtain ⟨m, bad⟩ := mem_filter.mp hQ
    have cQ := (mem_powersetCard.mp m).2
    refine mem_filter.mpr ⟨mem_band.mpr ⟨empty_subset _, subset_univ _, cQ⟩,
      mem_treffer.mpr ⟨offen18 (by omega) (by omega), ?_⟩⟩
    by_contra ne
    obtain ⟨U, oU, QU, e | e⟩ := darueber h cP cH sL sH aL yL aH yH ay cQ ne
    all_goals have cU := card_le_card QU
    · exact bad (.inl (paare h aL QU (by omega) (.inl (mem_treffer.mpr ⟨oU, e⟩))))
    · exact bad (.inr (paare h yL QU (by omega) (.inl (mem_treffer.mpr ⟨oU, e⟩))))
  · intro Q cQ nQ
    by_contra bad
    exact nQ (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, cQ⟩, bad⟩)

private theorem schwanz :
    ∀ j : Fin (18+1), 5 ≤ j.val → preis 1000 (gew gewichte) 0 j.val ≤ 590180 := by decide +kernel

/-- One of the two lower colours other than the common one is cheap. -/
private theorem billig {c : Finset (Fin 18) → Fin k} {P L H : Finset (Fin k)} (h : System c P L H)
    (cP : P.card = 6) (cL : L.card = 3) (cH : H.card = 3) (cI : (L ∩ H).card = 1) :
    ∃ t ∈ L \ H, 1000 * masse (treffer c t) (gew gewichte) ≤
      79215 * (univ : Finset (Equiv.Perm (Fin 18))).card := by
  classical
  have paar : ∀ x, x.card = 2 → c x ∈ L := fun x cx =>
    h.schutz (d := 16) (by rw [cP, cL, cH, cI]; exact .alle sechs16) x
      (offen18 (by omega) (by omega)) (by omega)
  obtain ⟨s, hs⟩ := card_eq_one.mp cI
  obtain ⟨sL, sH⟩ := mem_inter.mp (hs ▸ mem_singleton_self s : s ∈ L ∩ H)
  have cD : (L \ H).card = 2 := by
    have := card_sdiff_add_card_inter L H; omega
  obtain ⟨a, y, ay, hD⟩ := card_eq_two.mp cD
  obtain ⟨aL, aH⟩ := mem_sdiff.mp (show a ∈ L \ H by simp [hD])
  obtain ⟨yL, yH⟩ := mem_sdiff.mp (show y ∈ L \ H by simp [hD])
  have as : a ≠ s := fun e => aH (e ▸ sH)
  have ys : y ≠ s := fun e => yH (e ▸ sH)
  have hL : L = {a, y, s} := by
    rw [← sdiff_union_inter L H, hD, hs]; ext x; simp
  obtain ⟨W, Wa, Wy⟩ := welt h cP cH paar hL ay as ys sH aH yH
  have zahle : ∀ t ∈ L, (Common.World.five fun T => Common.nE (ind c t) T ≤ 5).card ≤ 1150 →
      1000 * masse (treffer c t) (gew gewichte) ≤
        79215 * (univ : Finset (Equiv.Perm (Fin 18))).card := by
    intro t tL few
    refine masse_letzter 1000 _ (q := 5) (by decide) (by decide)
      (fun r hr => by interval_cases r <;> rfl) (fun b hb r r0 rb => ?_)
      (F := Common.World.five fun T => Common.nE (ind c t) T ≤ 5)
      (fun x hx => (Common.World.mem_five.mp hx).1) (fun x b xb cx hb => ?_) schwanz ?_
    · exact h.schmal t ∅ b (empty_subset _) (.inr ⟨rfl, by simpa using tL⟩) (.inl hb) r
        (by simpa using r0) rb
    · have := card_le_card xb
      exact Common.World.mem_five.mpr ⟨cx, paare h tL xb (by omega) (.inl hb)⟩
    · have : Nat.choose 18 5 = 8568 := by decide
      rw [this]
      exact (Nat.mul_le_mul_left _ few).trans (by decide)
  rcases W.major_or with M | M
  · have m := W.thin_five M
    rw [Wa] at m
    exact ⟨a, mem_sdiff.mpr ⟨aL, aH⟩, zahle a aL m⟩
  · have m := W.swap.thin_five M
    rw [show W.swap.a = W.y from rfl, Wy] at m
    exact ⟨y, mem_sdiff.mpr ⟨yL, yH⟩, zahle y yL m⟩

/-- The case (18,3,3) with six colours and exactly one common anchor. -/
theorem sechs18_eins : Aus 6 18 3 3 1 := by
  classical
  intro k c P L H h cP cL cH cI
  obtain ⟨a, ha, ca⟩ := billig h cP cL cH cI
  obtain ⟨b, hb, cb⟩ := billig h.spiegel cP cH cL (by rwa [inter_comm])
  rw [masse_dual c b _ (by decide)] at cb
  obtain ⟨aL, aH⟩ := mem_sdiff.mp ha
  obtain ⟨bH, bL⟩ := mem_sdiff.mp hb
  have ba : b ≠ a := fun e => bL (e ▸ aL)
  let R := fun t => rolle 1000 18 false false gewichte (decide (t ∈ L)) (decide (t ∈ H))
  let B := fun t => if t = a ∨ t = b then 79215 else R t
  have r1 : rolle 1000 18 false false gewichte false false = 1609667 := by decide +kernel
  have r2 : rolle 1000 18 false false gewichte true false = 590180 := by decide +kernel
  have r3 : rolle 1000 18 false false gewichte false true = 590180 := by decide +kernel
  have r4 : rolle 1000 18 false false gewichte true true = 882 := by decide +kernel
  have l := bilanz (Q := P) 1000 gewichte (by decide) (fun x o _ => h.farben x o) B
    (fun t _ => by
      by_cases e : t = a ∨ t = b
      · simp only [B, e, ite_true]
        rcases e with rfl | rfl
        · exact ca
        · exact cb
      · simp only [B, e, ite_false]
        exact rolle_le h 1000 gewichte t (by simp) (by simp))
  have total := rollen_summe h.teilL h.teilH (rolle 1000 18 false false gewichte)
  rw [cP, cL, cH, cI, r1, r2, r3, r4] at total
  have aP := h.teilL aL
  have bP : b ∈ P.erase a := mem_erase.mpr ⟨ba, h.teilH bH⟩
  have e1 := add_sum_erase P B aP
  have e2 := add_sum_erase (P.erase a) B bP
  have f1 := add_sum_erase P R aP
  have f2 := add_sum_erase (P.erase a) R bP
  have rest : ∑ t ∈ (P.erase a).erase b, B t = ∑ t ∈ (P.erase a).erase b, R t :=
    sum_congr rfl fun t ht => by
      obtain ⟨tb, ht⟩ := mem_erase.mp ht
      simp [B, tb, (mem_erase.mp ht).1]
  have Ba : B a = 79215 := by simp [B]
  have Bb : B b = 79215 := by simp [B]
  have Ra : R a = 590180 := by simp only [R, aL, aH, decide_true, decide_false, r2]
  have Rb : R b = 590180 := by simp only [R, bL, bH, decide_true, decide_false, r3]
  have ws : gewichte.sum = 2950 := by decide
  rw [ws] at l
  change ∑ t ∈ P, R t = _ at total
  omega

/-- **(18,3,3) with six colours**, for every overlap. -/
theorem sechs18voll (s : ℕ) : Aus 6 18 3 3 s := by
  by_cases e : s = 1
  · subst e; exact sechs18_eins
  · exact sechs18m s e

end Kern
