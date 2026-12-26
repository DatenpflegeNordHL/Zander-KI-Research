/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Mehr9GKopf
import SevenColors.Mehr9Stufe

/-! Soundness of the checker in Mehr9GKopf.lean, and the weighting that ends each graph. -/

open Finset
namespace Kern.Neuner
open Zehner (mit bit mind hol Tab wenn_eq mit_eq bit_eq mind_wahr)

variable {g : Farbung}

/-! ### Tables -/

theorem sieben_bit : ∀ w < 36, Auf (siebenE w) (univ \ paar w) := by unfold Auf; decide +kernel

theorem teile_bit : ∀ w < 36, ∀ t < 84, (teile w).testBit t = true ↔ Disjoint (menge t) (paar w) := by
  decide +kernel

theorem teile_lt {w t : ℕ} (h : (teile w).testBit t = true) : t < 84 := by
  by_contra c
  have : teile w < 2^t := lt_of_lt_of_le (Nat.mod_lt _ (by decide))
    ((by norm_num : (0x1000000000000000000000 : ℕ) = 2^84) ▸ Nat.pow_le_pow_right (by omega) (by omega))
  rw [Nat.testBit_lt_two_pow this] at h
  cases h

theorem menge_sur {X : Finset (Fin 9)} (h : X.card = 6) : ∃ t < 84, menge t = X := by
  have e : (range 84).image menge = powersetCard 6 univ := by
    refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
      exact mem_powersetCard.mpr ⟨subset_univ _, menge_card t (mem_range.mp ht)⟩
    · rw [card_image_of_injOn fun a ha b hb => menge_inj a (mem_range.mp ha) b (mem_range.mp hb),
        card_powersetCard]
      decide
  have : X ∈ (range 84).image menge := by rw [e]; exact mem_powersetCard.mpr ⟨subset_univ _, h⟩
  obtain ⟨t, ht, e⟩ := mem_image.mp this
  exact ⟨t, mem_range.mp ht, e⟩

/-! ### Trees -/

/-- Colour 2 has exactly the pairs in `G`. -/
def Graph (G : ℕ) (g : Farbung) : Prop := ∀ e < 36, G.testBit e = true ↔ g (paar e) = some 2

/-- The six-sets in `p` have at least six pairs of colour `r`. -/
def Viel (g : Farbung) (r : Fin 3) (p : ℕ) : Prop :=
  ∀ t, p.testBit t = true → t < 84 ∧ 6 ≤ zahl g r (sechs t)

theorem Viel.oder {r : Fin 3} {p q : ℕ} (P : Viel g r p) (Q : Viel g r q) : Viel g r (p ||| q) := by
  intro t h
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  exact h.elim (P t) (Q t)

theorem viel_null (r : Fin 3) : Viel g r 0 := fun t h => by simp at h

theorem hat_null (r : Fin 3) : Hat g r 0 := fun e h => by simp at h

theorem Viel.teil {r : Fin 3} {p E : ℕ} (P : Viel g r p) (h : Nat.beq (Nat.land E p) E = true) :
    Viel g r E := by
  intro t ht
  have h := Nat.eq_of_beq_eq_true h
  change E &&& p = E at h
  rw [← h, Nat.testBit_and, Bool.and_eq_true] at ht
  exact P t ht.2

theorem Hat.teil {r : Fin 3} {p E : ℕ} (P : Hat g r p) (h : Nat.beq (Nat.land E p) E = true) :
    Hat g r E := by
  intro t ht
  have h := Nat.eq_of_beq_eq_true h
  change E &&& p = E at h
  rw [← h, Nat.testBit_and, Bool.and_eq_true] at ht
  exact P t ht.2

theorem Graph.hat {G : ℕ} (H : Graph G g) (lt : G < 2^36) : Hat g 2 G := by
  intro e he
  have : e < 36 := by
    by_contra c
    rw [Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))] at he
    cases he
  exact ⟨this, (H e this).mp he⟩

/-- Seven-sets with at most two pairs of colour 2 are of one kind. -/
def Einh (g : Farbung) : Prop := ∀ w < 36, zahl g 2 (siebenE w) ≤ 2 →
  Viel g 0 (teile w) ∨ Viel g 1 (teile w)

theorem einh (N : Neu g) (aus : ¬ Ausnahme g) : Einh g := by
  intro w hw c
  have e : zahl g 2 (sieben w) = zahl g 2 (siebenE w) := by
    unfold zahl; congr 1; refine filter_congr fun e he => ?_
    rw [sieben_auf w hw e (mem_range.mp he), sieben_bit w hw e (mem_range.mp he)]
  rcases einheitlich N aus hw (e ▸ c) with h | h
  · exact .inl fun t ht => ⟨teile_lt ht, h t (teile_lt ht) ((teile_bit w hw t (teile_lt ht)).mp ht)⟩
  · exact .inr fun t ht => ⟨teile_lt ht, h t (teile_lt ht) ((teile_bit w hw t (teile_lt ht)).mp ht)⟩

theorem wenig {G w : ℕ} (H : Graph G g) (h : mind 3 (Nat.land G (siebenE w)) = false) :
    zahl g 2 (siebenE w) ≤ 2 := by
  by_contra c
  refine Bool.noConfusion (h.symm.trans (mind_viel (S := (range 36).filter fun e =>
    (siebenE w).testBit e = true ∧ g (paar e) = some 2) (fun e he => ?_) (by
      change 3 ≤ zahl g 2 (siebenE w); omega)))
  obtain ⟨a, b, c⟩ := mem_filter.mp he
  change (G &&& siebenE w).testBit e = true
  rw [Nat.testBit_and, b, (H e (mem_range.mp a)).mpr c]; rfl

theorem balanceG_wahr {pa pb a b : ℕ} (PA : Viel g 0 pa) (PB : Viel g 1 pb) (A : Hat g 0 a)
    (B : Hat g 1 b) {f : ℕ → Bool} {k : ℕ} : ∀ {y v u : ℕ}, balanceG pa pb a b f k y v u = true →
    ∃ (Z : Finset ℕ) (w : ℕ), Z.card = k ∧ (∀ t ∈ Z, v ≤ t ∧ Bal g t) ∧ f w = true ∧
      (∀ e, u.testBit e = true → w.testBit e = true) ∧
      ∀ t ∈ Z, ∀ e, (sechs t).testBit e = true → w.testBit e = true := by
  induction k with
  | zero => intro y v u h; exact ⟨∅, u, rfl, by simp, h, fun _ h => h, by simp⟩
  | succ k ih =>
    intro y v u h
    have e : balanceG pa pb a b f (k+1) y v u = mit (Nat.mod y 128) (fun t =>
        @Bool.rec (fun _ => Bool) false (@Bool.rec (fun _ => Bool) false
        (mit (sechs t) fun U => @Bool.rec (fun _ => Bool) false
          (@Bool.rec (fun _ => Bool) false
          (mit (Nat.div y 128) fun y => mit (Nat.lor u U) fun u => balanceG pa pb a b f k y (Nat.succ t) u)
          (@Bool.rec (fun _ => Bool) (mind 6 (Nat.land b U)) true (bit pb t)))
          (@Bool.rec (fun _ => Bool) (mind 6 (Nat.land a U)) true (bit pa t)))
        (Nat.blt t 84)) (Nat.ble v t)) := rfl
    rw [e] at h
    simp only [wenn_eq, mit_eq, bit_eq, Bool.cond_false_right, Bool.cond_true_left, Bool.and_eq_true,
      Bool.or_eq_true] at h
    obtain ⟨vt, lt, ma, mb, h⟩ := h
    obtain ⟨Z, w, cZ, hZ, fw, uw, Zw⟩ := ih h
    have vt : v ≤ Nat.mod y 128 := Nat.le_of_ble_eq_true vt
    have lt : Nat.mod y 128 < 84 := by simpa [Nat.blt_eq] using lt
    refine ⟨insert (Nat.mod y 128) Z, w, ?_, ?_, fw, fun e he => uw e ?_, ?_⟩
    · rw [card_insert_of_notMem fun m => ?_, cZ]
      have := (hZ _ m).1; omega
    · intro t ht
      rcases mem_insert.mp ht with rfl | ht
      · exact ⟨vt, lt, ma.elim (fun h => (PA _ h).2) A.mind, mb.elim (fun h => (PB _ h).2) B.mind⟩
      · exact ⟨by have := (hZ t ht).1; omega, (hZ t ht).2⟩
    · change (u ||| sechs (Nat.mod y 128)).testBit e = true
      rw [Nat.testBit_or, he]; rfl
    · intro t ht e he
      rcases mem_insert.mp ht with rfl | ht
      · refine uw e ?_
        change (u ||| sechs (Nat.mod y 128)).testBit e = true
        rw [Nat.testBit_or, he, Bool.or_true]
      · exact Zw t ht e he

theorem fuenfzehn (R : Regeln17 g) {t : ℕ} (ht : t < 84) :
    15 = zahl g 0 (sechs t) + zahl g 1 (sechs t) + zahl g 2 (sechs t) := by
  have f15 := (by decide +kernel : ∀ t < 84,
    ((range 36).filter fun e => (sechs t).testBit e = true).card = 15) t ht
  have e (r : Fin 3) : zahl g r (sechs t) =
      (((range 36).filter fun e => (sechs t).testBit e = true).filter fun e => g (paar e) = some r).card := by
    rw [filter_filter]; rfl
  rw [e, e, e, ← f15, ← card_union_of_disjoint, ← card_union_of_disjoint]
  · congr 1
    ext e
    constructor
    · intro he
      obtain ⟨c, hc⟩ := R.paare _ (paar_card e (mem_range.mp (mem_filter.mp he).1))
      match c with
      | 0 => exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨he, hc⟩))
      | 1 => exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨he, hc⟩))
      | 2 => exact mem_union_right _ (mem_filter.mpr ⟨he, hc⟩)
    · intro he
      rcases mem_union.mp he with he | he
      · rcases mem_union.mp he with he | he <;> exact (mem_filter.mp he).1
      · exact (mem_filter.mp he).1
  · refine disjoint_left.mpr fun e he h2 => ?_
    have h2 := (mem_filter.mp h2).2
    rcases mem_union.mp he with he | he <;> have h1 := (mem_filter.mp he).2 <;> rw [h1] at h2 <;>
      exact absurd (Option.some.inj h2) (by decide)
  · refine disjoint_left.mpr fun e he h2 => ?_
    have h1 := (mem_filter.mp he).2
    rw [(mem_filter.mp h2).2] at h1
    exact absurd (Option.some.inj h1) (by decide)

/-- What a tree proves. -/
def Ziel (g : Farbung) (E : ℕ) : Prop := ∃ j < 16, Viel g 0 (feld E j) ∨ Viel g 1 (feld E j)

variable {Z : Tab} {cz G E my : ℕ}

theorem laufG_null (d pa pb a b : ℕ) : laufG Z cz G E my d 0 pa pb a b = 0 := by cases d <;> rfl

theorem schrittG_eq (d x pa pb a b : ℕ) : laufG Z cz G E my (d+1) x pa pb a b =
    schrittG Z cz G E my (laufG Z cz G E my d) x pa pb a b := rfl

theorem laufG_wahr (N : Neu g) (lt : G < 2^36) (H : Graph G g) (hE : Einh g) (hy : zahl g 0 my ≤ 5)
    (hZ : ∀ j < cz, Hat g 0 (ein Z j).1 → Hat g 1 (ein Z j).2 → Ziel g E) {d : ℕ} :
    ∀ {x pa pb a b : ℕ}, Viel g 0 pa → Viel g 1 pb → Hat g 0 a → Hat g 1 b →
      laufG Z cz G E my d x pa pb a b ≠ 0 → Ziel g E := by
  have HG := H.hat lt
  induction d with
  | zero => intro x pa pb a b _ _ _ _ h; exact absurd rfl h
  | succ d ih =>
    intro x pa pb a b PA PB A B h
    have zwei {z a0 a1 a2 a3 b0 b1 b2 b3 : ℕ}
        (h : laufG Z cz G E my d (laufG Z cz G E my d z a0 a1 a2 a3) b0 b1 b2 b3 ≠ 0) :
        laufG Z cz G E my d z a0 a1 a2 a3 ≠ 0 := fun e => h (by rw [e, laufG_null])
    rw [schrittG_eq] at h
    simp only [schrittG, wenn_eq, mit_eq] at h
    cases t3 : Nat.beq (Nat.mod x 8) 3 with
    | true =>
      rw [t3, Bool.cond_true] at h
      cases m : balanceG pa pb a b (fun u => mind (Nat.sub 6 (Nat.mod (Nat.div x 8) 8))
          (Nat.xor G (Nat.land G u))) (Nat.mod (Nat.div x 8) 8) (Nat.div (Nat.div x 8) 8) 0 0 with
      | false => rw [m] at h; exact absurd rfl h
      | true =>
        obtain ⟨T, u, cT, hT, h, _, hu⟩ := balanceG_wahr PA PB A B m
        obtain ⟨S, cS, hS⟩ := mind_wahr h
        have := antikette N (Z := T) (S := S) (fun t ht => (hT t ht).2)
          (fun e he => HG e (xor_bit (hS e he)).1) fun t ht e he => by
            cases m : (sechs t).testBit e with
            | false => rfl
            | true => rw [← (xor_bit (hS e he)).2, hu t ht e m]
        rw [cS, Nat.sub_eq] at this
        omega
    | false =>
    rw [t3, Bool.cond_false] at h
    cases t2 : Nat.beq (Nat.mod x 8) 2 with
    | true =>
      rw [t2, Bool.cond_true] at h
      cases m : zaehlG G my a b (Nat.mod (Nat.div x 8) 4) with
      | false => rw [m] at h; exact absurd rfl h
      | true =>
        exfalso
        have ha := N.a
        have hb := N.b
        unfold zaehlG at m
        simp only [wenn_eq] at m
        cases i0 : Nat.beq (Nat.mod (Nat.div x 8) 4) 0 with
        | true =>
          rw [i0, Bool.cond_true] at m
          obtain ⟨S, cS, hS⟩ := mind_wahr m
          have := zahl_rest (g := g) (r := 0) (S := S)
            fun e he => HG.oder B (by decide) (by decide) (hS e he)
          omega
        | false =>
          rw [i0, Bool.cond_false] at m
          cases i1 : Nat.beq (Nat.mod (Nat.div x 8) 4) 1 with
          | true =>
            rw [i1, Bool.cond_true] at m
            obtain ⟨S, cS, hS⟩ := mind_wahr m
            have := zahl_rest (g := g) (r := 1) (S := S)
              fun e he => HG.oder A (by decide) (by decide) (hS e he)
            omega
          | false =>
            rw [i1, Bool.cond_false] at m
            have := A.mind m
            omega
    | false =>
    rw [t2, Bool.cond_false] at h
    cases t1 : Nat.beq (Nat.mod x 8) 1 with
    | true =>
      rw [t1, Bool.cond_true] at h
      cases lt : Nat.blt (Nat.mod (Nat.div x 8) 64) 36 with
      | false => rw [lt] at h; exact absurd rfl h
      | true =>
        rw [lt, Bool.cond_true, bit_eq] at h
        have lt : Nat.mod (Nat.div x 8) 64 < 36 := by simpa [Nat.blt_eq] using lt
        cases c : G.testBit (Nat.mod (Nat.div x 8) 64) with
        | true => rw [c] at h; exact absurd rfl h
        | false =>
          rw [c, Bool.cond_false] at h
          obtain ⟨t, gt⟩ := N.R.paare _ (paar_card _ lt)
          match t with
          | 0 => exact ih PA PB (A.zu lt gt) B (zwei h)
          | 1 => exact ih PA PB A (B.zu lt gt) h
          | 2 => rw [(H _ lt).mpr gt] at c; cases c
    | false =>
    rw [t1, Bool.cond_false] at h
    cases t4 : Nat.beq (Nat.mod x 8) 4 with
    | true =>
      rw [t4, Bool.cond_true, bit_eq] at h
      cases c : pa.testBit (Nat.mod (Nat.div x 8) 128) with
      | false => rw [c] at h; exact absurd rfl h
      | true =>
        rw [c, Bool.cond_true] at h
        cases m : mind 10 (Nat.land (Nat.lor G b) (sechs (Nat.mod (Nat.div x 8) 128))) with
        | false => rw [m] at h; exact absurd rfl h
        | true =>
          exfalso
          obtain ⟨lt, six⟩ := PA _ c
          have f := fuenfzehn N.R lt
          obtain ⟨S, cS, hS⟩ := mind_wahr m
          have : S.card ≤ zahl g 1 (sechs (Nat.mod (Nat.div x 8) 128)) +
              zahl g 2 (sechs (Nat.mod (Nat.div x 8) 128)) := by
            refine (card_le_card fun e he => ?_).trans (card_union_le _ _)
            have k := hS e he
            change ((G ||| b) &&& _).testBit e = true at k
            rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_or, Bool.or_eq_true] at k
            rcases k.1 with q | q
            · exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (HG e q).1, k.2, (HG e q).2⟩)
            · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (B e q).1, k.2, (B e q).2⟩)
          omega
    | false =>
    rw [t4, Bool.cond_false] at h
    cases t5 : Nat.beq (Nat.mod x 8) 5 with
    | true =>
      rw [t5, Bool.cond_true] at h
      cases lt : Nat.blt (Nat.mod (Nat.div x 8) 64) 36 with
      | false => rw [lt] at h; exact absurd rfl h
      | true =>
        rw [lt, Bool.cond_true] at h
        have lt : Nat.mod (Nat.div x 8) 64 < 36 := by simpa [Nat.blt_eq] using lt
        cases c : mind 3 (Nat.land G (siebenE (Nat.mod (Nat.div x 8) 64))) with
        | true => rw [c] at h; exact absurd rfl h
        | false =>
          rw [c, Bool.cond_false] at h
          rcases hE _ lt (wenig H c) with V | V
          · exact ih (PA.oder V) PB A B (zwei h)
          · exact ih PA (PB.oder V) A B h
    | false =>
    rw [t5, Bool.cond_false] at h
    cases t6 : Nat.beq (Nat.mod x 8) 6 with
    | true =>
      rw [t6, Bool.cond_true] at h
      have lt : Nat.mod (Nat.div x 8) 16 < 16 := Nat.mod_lt _ (by decide)
      cases c : Nat.beq (Nat.land (feld E (Nat.mod (Nat.div x 8) 16)) pa)
          (feld E (Nat.mod (Nat.div x 8) 16)) with
      | true => exact ⟨_, lt, .inl (PA.teil c)⟩
      | false =>
        rw [c, Bool.cond_false] at h
        cases c : Nat.beq (Nat.land (feld E (Nat.mod (Nat.div x 8) 16)) pb)
            (feld E (Nat.mod (Nat.div x 8) 16)) with
        | true => exact ⟨_, lt, .inr (PB.teil c)⟩
        | false => rw [c] at h; exact absurd rfl h
    | false =>
    rw [t6, Bool.cond_false] at h
    cases t7 : Nat.beq (Nat.mod x 8) 7 with
    | true =>
      rw [t7, Bool.cond_true] at h
      cases lt : Nat.blt (Nat.mod (Nat.div x 8) 4096) cz with
      | false => rw [lt] at h; exact absurd rfl h
      | true =>
        rw [lt, Bool.cond_true, hol_ein Z _ fun ma mb => _] at h
        cases c : Nat.beq (Nat.land (ein Z (Nat.mod (Nat.div x 8) 4096)).1 a)
            (ein Z (Nat.mod (Nat.div x 8) 4096)).1 with
        | false => rw [c] at h; exact absurd rfl h
        | true =>
          rw [c, Bool.cond_true] at h
          cases c' : Nat.beq (Nat.land (ein Z (Nat.mod (Nat.div x 8) 4096)).2 b)
              (ein Z (Nat.mod (Nat.div x 8) 4096)).2 with
          | false => rw [c'] at h; exact absurd rfl h
          | true => exact hZ _ (by simpa [Nat.blt_eq] using lt) (A.teil c) (B.teil c')
    | false => rw [t7] at h; exact absurd rfl h

/-! ### One graph -/

/-- The situation at graph `G`: seven-sets with few pairs of colour 2 carry much of colour 0. -/
structure Lage (G : ℕ) (g : Farbung) : Prop where
  N : Neu g
  H : Graph G g
  vor : ∀ w < 36, zahl g 2 (siebenE w) ≤ 2 → Viel g 0 (teile w)

/-- In every situation at `G` the six-sets in `p` have six pairs of colour 0. -/
def Gross (G p : ℕ) : Prop := ∀ g, Lage G g → Viel g 0 p

theorem nichts_wahr (h : Ziel g nichts) : False := by
  obtain ⟨j, hj, h⟩ := h
  have b := (by decide +kernel : ∀ j < 16, (feld nichts j).testBit 84 = true) j hj
  rcases h with h | h <;> have := (h 84 b).1 <;> omega

theorem stueck_wahr {p t : ℕ} (lt : G < 2^36) (P : Gross G p) {l : List ℕ} {i : ℕ}
    (h : stueck Z G p t l i = true) (k : ℕ) (e : i + l.length = k) : ∀ j < k, i ≤ j → ∀ g, Lage G g →
      zahl g 0 (sechs t) ≤ 5 → Hat g 0 (ein Z j).1 → Hat g 1 (ein Z j).2 → False := by
  induction l generalizing i with
  | nil => intro j a b; simp at e; omega
  | cons x l ih =>
    change (@Bool.rec (fun _ => Bool) false (mit (Nat.succ i) (stueck Z G p t l))
      (hol Z i fun ma mb => Nat.blt 0 (laufG leer 0 G nichts (sechs t) 60 x p 0 ma mb))) = true at h
    rw [wenn_eq, mit_eq, Bool.cond_false_right, Bool.and_eq_true, hol_ein Z _ fun ma mb => _] at h
    intro j jk ij
    rcases Nat.eq_or_lt_of_le ij with rfl | ij
    · intro g L y A B
      have := laufG_wahr (E := nichts) L.N lt L.H (fun w hw c => .inl (L.vor w hw c)) y
        (fun j hj => absurd hj (Nat.not_lt_zero j)) (P g L) (viel_null 1) A B
        (Nat.pos_iff_ne_zero.mp (by simpa [Nat.blt_eq] using h.1))
      exact nichts_wahr this
    · exact ih h.2 (by rw [List.length_cons] at e; omega) j jk ij

theorem oben_wahr {p t x : ℕ} (lt : G < 2^36) (P : Gross G p) (h : oben Z cz G p t x = true)
    (hZ : ∀ j < cz, ∀ g, Lage G g → zahl g 0 (sechs t) ≤ 5 → Hat g 0 (ein Z j).1 →
      Hat g 1 (ein Z j).2 → False) : ∀ g, Lage G g → 6 ≤ zahl g 0 (sechs t) := by
  intro g L
  by_contra y
  have y : zahl g 0 (sechs t) ≤ 5 := by omega
  have := laufG_wahr (E := nichts) L.N lt L.H (fun w hw c => .inl (L.vor w hw c)) y
    (fun j hj a b => (hZ j hj g L y a b).elim) (P g L) (viel_null 1) (hat_null _)
    (hat_null _) (Nat.pos_iff_ne_zero.mp (by simpa [Nat.blt_eq, oben] using h))
  exact nichts_wahr this

theorem grund_wahr : Gross G (grund G) := by
  intro g L
  have key (n) (hn : n ≤ 36) : Viel g 0 (@Nat.rec (fun _ => ℕ) 0 (fun w r => @Bool.rec (fun _ => ℕ)
      (Nat.lor r (teile w)) r (mind 3 (Nat.land G (siebenE w)))) n) := by
    induction n with
    | zero => exact viel_null 0
    | succ n ih =>
      dsimp only
      rw [wenn_eq]
      cases c : mind 3 (Nat.land G (siebenE n)) with
      | true => exact ih (by omega)
      | false => exact (ih (by omega)).oder (L.vor n (by omega) (wenig L.H c))
  exact key 36 le_rfl

/-- Colours 0 and 1 exchanged. -/
def tausch (g : Farbung) : Farbung := wirk (Equiv.refl _) (Equiv.swap 0 1) g

theorem kante_refl {e : ℕ} (h : e < 36) : kante (Equiv.refl _) e = e := by
  have k := kante_wahr (Equiv.refl _) h
  exact paar_inj _ k.1 e h (by rw [k.2]; exact map_refl)

theorem zahl_tausch {r : Fin 3} {m : ℕ} : zahl (tausch g) r m = zahl g (Equiv.swap 0 1 r) m :=
  zahl_wirk fun e he => by rw [kante_refl he]

theorem Graph.tausch {G : ℕ} (H : Graph G g) : Graph G (tausch g) := fun e he => by
  rw [H e he, Neuner.tausch, wirk_paar he, kante_refl he]
  exact Iff.rfl

theorem Neu.tausch (N : Neu g) : Neu (tausch g) := N.wirk _ (by decide)

theorem einig_wahr {x : ℕ} (lt : G < 2^36) (h : einig G E x = true) (N : Neu g) (aus : ¬ Ausnahme g)
    (H : Graph G g) : ∃ j < 16, Viel g 0 (feld E j) ∨ Viel (tausch g) 0 (feld E j) := by
  obtain ⟨j, hj, V⟩ := laufG_wahr (my := 0) N lt H (einh N aus) (by rw [zahl_null]; omega)
    (fun j hj => absurd hj (Nat.not_lt_zero j)) (viel_null 0) (viel_null 1) (hat_null _) (hat_null _)
    (Nat.pos_iff_ne_zero.mp (by simpa [Nat.blt_eq, einig] using h))
  exact ⟨j, hj, V.imp id fun V t ht => ⟨(V t ht).1, by rw [zahl_tausch]; exact (V t ht).2⟩⟩

theorem grund_low {w : ℕ} (hw : w < 36) (m : mind 3 (Nat.land G (siebenE w)) = false) {t : ℕ}
    (ht : (teile w).testBit t = true) : (grund G).testBit t = true := by
  have key (n) : w < n → (@Nat.rec (fun _ => ℕ) 0 (fun w r => @Bool.rec (fun _ => ℕ)
      (Nat.lor r (teile w)) r (mind 3 (Nat.land G (siebenE w)))) n : ℕ).testBit t = true := by
    induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro h
      dsimp only
      rw [wenn_eq]
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
      · cases mind 3 (Nat.land G (siebenE n)) with
        | true => exact ih h
        | false =>
          change (_ ||| _ : ℕ).testBit t = true
          rw [Nat.testBit_or, ih h]; rfl
      · rw [m]
        change (_ ||| _ : ℕ).testBit t = true
        rw [Nat.testBit_or, ht, Bool.or_true]
  exact key 36 hw

theorem lage_von (lt : G < 2^36) (N : Neu g) (H : Graph G g) (V : Viel g 0 (grund G)) : Lage G g :=
  ⟨N, H, fun w hw c t ht => V t (grund_low hw (by
    cases m : mind 3 (Nat.land G (siebenE w)) with
    | false => rfl
    | true => have := (H.hat lt).mind m; omega) ht)⟩

/-- `q` maps `G` to itself and the six-set `t` to `s`. -/
noncomputable def bahnE (G t : ℕ) (p : ℕ × ℕ) : Bool :=
  umb p.1 && Nat.blt p.2 84 && ((List.range 36).all fun e => G.testBit e == G.testBit (bild p.1 e)) &&
    (List.range 36).all fun e => (sechs t).testBit e == (sechs p.2).testBit (bild p.1 e)

theorem Lage.wirk {σ : Equiv.Perm (Fin 9)} (L : Lage G g)
    (h : ∀ e < 36, G.testBit e = G.testBit (kante σ e)) : Lage G (wirk σ (Equiv.refl _) g) := by
  refine ⟨L.N.wirk σ rfl, fun e he => ?_, fun w hw c t ht => ?_⟩
  · rw [h e he, wirk_paar he, L.H _ (kante_wahr σ he).1]; exact Iff.rfl
  · have k := kante_wahr σ hw
    have e : (univ \ paar w).map σ.toEmbedding = univ \ paar (kante σ w) := by rw [map_ohne, k.2]
    rw [zahl_auf (sieben_bit w hw) (sieben_bit _ k.1) e] at c
    have lt := teile_lt ht
    obtain ⟨s, hs, es⟩ := menge_sur (X := (menge t).map σ.toEmbedding) (by rw [card_map, menge_card t lt])
    rw [zahl_auf (sechs_auf lt) (sechs_auf hs) es.symm]
    refine ⟨lt, (L.vor _ k.1 c s ((teile_bit _ k.1 s hs).mpr ?_)).2⟩
    rw [es, k.2, disjoint_map]
    exact (teile_bit w hw t lt).mp ht

/-- The six-sets named in a list. -/
def marken (l : List (ℕ × ℕ)) : ℕ := l.foldr (fun p r => r ||| 2^p.2) 0

theorem bahn_wahr {p t : ℕ} (P : Gross G p) (h : ∀ g, Lage G g → 6 ≤ zahl g 0 (sechs t))
    {l : List (ℕ × ℕ)} (hl : l.all (bahnE G t) = true) {p' : ℕ} (e : p' = p ||| marken l) :
    Gross G p' := by
  subst e
  induction l with
  | nil => simpa [marken] using P
  | cons q l ih =>
    rw [List.all_cons, Bool.and_eq_true] at hl
    have ih := ih hl.2
    intro g L
    have k := hl.1
    simp only [bahnE, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at k
    obtain ⟨⟨⟨u, lt⟩, hG⟩, hT⟩ := k
    have lt : q.2 < 84 := by simpa [Nat.blt_eq] using lt
    obtain ⟨σ, hσ⟩ := umb_wahr u
    have s := h _ (L.wirk (σ := σ) fun e he => by rw [hG e he, bild_eq hσ he])
    rw [zahl_wirk (m' := sechs q.2) fun e he => by rw [hT e he, bild_eq hσ he]] at s
    have e : p ||| marken (q :: l) = (p ||| marken l) ||| 2^q.2 := by
      change p ||| (marken l ||| 2^q.2) = _
      rw [Nat.or_assoc]
    rw [e]
    refine (ih g L).oder fun i hi => ?_
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at hi
    subst hi
    exact ⟨lt, s⟩

/-! ### Weights -/

/-- Pairs of `G` in the six-set `t`. -/
def anteil (G t : ℕ) : ℕ := ((range 36).filter fun e => (sechs t).testBit e = true ∧ G.testBit e = true).card

/-- Weight of the sets `S` that do not meet `t`. -/
def leicht (ν : List (ℕ × ℕ)) (t : ℕ) : ℕ :=
  (ν.map fun s => if sechs t &&& s.1 = 0 then s.2 else 0).sum

/-- Upper bound for 13 times the weight `κ`. -/
def last (G κ : ℕ) (ν l : List (ℕ × ℕ)) : ℕ :=
  (l.map fun x => x.2 * min 5 (9 - anteil G x.1) + (x.2 * (4 - anteil G x.1) - leicht ν x.1)).sum +
  ∑ e ∈ (range 36).filter (fun e => G.testBit e = false),
    (κ - (l.map fun x => if (sechs x.1).testBit e = true then x.2 else 0).sum) +
  (ν.map fun s => s.2 * (5 - ((range 36).filter fun e => s.1.testBit e = true).card)).sum

/-- The weights are a proof that colour 1 has at most twelve pairs. -/
def gewogen (G p κ : ℕ) (ν l : List (ℕ × ℕ)) : Prop :=
  (l.map Prod.fst).Nodup ∧ (∀ x ∈ l, p.testBit x.1 = true) ∧
    (∀ s ∈ ν, ∀ e < 36, s.1.testBit e = true → G.testBit e = true) ∧ last G κ ν l < 13 * κ

instance (G p κ ν l) : Decidable (gewogen G p κ ν l) := by unfold gewogen; infer_instance

theorem sum_tausch {ι : Type} (s : Finset ι) (l : List (ℕ × ℕ)) (f : ℕ × ℕ → ι → ℕ) :
    ∑ i ∈ s, (l.map fun x => f x i).sum = (l.map fun x => ∑ i ∈ s, f x i).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih]

theorem sum_le {l : List (ℕ × ℕ)} {f h : ℕ × ℕ → ℕ} (H : ∀ x ∈ l, f x ≤ h x) :
    (l.map f).sum ≤ (l.map h).sum := List.sum_le_sum H

theorem sum_plus {l : List (ℕ × ℕ)} {f h : ℕ × ℕ → ℕ} :
    (l.map fun x => f x + h x).sum = (l.map f).sum + (l.map h).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem gewogen_wahr {p κ : ℕ} {ν l : List (ℕ × ℕ)} (h : gewogen G p κ ν l) (N : Neu g)
    (H : Graph G g) (P : Viel g 0 p) : False := by
  classical
  obtain ⟨nd, hp, hν, kl⟩ := h
  let B := (range 36).filter fun e => voll.testBit e = true ∧ g (paar e) = some 1
  have hB : 13 ≤ B.card := N.b
  have mB {e} (he : e ∈ B) : e < 36 ∧ g (paar e) = some 1 :=
    ⟨mem_range.mp (mem_filter.mp he).1, (mem_filter.mp he).2.2⟩
  let b (t : ℕ) := zahl g 1 (sechs t)
  let bal (t : ℕ) : Prop := t ∈ l.map Prod.fst ∧ 6 ≤ b t
  -- each pair of colour 1 is paid
  have one : κ * B.card ≤ (l.map fun x => x.2 * b x.1).sum +
      ∑ e ∈ (range 36).filter (fun e => G.testBit e = false),
        (κ - (l.map fun x => if (sechs x.1).testBit e = true then x.2 else 0).sum) := by
    have h1 : κ * B.card ≤ ∑ e ∈ B, ((l.map fun x => if (sechs x.1).testBit e = true then x.2 else 0).sum +
        (κ - (l.map fun x => if (sechs x.1).testBit e = true then x.2 else 0).sum)) := by
      rw [mul_comm, ← smul_eq_mul, ← sum_const]
      exact Finset.sum_le_sum fun e _ => by omega
    refine h1.trans ?_
    rw [sum_add_distrib, sum_tausch]
    refine Nat.add_le_add (sum_le fun x _ => ?_) (sum_le_sum_of_subset fun e he => ?_)
    · rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
      refine Nat.mul_le_mul_left _ (card_le_card fun e he => ?_)
      obtain ⟨a, c⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨mem_range.mpr (mB a).1, c, (mB a).2⟩
    · refine mem_filter.mpr ⟨mem_range.mpr (mB he).1, ?_⟩
      cases c : G.testBit e with
      | false => rfl
      | true =>
        have := (H e (mB he).1).mp c
        rw [(mB he).2] at this
        exact absurd (Option.some.inj this) (by decide)
  -- each six-set
  have two (x) (hx : x ∈ l) : x.2 * b x.1 ≤ (x.2 * min 5 (9 - anteil G x.1) +
      (x.2 * (4 - anteil G x.1) - leicht ν x.1)) + if bal x.1 then leicht ν x.1 else 0 := by
    obtain ⟨lt, six⟩ := P x.1 (hp x hx)
    have f := fuenfzehn N.R lt
    have c : zahl g 2 (sechs x.1) = anteil G x.1 := by
      unfold zahl anteil; congr 1
      refine filter_congr fun e he => ?_
      rw [H e (mem_range.mp he)]
    have le : b x.1 ≤ 9 - anteil G x.1 := by change zahl g 1 (sechs x.1) ≤ _; omega
    by_cases s : 6 ≤ b x.1
    · rw [ite_eq_left (show bal x.1 from ⟨List.mem_map_of_mem hx, s⟩)]
      have : b x.1 ≤ min 5 (9 - anteil G x.1) + (4 - anteil G x.1) := by omega
      have := Nat.mul_le_mul_left x.2 this
      rw [Nat.mul_add] at this
      omega
    · have : b x.1 ≤ min 5 (9 - anteil G x.1) := by omega
      have := Nat.mul_le_mul_left x.2 this
      omega
  -- the antichain rule for each `S`
  have three : (l.map fun x => if bal x.1 then leicht ν x.1 else 0).sum ≤
      (ν.map fun s => s.2 * (5 - ((range 36).filter fun e => s.1.testBit e = true).card)).sum := by
    have e1 : (l.map fun x => if bal x.1 then leicht ν x.1 else 0).sum =
        ∑ t ∈ (l.map Prod.fst).toFinset, if bal t then leicht ν t else 0 := by
      rw [List.sum_toFinset _ nd, List.map_map]; rfl
    rw [e1, ← sum_filter]
    unfold leicht
    rw [sum_tausch]
    refine sum_le fun s hs => ?_
    rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    refine Nat.mul_le_mul_left _ ?_
    have := antikette N (Z := (((l.map Prod.fst).toFinset.filter bal).filter fun t => sechs t &&& s.1 = 0))
      (S := (range 36).filter fun e => s.1.testBit e = true) (fun t ht => ?_) (fun e he => ?_)
      (fun t ht e he => ?_)
    · refine Nat.le_sub_of_add_le ?_
      convert this using 2
    · obtain ⟨a, _⟩ := mem_filter.mp ht
      obtain ⟨_, m, six⟩ := mem_filter.mp a
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp m
      obtain ⟨lt, k⟩ := P x.1 (hp x hx)
      exact ⟨lt, k, six⟩
    · obtain ⟨a, c⟩ := mem_filter.mp he
      have a := mem_range.mp a
      exact ⟨a, (H e a).mp (hν s hs e a c)⟩
    · have z := (mem_filter.mp ht).2
      have := congrArg (Nat.testBit · e) z
      simpa [Nat.testBit_and, (mem_filter.mp he).2] using this
  have s2 := sum_le two
  rw [sum_plus] at s2
  have : 13 * κ ≤ κ * B.card := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hB
  unfold last at kl
  omega

/-! ### The verdict on one graph -/

/-- No nine points with this graph of colour 2, apart from the exception. -/
def Fertig (G : ℕ) : Prop := ∀ g, Neu g → ¬ Ausnahme g → Graph G g → False

theorem fertig_leicht {x : ℕ} (l : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ))) (lt : G < 2^36)
    (h : einig G E x = true)
    (hl : ∀ j < 16, feld E j = 2^84 ∨ ∃ z ∈ l, gewogen G (feld E j) z.1 z.2.1 z.2.2) : Fertig G := by
  intro g N aus H
  obtain ⟨j, hj, V⟩ := einig_wahr lt h N aus H
  rcases hl j hj with e | ⟨z, _, W⟩
  · rw [e] at V
    have b : (2^84 : ℕ).testBit 84 = true := by decide +kernel
    rcases V with V | V <;> have := (V 84 b).1 <;> omega
  · exact V.elim (gewogen_wahr W N H) (gewogen_wahr W N.tausch H.tausch)

theorem fertig_schwer {x p κ : ℕ} {ν l : List (ℕ × ℕ)} (lt : G < 2^36) (h : einig G E x = true)
    (hE : feld E 0 = grund G ∧ ∀ j < 16, j = 0 ∨ feld E j = 2^84) (P : Gross G p)
    (W : gewogen G p κ ν l) : Fertig G := by
  intro g N aus H
  obtain ⟨j, hj, V⟩ := einig_wahr lt h N aus H
  rcases hE.2 j hj with rfl | e
  · rw [hE.1] at V
    rcases V with V | V
    · exact gewogen_wahr W N H (P _ (lage_von lt N H V))
    · exact gewogen_wahr W N.tausch H.tausch (P _ (lage_von lt N.tausch H.tausch V))
  · rw [e] at V
    have b : (2^84 : ℕ).testBit 84 = true := by decide +kernel
    rcases V with V | V <;> have := (V 84 b).1 <;> omega

/-! ### All graphs with at most five pairs -/

/-- `F` with the pair `e` is a renaming of a graph in `l`, for each pair `e` outside `F`. -/
noncomputable def weiter (l : List ℕ) (F : ℕ) (d : List (ℕ × ℕ)) : Bool := (List.range 36).all fun e =>
  F.testBit e || (let z := d.getD e (0, 0)
    umb z.2 && decide (z.1 < l.length) && (List.range 36).all fun i =>
      (l.getD z.1 0).testBit i == ((F ||| 2^e).testBit (bild z.2 i)))

/-- Every set of `k` pairs is a renaming of a graph in `l`. -/
def Alle (k : ℕ) (l : List ℕ) : Prop := ∀ S ⊆ range 36, S.card = k →
  ∃ σ : Equiv.Perm (Fin 9), ∃ G ∈ l, ∀ e < 36, G.testBit e = true ↔ kante σ e ∈ S

theorem alle_null : Alle 0 [0] := by
  intro S _ h
  rw [card_eq_zero] at h
  subst h
  exact ⟨Equiv.refl _, 0, by simp, fun e _ => by simp⟩

theorem kante_kette {σ ρ : Equiv.Perm (Fin 9)} {e : ℕ} (h : e < 36) :
    kante (ρ.trans σ) e = kante σ (kante ρ e) := by
  have a := kante_wahr (ρ.trans σ) h
  have b := kante_wahr ρ h
  have c := kante_wahr σ b.1
  refine paar_inj _ a.1 _ c.1 ?_
  rw [a.2, c.2, b.2, map_map]; rfl

theorem kante_sur (σ : Equiv.Perm (Fin 9)) {f : ℕ} (h : f < 36) : ∃ e < 36, kante σ e = f := by
  have k := kante_wahr σ.symm h
  refine ⟨_, k.1, ?_⟩
  rw [← kante_kette h, Equiv.symm_trans_self, kante_refl h]

theorem alle_weiter {k : ℕ} {l l' : List ℕ} (A : Alle k l) (d : List (List (ℕ × ℕ)))
    (h : ((l.zip d).all fun z => weiter l' z.1 z.2) = true) (len : l.length = d.length) :
    Alle (k+1) l' := by
  intro S hS c
  obtain ⟨f, hf⟩ := card_pos.mp (by omega : 0 < S.card)
  obtain ⟨σ, F, hF, e1⟩ := A (S.erase f) ((erase_subset _ _).trans hS) (by rw [card_erase_of_mem hf, c]; rfl)
  obtain ⟨e, he, ef⟩ := kante_sur σ (mem_range.mp (hS hf))
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hF
  have w := List.all_eq_true.mp h (l[n], d[n]) (List.mem_iff_getElem.mpr
    ⟨n, by rw [List.length_zip]; omega, by rw [List.getElem_zip]⟩)
  have w := List.all_eq_true.mp w e (List.mem_range.mpr he)
  have ne : (l[n]).testBit e = false := by
    cases t : (l[n]).testBit e with
    | false => rfl
    | true => exact absurd (ef ▸ (e1 e he).mp t) (notMem_erase f S)
  rw [ne, Bool.false_or] at w
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at w
  obtain ⟨⟨u, lt⟩, w⟩ := w
  obtain ⟨ρ, hρ⟩ := umb_wahr u
  refine ⟨ρ.trans σ, l'.getD (d[n].getD e (0, 0)).1 0, ?_, fun i hi => ?_⟩
  · rw [List.getD_eq_getElem _ _ lt]; exact List.getElem_mem lt
  · have k := kante_wahr ρ hi
    rw [w i hi, bild_eq hρ hi, kante_kette hi, Nat.testBit_or, Bool.or_eq_true, e1 _ k.1,
      Nat.testBit_two_pow, decide_eq_true_eq]
    constructor
    · rintro (h | h)
      · exact mem_of_mem_erase h
      · rw [← h, ef]; exact hf
    · intro h
      by_cases q : e = kante ρ i
      · exact .inr q
      · exact .inl (mem_erase.mpr ⟨fun h' => q (kante_inj σ he k.1 (ef.trans h'.symm)), h⟩)

theorem fertig_alle {k : ℕ} {l : List ℕ} (A : Alle k l) (F : ∀ G ∈ l, Fertig G) (N : Neu g)
    (c : zahl g 2 voll = k) : Ausnahme g := by
  by_contra aus
  obtain ⟨σ, G, hG, h⟩ := A _ (filter_subset _ _) c
  refine F G hG _ (N.wirk σ (τ := Equiv.refl _) rfl) (fun A => aus (A.wirk rfl)) fun e he => ?_
  have k := kante_wahr σ he
  rw [h e he, wirk_paar he, mem_filter]
  exact ⟨fun h => h.2.2, fun h => ⟨mem_range.mpr k.1, voll_bit _ k.1, h⟩⟩

end Kern.Neuner
