/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.ZehnBaum
import SevenColors.Lokal17
import Mathlib.Algebra.BigOperators.Fin

/-! # Ten points carry all three pair colours

`zehn`: under the local rules of `Lokal17` every ten-set contains pairs of all three colours.
`neun_schwach`: on every nine-set one of the three colours has at most five pairs.
Only `Regeln17` is used, for any number of points.  `Regeln25b.regeln17` in Dreier.lean supplies it.

The proof is a search over ten points.  Suppose colour 2 has no pair.  A pattern is a complete
colouring of the pairs of the first `k` points.  ZehnBaum.lean refutes a list of patterns one
after the other.  A tree adds one point and branches on its pairs and on the colours of four-sets
with six pairs of one colour.  A leaf is
* a nine-set below which all three colours are blocked, colour 2 by four-sets and forced six-sets
  (`blatt_wahr`),
* a nine-set excluded by counting (`zblatt_wahr`),
* an earlier pattern up to renaming and exchange of the two pair colours (`zitat_wahr`).
The last pattern is a single point, so no colouring is left (`nicht_zul`).  The kernel evaluates
the checker `lauf`; this file proves that a tree read to its end is a refutation (`lauf_wahr`). -/

open Finset
namespace Kern.Zehner

theorem wenn_eq {β : Type} (b : Bool) (t f : β) :
    @Bool.rec (fun _ => β) f t b = bif b then t else f := by cases b <;> rfl

theorem mit_eq {β : Type} (x : ℕ) (f : ℕ → β) : mit x f = f x := by cases x <;> rfl

theorem bit_eq (m i : ℕ) : bit m i = m.testBit i := by
  rw [Nat.testBit_eq_decide_div_mod_eq]; rfl

/-! ### Tables -/

/-- The entries of a table. -/
def Tab.liste : Tab → List (ℕ × ℕ)
  | .b m U => [(m, U)]
  | .k l r => l.liste ++ r.liste

theorem hol_eq {β : Type} (t : Tab) (i : ℕ) : ∃ p ∈ t.liste, ∀ f : ℕ → ℕ → β, hol t i f = f p.1 p.2 := by
  induction t generalizing i with
  | b m U => exact ⟨(m, U), by simp [Tab.liste], fun f => rfl⟩
  | k l r il ir =>
    have e (f : ℕ → ℕ → β) : hol (.k l r) i f = @Nat.rec (fun _ => β) (hol l (Nat.div i 2) f)
      (fun _ _ => hol r (Nat.div i 2) f) (Nat.mod i 2) := rfl
    cases h : Nat.mod i 2 with
    | zero =>
      obtain ⟨p, hp, q⟩ := il (Nat.div i 2)
      exact ⟨p, List.mem_append_left _ hp, fun f => by rw [e, h]; exact q f⟩
    | succ a =>
      obtain ⟨p, hp, q⟩ := ir (Nat.div i 2)
      exact ⟨p, List.mem_append_right _ hp, fun f => by rw [e, h]; exact q f⟩

/-- The point set of a bit pattern. -/
def menge (m : ℕ) : Finset (Fin 10) := univ.filter fun i => m.testBit i = true

theorem mem_menge {m : ℕ} {i : Fin 10} : i ∈ menge m ↔ m.testBit i = true := by simp [menge]

theorem menge_inj {a b : ℕ} (ha : a < 1024) (hb : b < 1024) (e : menge a = menge b) : a = b := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < 10
  · have := congrArg ((⟨i, hi⟩ : Fin 10) ∈ ·) e
    simp only [mem_menge, eq_iff_iff] at this
    exact Bool.eq_iff_iff.mpr this
  · have h : 1024 ≤ 2^i := (by norm_num : 1024 = 2^10) ▸ Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (ha.trans_le h), Nat.testBit_lt_two_pow (hb.trans_le h)]

/-- All sets that avoid the point `i`. -/
def frei (i : ℕ) : ℕ := (2^1024 - 1) / (2^2^i + 1)

theorem frei_bit : ∀ i < 10, ∀ m < 1024, (frei i).testBit m = !m.testBit i := by decide +kernel

/-- All sets. -/
def alles : ℕ := 2^1024 - 1

theorem alles_bit (m : ℕ) : alles.testBit m = decide (m < 1024) := by
  obtain ⟨n, hn, e⟩ : ∃ n, n = 1024 ∧ alles = 2^n - 1 := ⟨_, rfl, by rw [alles]⟩
  rw [e, Nat.testBit_two_pow_sub_one, hn]

/-- All subsets of `T`. -/
def teile (T : ℕ) : ℕ :=
  (List.range 10).foldr (fun i a => bif T.testBit i then a else a &&& frei i) alles

theorem teile_bit {T m : ℕ} : (teile T).testBit m = true ↔ m < 1024 ∧ menge m ⊆ menge T := by
  have key (l : List ℕ) (hl : ∀ i ∈ l, i < 10) : (l.foldr (fun i a =>
      bif T.testBit i then a else a &&& frei i) alles).testBit m = true ↔
      m < 1024 ∧ ∀ i ∈ l, m.testBit i = true → T.testBit i = true := by
    induction l with
    | nil => simp [alles_bit]
    | cons i l ih =>
      have ih := ih fun j hj => hl j (List.mem_cons_of_mem _ hj)
      rw [List.foldr_cons]
      cases c : T.testBit i with
      | true => simp only [Bool.cond_true, ih, List.forall_mem_cons, c, implies_true, true_and]
      | false =>
        simp only [Bool.cond_false, Nat.testBit_and, Bool.and_eq_true, ih, List.forall_mem_cons, c,
          Bool.false_eq_true, imp_false]
        constructor
        · rintro ⟨⟨h, k⟩, f⟩
          rw [frei_bit i (hl i (by simp)) m h] at f
          exact ⟨h, by simpa using f, k⟩
        · rintro ⟨h, f, k⟩
          exact ⟨⟨h, k⟩, by rw [frei_bit i (hl i (by simp)) m h]; simpa using f⟩
  rw [teile, key _ (fun i hi => List.mem_range.mp hi)]
  refine and_congr_right fun _ => ⟨fun h i hi => ?_, fun h i hi c => ?_⟩
  · exact mem_menge.mpr (h i (List.mem_range.mpr i.2) (mem_menge.mp hi))
  · exact mem_menge.mp (h (mem_menge (i := ⟨i, List.mem_range.mp hi⟩).mpr c))

/-- Number of points of a bit pattern. -/
def anzahl (m : ℕ) : ℕ := (List.range 10).foldr (fun i s => (m.testBit i).toNat + s) 0

theorem card_menge (m : ℕ) : (menge m).card = anzahl m := by
  have e (b : Bool) : (if b = true then 1 else 0) = b.toNat := by cases b <;> rfl
  rw [menge, card_filter]
  simp only [Fin.sum_univ_succ, e]
  rfl

theorem sechser_tab : ∀ p ∈ sechserT.liste, p.1 < 1024 ∧ anzahl p.1 = 6 ∧ p.2 = teile p.1 := by
  decide +kernel

theorem sechser_nodup : (sechserT.liste.map Prod.fst).Nodup := by decide +kernel

theorem neuner_tab : ∀ p ∈ neunerT.liste, anzahl p.1 = 9 ∧ p.2 = teile p.1 := by decide +kernel

theorem vierer_tab : ∀ p ∈ viererT.liste,
    p.1 < 1024 ∧ anzahl p.1 = 4 ∧ p.2 = teile p.1 &&& zweier := by decide +kernel

theorem zweier_bit : ∀ m < 1024, zweier.testBit m = decide (anzahl m = 2) := by decide +kernel

set_option exponentiation.threshold 1100 in
theorem zweier_lt {m : ℕ} (h : zweier.testBit m = true) : m < 1024 := by
  by_contra c
  rw [Nat.testBit_lt_two_pow ((by decide +kernel : zweier < 2^1024).trans_le
    (Nat.pow_le_pow_right (by omega) (by omega)))] at h
  cases h

/-! ### Counting bits -/

theorem bit_weg {p : ℕ} : ∃ i, (p+1).testBit i = true ∧ ((p+1) &&& p).testBit i = false := by
  by_contra h
  push Not at h
  have e : (p+1) &&& p = p+1 := Nat.eq_of_testBit_eq fun i => by
    cases c : (p+1).testBit i with
    | false => simp [Nat.testBit_and, c]
    | true => simpa using h i c
  have := Nat.and_le_right (n := p+1) (m := p)
  omega

theorem mind_wahr {k x : ℕ} (h : mind k x = true) :
    ∃ S : Finset ℕ, S.card = k ∧ ∀ i ∈ S, x.testBit i = true := by
  induction k generalizing x with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ k ih =>
    cases x with
    | zero => cases h
    | succ p =>
      obtain ⟨S, c, hS⟩ := ih (x := (p+1) &&& p) h
      obtain ⟨i, hi, ni⟩ := bit_weg (p := p)
      refine ⟨insert i S, ?_, ?_⟩
      · rw [card_insert_of_notMem fun m => Bool.noConfusion ((hS i m).symm.trans ni), c]
      · intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · exact hi
        · have := hS j hj
          rw [Nat.testBit_and, Bool.and_eq_true] at this
          exact this.1

theorem pop_wahr (k x : ℕ) :
    ∃ S : Finset ℕ, S.card = pop k x ∧ ∀ i ∈ S, x.testBit i = true := by
  induction k generalizing x with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ k ih =>
    cases x with
    | zero => exact ⟨∅, rfl, by simp⟩
    | succ p =>
      obtain ⟨S, c, hS⟩ := ih ((p+1) &&& p)
      obtain ⟨i, hi, ni⟩ := bit_weg (p := p)
      refine ⟨insert i S, ?_, ?_⟩
      · rw [card_insert_of_notMem fun m => Bool.noConfusion ((hS i m).symm.trans ni), c]; rfl
      · intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · exact hi
        · have := hS j hj
          rw [Nat.testBit_and, Bool.and_eq_true] at this
          exact this.1

/-! ### Colours on ten points -/

/-- The rules, and no pair has colour 2. -/
def Zul (g : Finset (Fin 10) → Option (Fin 3)) : Prop :=
  Regeln17 g ∧ ∀ X, X.card = 2 → g X ≠ some 2

/-- The rules pass to subsets and renamed colours. -/
theorem _root_.Kern.Regeln17.umbenannt {m n : ℕ} {f : Finset (Fin n) → Option (Fin 3)}
    (R : Regeln17 f) (e : Fin m ↪ Fin n) (σ : Equiv.Perm (Fin 3)) :
    Regeln17 fun z : Finset (Fin m) => (f (z.map e)).map σ := by
  have key (X t) : (f X).map σ = some t ↔ f X = some (σ.symm t) := by
    rw [Option.map_eq_some_iff]
    constructor
    · rintro ⟨a, h, rfl⟩; rw [h, σ.symm_apply_apply]
    · exact fun h => ⟨_, h, σ.apply_symm_apply t⟩
  have heb {t X} (h : Gesperrt246 (fun z : Finset (Fin m) => (f (z.map e)).map σ) t X) :
      Gesperrt246 f (σ.symm t) (X.map e) := by
    obtain ⟨F, six, hF, anti⟩ := h
    refine ⟨F.image (·.map e), by rw [card_image_of_injective _ (map_injective e), six], ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      obtain ⟨a, b, c⟩ := hF y hy
      exact ⟨(key _ _).mp a, map_ssubset_map.mpr b, by rwa [card_map]⟩
    · intro x hx y hy ne sub
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
      exact anti a ha b hb (fun e' => ne (by rw [e'])) (map_subset_map.mp sub)
  refine ⟨fun X two => ?_, fun X four t all => ?_, fun X six s t ne a b => ?_, fun X nine => ?_⟩
  · obtain ⟨t, h⟩ := R.paare (X.map e) (by rwa [card_map])
    exact ⟨σ t, (key _ _).mpr (by rwa [σ.symm_apply_apply])⟩
  · obtain ⟨s, ne, h⟩ := R.vierer (X.map e) (by rwa [card_map]) (σ.symm t) fun Q QX two => by
      obtain ⟨P, PX, rfl⟩ := subset_map_iff.mp QX
      exact (key _ _).mp (all P PX (by rwa [card_map] at two))
    exact ⟨σ s, fun h => ne (by rw [← h, σ.symm_apply_apply]),
      (key _ _).mpr (by rwa [σ.symm_apply_apply])⟩
  · obtain ⟨r, rs, rt, h⟩ := R.sechser (X.map e) (by rwa [card_map]) _ _
      (fun h => ne (σ.symm.injective h)) (heb a) (heb b)
    exact ⟨σ r, fun h => rs (by rw [← h, σ.symm_apply_apply]),
      fun h => rt (by rw [← h, σ.symm_apply_apply]), (key _ _).mpr (by rwa [σ.symm_apply_apply])⟩
  · obtain ⟨t, h⟩ := R.neuner (X.map e) (by rwa [card_map])
    exact ⟨σ t, fun g => h (by simpa using heb g)⟩

variable {g : Finset (Fin 10) → Option (Fin 3)}

/-- The set `m` has colour `r` and size two or four, a four-set with six pairs of another colour. -/
def Treffer (g : Finset (Fin 10) → Option (Fin 3)) (r : Fin 3) (m : ℕ) : Prop :=
  m < 1024 ∧ g (menge m) = some r ∧ ((menge m).card = 2 ∨ (menge m).card = 4 ∧
    ∃ x, x ≠ r ∧ ∀ Q ⊆ menge m, Q.card = 2 → g Q = some x)

/-- All bits of `h` are hits of colour `r`. -/
def Gut (g : Finset (Fin 10) → Option (Fin 3)) (r : Fin 3) (h : ℕ) : Prop :=
  ∀ m, h.testBit m = true → Treffer g r m

theorem Gut.zu {r : Fin 3} {h m : ℕ} (G : Gut g r h) (T : Treffer g r m) :
    Gut g r (h ||| 2^m) := by
  intro i hi
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hi
  rcases hi with hi | rfl
  · exact G i hi
  · exact T

theorem Treffer.anti {r : Fin 3} {a b : ℕ} (ha : Treffer g r a) (hb : Treffer g r b)
    (ne : a ≠ b) : ¬ menge a ⊆ menge b := by
  intro sub
  have le := card_le_card sub
  have gl (e : (menge b).card ≤ (menge a).card) : False :=
    ne (menge_inj ha.1 hb.1 (eq_of_subset_of_card_le sub e))
  rcases ha.2.2 with a2 | ⟨a4, _⟩ <;> rcases hb.2.2 with b2 | ⟨b4, x, xr, hx⟩
  · exact gl (by omega)
  · have := hx _ sub a2
    rw [ha.2.1] at this
    exact xr (Option.some.inj this).symm
  · omega
  · exact gl (by omega)

/-- Six incomparable hits block. -/
theorem gesperrt_von {r : Fin 3} {X : Finset (Fin 10)} (S : Finset ℕ) (six : 6 ≤ S.card)
    (h : ∀ m ∈ S, m < 1024 ∧ g (menge m) = some r ∧ menge m ⊂ X ∧
      ((menge m).card = 2 ∨ (menge m).card = 4 ∨ (menge m).card = 6))
    (anti : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ menge a ⊆ menge b) : Gesperrt246 g r X := by
  obtain ⟨F, FS, cF⟩ := exists_subset_card_eq six
  refine ⟨F.image menge, ?_, ?_, ?_⟩
  · rw [card_image_of_injOn, cF]
    intro a ha b hb e
    exact menge_inj (h a (FS ha)).1 (h b (FS hb)).1 e
  · intro x hx
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hx
    exact (h m (FS hm)).2
  · intro x hx y hy ne
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    exact anti a (FS ha) b (FS hb) fun e => ne (by rw [e])

theorem ssub_of {a b : Finset (Fin 10)} (h : a ⊆ b) (lt : a.card < b.card) : a ⊂ b :=
  Finset.ssubset_iff_subset_ne.mpr ⟨h, fun e => by rw [e] at lt; omega⟩

theorem Treffer.klein {r : Fin 3} {m : ℕ} (h : Treffer g r m) : (menge m).card ≤ 4 := by
  rcases h.2.2 with h | ⟨h, _⟩ <;> omega

theorem Treffer.rang {r : Fin 3} {m : ℕ} (h : Treffer g r m) :
    (menge m).card = 2 ∨ (menge m).card = 4 ∨ (menge m).card = 6 :=
  h.2.2.imp id fun h => .inl h.1

theorem mind_gesperrt {r : Fin 3} {h T : ℕ} (G : Gut g r h) (cT : 4 < (menge T).card)
    (m : mind 6 (h &&& teile T) = true) : Gesperrt246 g r (menge T) := by
  obtain ⟨S, six, hS⟩ := mind_wahr m
  have k (i) (hi : i ∈ S) : Treffer g r i ∧ menge i ⊆ menge T := by
    have := hS i hi
    rw [Nat.testBit_and, Bool.and_eq_true, teile_bit] at this
    exact ⟨G i this.1, this.2.2⟩
  refine gesperrt_von S six.ge (fun i hi => ?_) fun a ha b hb => (k a ha).1.anti (k b hb).1
  obtain ⟨t, s⟩ := k i hi
  exact ⟨t.1, t.2.1, ssub_of s (t.klein.trans_lt cT), t.rang⟩

theorem dritte {r s t u : Fin 3} (st : s ≠ t) (sr : s ≠ r) (tr : t ≠ r) (us : u ≠ s) (ut : u ≠ t) :
    u = r := by omega

theorem gruppe_succ (hs ht W c y x : ℕ) : gruppe hs ht W (c+1) y x =
    hol sechserT (Nat.mod y 256) fun T U =>
      @Bool.rec (fun _ => Bool) false (@Bool.rec (fun _ => Bool) false (@Bool.rec (fun _ => Bool)
        false (mit (Nat.div y 256) fun y => mit (Nat.lor (Nat.xor x (Nat.land x U)) (Nat.pow 2 T))
          fun x => gruppe hs ht W c y x) (mind 6 (Nat.land ht U))) (mind 6 (Nat.land hs U)))
        (bit W T) := rfl

/-- Reading of `gruppe`: the bits of `x` are incomparable hits, six-sets included. -/
theorem gruppe_wahr (Z : Zul g) {r s t : Fin 3} (st : s ≠ t) (sr : s ≠ r) (tr : t ≠ r) {hs ht W : ℕ}
    (Gs : Gut g s hs) (Gt : Gut g t ht) (nine : (menge W).card = 9) {c : ℕ} : ∀ {y x : ℕ},
    (∀ m, x.testBit m = true → m < 1024 ∧ g (menge m) = some r ∧ menge m ⊆ menge W ∧
      ((menge m).card = 2 ∨ (menge m).card = 4 ∨ (menge m).card = 6)) →
    (∀ a b, x.testBit a = true → x.testBit b = true → a ≠ b → ¬ menge a ⊆ menge b) →
    gruppe hs ht (teile W) c y x = true → Gesperrt246 g r (menge W) := by
  induction c with
  | zero =>
    intro y x hx anti h
    obtain ⟨S, six, hS⟩ := mind_wahr (k := 6) (x := x) h
    refine gesperrt_von S six.ge (fun m hm => ?_) fun a ha b hb => anti a b (hS a ha) (hS b hb)
    obtain ⟨a, b, c, d⟩ := hx m (hS m hm)
    exact ⟨a, b, ssub_of c (by omega), d⟩
  | succ c ih =>
    intro y x hx anti h
    obtain ⟨⟨T, U⟩, hp, e⟩ := hol_eq (β := Bool) sechserT (Nat.mod y 256)
    obtain ⟨lt, c6, hU⟩ := sechser_tab _ hp
    dsimp only at lt c6 hU e
    subst hU
    rw [← card_menge] at c6
    rw [gruppe_succ, e] at h
    simp only [wenn_eq, mit_eq, bit_eq, Bool.cond_false_right, Bool.and_eq_true] at h
    obtain ⟨hW, h1, h2, h⟩ := h
    obtain ⟨u, us, ut, gu⟩ := Z.1.sechser _ c6 s t st (mind_gesperrt Gs (by omega) h1)
      (mind_gesperrt Gt (by omega) h2)
    rw [dritte st sr tr us ut] at gu
    have neu (m) : (Nat.lor (Nat.xor x (Nat.land x (teile T))) (Nat.pow 2 T)).testBit m = true ↔
        (x.testBit m = true ∧ (m < 1024 → ¬ menge m ⊆ menge T)) ∨ m = T := by
      change ((x ^^^ (x &&& teile T)) ||| 2^T).testBit m = true ↔ _
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq,
        Nat.testBit_xor, Nat.testBit_and, eq_comm (a := T)]
      refine or_congr ?_ Iff.rfl
      have := teile_bit (T := T) (m := m)
      cases x.testBit m <;> cases h : (teile T).testBit m <;> simp_all
    refine ih ?_ ?_ h
    · intro m hm
      rcases (neu m).mp hm with ⟨hm, _⟩ | rfl
      · exact hx m hm
      · exact ⟨lt, gu, (teile_bit.mp hW).2, .inr (.inr c6)⟩
    · intro a b ha hb ne sub
      rcases (neu a).mp ha with ⟨a1, na⟩ | rfl <;> rcases (neu b).mp hb with ⟨b1, nb⟩ | rfl
      · exact anti a b a1 b1 ne sub
      · exact na (hx a a1).1 sub
      · obtain ⟨b1, _, _, b4⟩ := hx b b1
        exact ne (menge_inj lt b1 (eq_of_subset_of_card_le sub (by omega)))
      · exact ne rfl

theorem gruppe_start (Z : Zul g) {r s t : Fin 3} (st : s ≠ t) (sr : s ≠ r) (tr : t ≠ r)
    {hr hs ht W : ℕ} (Gr : Gut g r hr) (Gs : Gut g s hs) (Gt : Gut g t ht)
    (nine : (menge W).card = 9) {c y : ℕ}
    (h : gruppe hs ht (teile W) c y (Nat.land hr (teile W)) = true) :
    Gesperrt246 g r (menge W) := by
  have k (m) (hm : (hr &&& teile W).testBit m = true) : Treffer g r m ∧ menge m ⊆ menge W := by
    rw [Nat.testBit_and, Bool.and_eq_true, teile_bit] at hm
    exact ⟨Gr m hm.1, hm.2.2⟩
  exact gruppe_wahr Z st sr tr Gs Gt nine
    (fun m hm => ⟨(k m hm).1.1, (k m hm).1.2.1, (k m hm).2, (k m hm).1.rang⟩)
    (fun a b ha hb => (k a ha).1.anti (k b hb).1) h

/-- A leaf contradicts the rule for nine-sets. -/
theorem blatt_wahr (Z : Zul g) {W h0 h1 h2 y : ℕ} (G0 : Gut g 0 h0) (G1 : Gut g 1 h1)
    (G2 : Gut g 2 h2) (nine : (menge W).card = 9) (h : blatt (teile W) h0 h1 h2 y ≠ 0) : False := by
  simp only [blatt, wenn_eq, mit_eq] at h
  cases a : gruppe h1 h2 (teile W) (Nat.mod y 8) (Nat.div y 8) (Nat.land h0 (teile W)) with
  | false => rw [a] at h; exact h rfl
  | true =>
    rw [a] at h
    cases b : gruppe h0 h2 (teile W) (Nat.mod (rest y) 8) (Nat.div (rest y) 8)
        (Nat.land h1 (teile W)) with
    | false => rw [b] at h; exact h rfl
    | true =>
      rw [b] at h
      cases c : gruppe h0 h1 (teile W) (Nat.mod (rest (rest y)) 8) (Nat.div (rest (rest y)) 8)
          (Nat.land h2 (teile W)) with
      | false => rw [c] at h; exact h rfl
      | true =>
        obtain ⟨t, ht⟩ := Z.1.neuner _ nine
        refine ht ?_
        match t with
        | 0 => exact gruppe_start Z (by decide) (by decide) (by decide) G0 G1 G2 nine a
        | 1 => exact gruppe_start Z (by decide) (by decide) (by decide) G1 G0 G2 nine b
        | 2 => exact gruppe_start Z (by decide) (by decide) (by decide) G2 G0 G1 nine c

/-! ### The counting leaf -/

theorem menge_surj (Q : Finset (Fin 10)) : ∃ q < 1024, menge q = Q := by
  have inj : Function.Injective fun m : Fin 1024 => menge m := fun a b e =>
    Fin.ext (menge_inj a.2 b.2 e)
  obtain ⟨q, h⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inj, by simp [Fintype.card_finset]⟩).2 Q
  exact ⟨q, q.2, h⟩

theorem mono_wahr {x : Fin 3} {h m : ℕ} (G : Gut g x h) (e : mono h (teile m &&& zweier) = true)
    (Q : Finset (Fin 10)) (Qm : Q ⊆ menge m) (two : Q.card = 2) : g Q = some x := by
  obtain ⟨q, lt, rfl⟩ := menge_surj Q
  have e : h &&& (teile m &&& zweier) = teile m &&& zweier := Nat.eq_of_beq_eq_true e
  have b : (teile m &&& zweier).testBit q = true := by
    rw [Nat.testBit_and, teile_bit.mpr ⟨lt, Qm⟩, zweier_bit q lt, ← card_menge, two]; rfl
  rw [← e, Nat.testBit_and, Bool.and_eq_true] at b
  exact (G q b.1).2.1

theorem quads_wahr {h : ℕ} (t : Tab) {a m : ℕ} (b : (quads h t a).testBit m = true) :
    a.testBit m = true ∨ ∃ p ∈ t.liste, p.1 = m ∧ mono h p.2 = true := by
  induction t generalizing a with
  | b n P =>
    change (@Bool.rec (fun _ => ℕ) a (Nat.lor a (Nat.pow 2 n)) (mono h P)).testBit m = true at b
    cases c : mono h P with
    | false => rw [c] at b; exact .inl b
    | true =>
      rw [c] at b
      change (a ||| 2^n).testBit m = true at b
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at b
      exact b.imp id fun e => ⟨(n, P), by simp [Tab.liste], e, c⟩
  | k l r il ir =>
    change (mit (quads h l a) (quads h r)).testBit m = true at b
    rw [mit_eq] at b
    rcases ir b with b | ⟨p, hp, q⟩
    · exact (il b).imp id fun ⟨p, hp, q⟩ => ⟨p, List.mem_append_left _ hp, q⟩
    · exact .inr ⟨p, List.mem_append_right _ hp, q⟩

theorem summe_eq (hx hs L W e c : ℕ) (t : Tab) (a : ℕ) : summe hx hs L W e c t a =
    a + (t.liste.map fun p => gewicht hx hs L W e c p.1 p.2).sum := by
  induction t generalizing a with
  | b T U => simp only [Tab.liste, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; rfl
  | k l r il ir =>
    change mit (summe hx hs L W e c l a) (summe hx hs L W e c r) = _
    rw [mit_eq, ir, il, Tab.liste, List.map_append, List.sum_append, add_assoc]

theorem gewicht_le (hx hs L W e c T U : ℕ) : gewicht hx hs L W e c T U ≤ c := by
  simp only [gewicht, wenn_eq, mit_eq]
  cases bit W T <;> cases mind 6 (Nat.land hx U) <;> cases mind 6 (Nat.land hs U) <;>
    cases Nat.ble (Nat.sub (pop 16 (Nat.land L U)) 5) e <;>
    cases h : Nat.ble (Nat.sub (pop 16 (Nat.land L U)) 5) c <;>
    simp only [Bool.cond_true, Bool.cond_false, le_refl, Nat.zero_le]
  exact Nat.le_of_ble_eq_true h

/-- All six-sets. -/
def sechs : Finset ℕ := (sechserT.liste.map Prod.fst).toFinset

theorem mem_sechs {T : ℕ} (h : T ∈ sechs) : T < 1024 ∧ (menge T).card = 6 := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  rw [card_menge]
  exact ⟨(sechser_tab p hp).1, (sechser_tab p hp).2.1⟩

theorem summe_sechs (hx hs L W e c : ℕ) : summe hx hs L W e c sechserT 0 =
    ∑ T ∈ sechs, gewicht hx hs L W e c T (teile T) := by
  rw [summe_eq, zero_add, sechs, List.sum_toFinset _ sechser_nodup, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  exact congrArg (gewicht hx hs L W e c p.1) (sechser_tab p hp).2.2

/-- At most ten six-sets lie between a four-set and a nine-set. -/
theorem zehn_dazwischen {m W : ℕ} (four : (menge m).card = 4) (nine : (menge W).card = 9)
    (mW : menge m ⊆ menge W) :
    (sechs.filter fun T => menge T ⊆ menge W ∧ menge m ⊆ menge T).card ≤ 10 := by
  have : (powersetCard 2 (menge W \ menge m)).card = 10 := by
    rw [card_powersetCard, card_sdiff_of_subset mW, four, nine]; rfl
  refine (card_le_card_of_injOn (fun T => menge T \ menge m) (fun T hT => ?_)
    fun T hT V hV e => ?_).trans this.le
  · obtain ⟨h, TW, mT⟩ := mem_filter.mp (mem_coe.mp hT)
    refine mem_coe.mpr (mem_powersetCard.mpr ⟨sdiff_subset_sdiff TW (Subset.refl _), ?_⟩)
    rw [card_sdiff_of_subset mT, four, (mem_sechs h).2]
  · obtain ⟨h, _, mT⟩ := mem_filter.mp (mem_coe.mp hT)
    obtain ⟨h', _, mV⟩ := mem_filter.mp (mem_coe.mp hV)
    refine menge_inj (mem_sechs h).1 (mem_sechs h').1 ?_
    rw [← sdiff_union_of_subset mT, ← sdiff_union_of_subset mV]
    exact congrArg (· ∪ menge m) e

/-- **Counting.**  Suppose `r` is not blocked below `W`.  Then at most five six-sets have colour
`r`, and with the known hits `hr` at most `e` further four-sets do.  Every other six-set contains
as many of these as its surplus over five, and every four-set lies in at most ten six-sets. -/
theorem zaehl_wahr (Z : Zul g) {x s r : Fin 3} (xs : x ≠ s) (xr : x ≠ r) (sr : s ≠ r)
    {hx hs hr W c : ℕ} (Gx : Gut g x hx) (Gs : Gut g s hs) (Gr : Gut g r hr)
    (nine : (menge W).card = 9) (h : zaehl hx hs hr (teile W) c = true) :
    Gesperrt246 g r (menge W) := by
  by_contra nb
  simp only [zaehl, wenn_eq, mit_eq] at h
  cases k6 : mind 6 (Nat.land hr (teile W)) with
  | true => exact nb (mind_gesperrt Gr (by omega) k6)
  | false =>
  rw [k6, Bool.cond_false] at h
  set Q := quads hx viererT 0 with hQ
  set L := Nat.lor (Nat.land hs zweier) (Nat.xor Q (Nat.land Q hr)) with hL
  obtain ⟨K, cK, hK⟩ := pop_wahr 6 (Nat.land hr (teile W))
  set e := Nat.sub 5 (pop 6 (Nat.land hr (teile W))) with he
  have h : 10 * e + 5 * c < summe hx hs L (teile W) e c sechserT 0 := by
    simpa [Nat.blt_eq] using h
  -- four-sets with six pairs of colour `x`
  have quad (m) (hm : Q.testBit m = true) : m < 1024 ∧ (menge m).card = 4 ∧
      ∀ P ⊆ menge m, P.card = 2 → g P = some x := by
    rcases quads_wahr _ hm with b | ⟨⟨m', P⟩, hp, rfl, mo⟩
    · simp at b
    · obtain ⟨lt, c4, e⟩ := vierer_tab _ hp
      dsimp only at lt c4 e mo ⊢
      rw [e] at mo
      exact ⟨lt, by rw [card_menge, c4], mono_wahr Gx mo⟩
  have quadT (m) (hm : Q.testBit m = true) (u) (xu : x ≠ u) (gu : g (menge m) = some u) :
      Treffer g u m := ⟨(quad m hm).1, gu, .inr ⟨(quad m hm).2.1, x, xu, (quad m hm).2.2⟩⟩
  set M := (range 1024).filter fun m => Q.testBit m = true ∧ hr.testBit m = false ∧
    g (menge m) = some r ∧ menge m ⊆ menge W with hM
  have memM {m} (hm : m ∈ M) : Treffer g r m ∧ hr.testBit m = false ∧ menge m ⊆ menge W := by
    obtain ⟨_, a, b, c, d⟩ := mem_filter.mp hm
    exact ⟨quadT m a r xr c, b, d⟩
  have memK {m} (hm : m ∈ K) : Treffer g r m ∧ hr.testBit m = true ∧ menge m ⊆ menge W := by
    have := hK m hm
    change (hr &&& teile W).testBit m = true at this
    rw [Nat.testBit_and, Bool.and_eq_true, teile_bit] at this
    exact ⟨Gr m this.1, this.1, this.2.2⟩
  have KM : K.card + M.card ≤ 5 := by
    rw [← card_union_of_disjoint (disjoint_left.mpr fun m a b => by
      have := (memK a).2.1; rw [(memM b).2.1] at this; cases this)]
    by_contra big
    have t {m} (hm : m ∈ K ∪ M) : Treffer g r m ∧ menge m ⊆ menge W :=
      (mem_union.mp hm).elim (fun h => ⟨(memK h).1, (memK h).2.2⟩) fun h => ⟨(memM h).1, (memM h).2.2⟩
    exact nb (gesperrt_von (K ∪ M) (by omega) (fun m hm => ⟨(t hm).1.1, (t hm).1.2.1,
      ssub_of (t hm).2 (by have := (t hm).1.klein; omega), (t hm).1.rang⟩)
      fun a ha b hb => (t ha).1.anti (t hb).1)
  have Me : M.card ≤ e := by change M.card ≤ 5 - pop 6 _; omega
  set F := sechs.filter fun T => g (menge T) = some r ∧ menge T ⊆ menge W with hF
  have F5 : F.card ≤ 5 := by
    by_contra big
    refine nb (gesperrt_von F (by omega) (fun T hT => ?_) fun T hT V hV ne sub => ?_)
    · obtain ⟨a, b, d⟩ := mem_filter.mp hT
      obtain ⟨lt, c6⟩ := mem_sechs a
      exact ⟨lt, b, ssub_of d (by omega), .inr (.inr c6)⟩
    · obtain ⟨lt, c6⟩ := mem_sechs (mem_filter.mp hT).1
      obtain ⟨lt', c6'⟩ := mem_sechs (mem_filter.mp hV).1
      exact ne (menge_inj lt lt' (eq_of_subset_of_card_le sub (by omega)))
  have key (T) (hT : T ∈ sechs) : gewicht hx hs L (teile W) e c T (teile T) ≤
      (if g (menge T) = some r ∧ menge T ⊆ menge W then c else 0) +
      (M.filter fun m => menge T ⊆ menge W ∧ menge m ⊆ menge T).card := by
    obtain ⟨lt, c6⟩ := mem_sechs hT
    have zw := gewicht_le hx hs L (teile W) e c T (teile T)
    simp only [gewicht, wenn_eq, mit_eq, bit_eq] at zw ⊢
    cases hW : (teile W).testBit T with
    | false => exact Nat.zero_le _
    | true =>
    have TW := (teile_bit.mp hW).2
    cases h1 : mind 6 (Nat.land hx (teile T)) with
    | false => exact Nat.zero_le _
    | true =>
    have bx := mind_gesperrt Gx (by omega) h1
    have forced (bs : Gesperrt246 g s (menge T)) : g (menge T) = some r := by
      obtain ⟨u, ux, us, gu⟩ := Z.1.sechser _ c6 x s xs bx bs
      rw [gu, dritte xs xr sr ux us]
    by_cases hF : g (menge T) = some r
    · rw [ite_eq_left ⟨hF, TW⟩]
      rw [hW, h1] at zw
      exact zw.trans (Nat.le_add_right _ _)
    cases h2 : mind 6 (Nat.land hs (teile T)) with
    | true => exact absurd (forced (mind_gesperrt Gs (by omega) h2)) hF
    | false =>
    obtain ⟨S, cS, hS⟩ := pop_wahr 16 (Nat.land L (teile T))
    have art {m} (hm : m ∈ S) : menge m ⊆ menge T ∧ (Treffer g s m ∨ m ∈ M) := by
      have := hS m hm
      change (((hs &&& zweier) ||| (Q ^^^ (Q &&& hr))) &&& teile T).testBit m = true at this
      rw [Nat.testBit_and, Bool.and_eq_true, teile_bit, Nat.testBit_or, Bool.or_eq_true,
        Nat.testBit_and, Bool.and_eq_true, Nat.testBit_xor, Nat.testBit_and] at this
      obtain ⟨a, lt, mT⟩ := this
      refine ⟨mT, ?_⟩
      rcases a with a | a
      · exact .inl (Gs m a.1)
      · have q : Q.testBit m = true := by cases h : Q.testBit m <;> simp_all
        have n : hr.testBit m = false := by cases h : hr.testBit m <;> simp_all
        obtain ⟨_, c4, mo⟩ := quad m q
        obtain ⟨u, ux, gu⟩ := Z.1.vierer _ c4 x mo
        by_cases us : u = s
        · exact .inl (quadT m q s xs (us ▸ gu))
        · rw [show u = r by omega] at gu
          exact .inr (mem_filter.mpr ⟨mem_range.mpr lt, q, n, gu, mT.trans TW⟩)
    have five : (S.filter fun m => m ∉ M).card ≤ 5 := by
      by_contra big
      have t {m} (hm : m ∈ S.filter fun m => m ∉ M) : menge m ⊆ menge T ∧ Treffer g s m := by
        obtain ⟨a, b⟩ := mem_filter.mp hm
        exact ⟨(art a).1, (art a).2.resolve_right b⟩
      exact hF (forced (gesperrt_von _ (by omega) (fun m hm => ⟨(t hm).2.1, (t hm).2.2.1,
        ssub_of (t hm).1 (by have := (t hm).2.klein; omega), (t hm).2.rang⟩)
        fun a ha b hb => (t ha).2.anti (t hb).2))
    have rest : (S.filter fun m => m ∈ M).card ≤
        (M.filter fun m => menge T ⊆ menge W ∧ menge m ⊆ menge T).card :=
      card_le_card fun m hm => by
        obtain ⟨a, b⟩ := mem_filter.mp hm
        exact mem_filter.mpr ⟨b, TW, (art a).1⟩
    have le := card_le_card (filter_subset (fun m => menge T ⊆ menge W ∧ menge m ⊆ menge T) M)
    have tot := card_filter_add_card_filter_not (s := S) fun m => m ∈ M
    have a : Nat.sub (pop 16 (Nat.land L (teile T))) 5 ≤
        (M.filter fun m => menge T ⊆ menge W ∧ menge m ⊆ menge T).card := by
      change pop 16 _ - 5 ≤ _; omega
    rw [Nat.ble_eq_true_of_le (a.trans (le.trans Me))]
    refine le_trans ?_ (Nat.le_add_left _ _)
    simp only [Bool.cond_true, Bool.cond_false]
    cases h3 : Nat.ble (Nat.sub (pop 16 (Nat.land L (teile T))) 5) c with
    | true => exact a
    | false =>
      have : ¬ Nat.sub (pop 16 (Nat.land L (teile T))) 5 ≤ c := fun le => by
        rw [Nat.ble_eq_true_of_le le] at h3; cases h3
      exact (by omega : c ≤ Nat.sub (pop 16 (Nat.land L (teile T))) 5).trans a
  have doppelt : ∑ T ∈ sechs, (M.filter fun m => menge T ⊆ menge W ∧ menge m ⊆ menge T).card ≤
      10 * M.card := by
    simp only [card_filter]
    rw [sum_comm, mul_comm, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun m hm => ?_
    rw [← card_filter]
    obtain ⟨_, q, _, _, mW⟩ := mem_filter.mp hm
    exact zehn_dazwischen (quad m q).2.1 nine mW
  have := sum_le_sum key
  rw [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, ← summe_sechs] at this
  have f5 : F.card * c ≤ 5 * c := Nat.mul_le_mul_right _ F5
  change _ ≤ F.card * c + _ at this
  omega

theorem zblatt_wahr (Z : Zul g) {x y : Fin 3} (xy : x ≠ y) (x2 : x ≠ 2) (y2 : y ≠ 2)
    {hx hy hz W c : ℕ} (Gx : Gut g x hx) (Gy : Gut g y hy) (Gz : Gut g 2 hz)
    (nine : (menge W).card = 9) (h : zblatt hx hy hz (teile W) c = true) : False := by
  simp only [zblatt, wenn_eq, Bool.cond_false_right, Bool.and_eq_true] at h
  obtain ⟨a, b, d⟩ := h
  obtain ⟨t, ht⟩ := Z.1.neuner _ nine
  refine ht ?_
  by_cases tx : t = x
  · subst tx; exact mind_gesperrt Gx (by omega) a
  by_cases ty : t = y
  · subst ty; exact zaehl_wahr Z x2 xy (Ne.symm y2) Gx Gz Gy nine d
  rw [show t = 2 by omega]
  exact zaehl_wahr Z xy x2 y2 Gx Gy Gz nine b

/-! ### Patterns -/

/-- Colour 1 for `true`, colour 0 for `false`. -/
def farbe (b : Bool) : Fin 3 := bif b then 1 else 0

/-- The pairs of the list have the colours it names. -/
def Vor (g : Finset (Fin 10) → Option (Fin 3)) (l : List (Bool × ℕ × ℕ)) : Prop :=
  ∀ p ∈ l, g (menge (paar p.2.1 p.2.2)) = some (farbe p.1)

theorem menge_paar : ∀ i j : Fin 10, menge (paar i j) = {i, j} := by decide +kernel

theorem paar_lt : ∀ i < 10, ∀ j < 10, paar i j < 1024 := by decide +kernel

theorem card_paar {i j : ℕ} (hi : i < 10) (hj : j < 10) (ne : i ≠ j) :
    (menge (paar i j)).card = 2 := by
  rw [menge_paar ⟨i, hi⟩ ⟨j, hj⟩, card_pair fun e => ne (congrArg Fin.val e)]

theorem kanten_mem {n b : ℕ} {l : List (ℕ × ℕ)} {p : Bool × ℕ × ℕ} (h : p ∈ kanten n b l) :
    p.2 ∈ l := by
  induction l generalizing n b with
  | nil => cases n <;> cases h
  | cons q l ih =>
    cases n with
    | zero => cases h
    | succ n =>
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)

theorem muster_mem {c : ℕ} {p : Bool × ℕ × ℕ} (h : p ∈ muster c) : p.2.1 < p.2.2 ∧ p.2.2 < 10 :=
  (by decide : ∀ q ∈ paarL, q.1 < q.2 ∧ q.2 < 10) _ (kanten_mem h)

theorem anfang_gut {c : ℕ} (V : Vor g (muster c)) (a : Bool) :
    Gut g (farbe a) (anfang a (muster c)) := by
  have key (l : List (Bool × ℕ × ℕ)) (hl : ∀ p ∈ l, p ∈ muster c) :
      Gut g (farbe a) (anfang a l) := by
    induction l with
    | nil => intro m hm; simp [anfang] at hm
    | cons p l ih =>
      have ih := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
      obtain ⟨b, i, j⟩ := p
      have hp := hl _ List.mem_cons_self
      obtain ⟨ij, hj⟩ := muster_mem hp
      dsimp only at ij hj
      have T (e : b = a) : Treffer g (farbe a) (paar i j) :=
        ⟨paar_lt i (by omega) j hj, e ▸ V _ hp, .inl (card_paar (by omega) hj (by omega))⟩
      cases a <;> cases b
      · exact ih.zu (T rfl)
      · exact ih
      · exact ih
      · exact ih.zu (T rfl)
  exact key _ fun _ h => h

/-- `q` as an embedding. -/
theorem umb_wahr {q : ℕ} (h : umb q = true) :
    ∃ e : Fin 10 ↪ Fin 10, ∀ i, ((e i : Fin 10) : ℕ) = stelle q i := by
  have h : (((2^stelle q 0 ||| 2^stelle q 1) ||| (2^stelle q 2 ||| 2^stelle q 3)) |||
      ((2^stelle q 4 ||| 2^stelle q 5) ||| (2^stelle q 6 ||| 2^stelle q 7))) |||
      (2^stelle q 8 ||| 2^stelle q 9) = 1023 := Nat.eq_of_beq_eq_true h
  have key (a : ℕ) (ha : a < 10) : ∃ i : Fin 10, stelle q i = a := by
    have t := congrArg (·.testBit a) h
    have r : (1023 : ℕ).testBit a = true := (by decide : ∀ a < 10, (1023 : ℕ).testBit a = true) a ha
    simp only [Nat.testBit_or, Nat.testBit_two_pow, r, Bool.or_eq_true, decide_eq_true_eq] at t
    rcases t with (((t | t) | (t | t)) | ((t | t) | (t | t))) | (t | t)
    exacts [⟨0, t⟩, ⟨1, t⟩, ⟨2, t⟩, ⟨3, t⟩, ⟨4, t⟩, ⟨5, t⟩, ⟨6, t⟩, ⟨7, t⟩, ⟨8, t⟩, ⟨9, t⟩]
  choose i hi using fun a : Fin 10 => key a a.2
  have inj : Function.Injective i := fun a b e => Fin.ext (by rw [← hi a, ← hi b, e])
  have sur := Finite.injective_iff_surjective.mp inj
  have lt (k : Fin 10) : stelle q k < 10 := by
    obtain ⟨a, rfl⟩ := sur k; rw [hi]; exact a.2
  refine ⟨⟨fun k => ⟨stelle q k, lt k⟩, fun k l e => ?_⟩, fun _ => rfl⟩
  obtain ⟨a, rfl⟩ := sur k
  obtain ⟨b, rfl⟩ := sur l
  have := congrArg Fin.val e
  dsimp only at this
  rw [hi, hi] at this
  rw [Fin.ext this]

theorem liegt_wahr {q h0 h1 : ℕ} {l : List (Bool × ℕ × ℕ)} (h : liegt q h0 h1 l = true) :
    ∀ p ∈ l, (bif p.1 then h1 else h0).testBit (paar (stelle q p.2.1) (stelle q p.2.2)) = true := by
  induction l with
  | nil => intro p hp; cases hp
  | cons p l ih =>
    change (@Bool.rec (fun _ => Bool) false (liegt q h0 h1 l) (bit (@Bool.rec (fun _ => ℕ) h0 h1 p.1)
      (paar (stelle q p.2.1) (stelle q p.2.2)))) = true at h
    rw [wenn_eq, wenn_eq, bit_eq, Bool.cond_false_right, Bool.and_eq_true] at h
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact h.1
    · exact ih h.2 r hr

/-- Code of pattern `j`. -/
noncomputable def code (C : Tab) (j : ℕ) : ℕ := hol C j fun c _ => c

theorem hol_code {β : Type} (C : Tab) (j : ℕ) (f : ℕ → β) : hol C j (fun c _ => f c) = f (code C j) := by
  induction C generalizing j with
  | b m U => rfl
  | k l r il ir =>
    have e {γ : Type} (f : ℕ → ℕ → γ) : hol (.k l r) j f = @Nat.rec (fun _ => γ)
      (hol l (Nat.div j 2) f) (fun _ _ => hol r (Nat.div j 2) f) (Nat.mod j 2) := rfl
    unfold code
    rw [e, e]
    cases Nat.mod j 2 with
    | zero => exact il _
    | succ a => exact ir _

/-- Pattern `j` does not occur. -/
def Aus (C : Tab) (j : ℕ) : Prop :=
  ∀ g : Finset (Fin 10) → Option (Fin 3), Zul g → ¬ Vor g (muster (code C j))

/-- An earlier pattern, renamed and perhaps with the colours 0 and 1 exchanged. -/
theorem zitat_wahr {C : Tab} {n f j q h0 h1 : ℕ} (A : ∀ j < n, Aus C j) (Z : Zul g)
    (G0 : Gut g 0 h0) (G1 : Gut g 1 h1) (h : zitat C n f j q h0 h1 = true) : False := by
  unfold zitat at h
  rw [hol_code C j fun c => _] at h
  simp only [wenn_eq, Bool.cond_false_right, Bool.and_eq_true] at h
  obtain ⟨jn, u, h⟩ := h
  obtain ⟨e, he⟩ := umb_wahr u
  have key (σ : Equiv.Perm (Fin 3)) (σ2 : σ 2 = 2) (k0 k1 : ℕ)
      (H0 : ∀ m, k0.testBit m = true → (g (menge m)).map σ = some 0)
      (H1 : ∀ m, k1.testBit m = true → (g (menge m)).map σ = some 1)
      (l : liegt q k0 k1 (muster (code C j)) = true) : False := by
    refine A j (by simpa [Nat.blt_eq] using jn) (fun z => (g (z.map e)).map σ)
      ⟨Z.1.umbenannt e σ, fun X two h => ?_⟩ fun p hp => ?_
    · obtain ⟨a, ha, h⟩ := Option.map_eq_some_iff.mp h
      exact Z.2 (X.map e) (by rwa [card_map]) (by rw [ha, σ.injective (h.trans σ2.symm)])
    · obtain ⟨ij, hj⟩ := muster_mem hp
      have hi : p.2.1 < 10 := by omega
      have b := liegt_wahr l p hp
      have ma : (menge (paar p.2.1 p.2.2)).map e =
          menge (paar (stelle q p.2.1) (stelle q p.2.2)) := by
        have a := menge_paar ⟨p.2.1, hi⟩ ⟨p.2.2, hj⟩
        have c := menge_paar (e ⟨p.2.1, hi⟩) (e ⟨p.2.2, hj⟩)
        rw [he, he] at c
        dsimp only at a c
        rw [a, c, map_insert, map_singleton]
      dsimp only
      rw [ma]
      cases c : p.1 with
      | false => rw [c] at b; exact H0 _ b
      | true => rw [c] at b; exact H1 _ b
  cases f0 : Nat.beq f 0 with
  | true =>
    rw [f0] at h
    exact key (Equiv.refl _) rfl h0 h1 (fun m hm => by rw [(G0 m hm).2.1]; rfl)
      (fun m hm => by rw [(G1 m hm).2.1]; rfl) h
  | false =>
    rw [f0] at h
    exact key (Equiv.swap 0 1) (by decide) h1 h0 (fun m hm => by rw [(G1 m hm).2.1]; rfl)
      (fun m hm => by rw [(G0 m hm).2.1]; rfl) h

/-! ### The trees -/

theorem lauf_null (C : Tab) (n v d h0 h1 h2 : ℕ) : lauf C n v d 0 h0 h1 h2 = 0 := by
  cases d <;> rfl

theorem schritt_eq (C : Tab) (n v d x h0 h1 h2 : ℕ) :
    lauf C n v (d+1) x h0 h1 h2 = schritt C n v (lauf C n v d) x h0 h1 h2 := rfl

/-- A tree that is read to its end has no colouring. -/
theorem lauf_wahr {C : Tab} {n v : ℕ} (hv : v < 10) (A : ∀ j < n, Aus C j) (Z : Zul g) {d : ℕ} :
    ∀ {x h0 h1 h2 : ℕ}, Gut g 0 h0 → Gut g 1 h1 → Gut g 2 h2 → lauf C n v d x h0 h1 h2 ≠ 0 →
      False := by
  induction d with
  | zero => intro x h0 h1 h2 _ _ _ h; exact h rfl
  | succ d ih =>
    intro x h0 h1 h2 G0 G1 G2 h
    -- both branches of a node
    have zwei {z a0 a1 a2 b0 b1 b2 : ℕ}
        (h : lauf C n v d (lauf C n v d z a0 a1 a2) b0 b1 b2 ≠ 0) :
        lauf C n v d z a0 a1 a2 ≠ 0 := fun e => h (by rw [e, lauf_null])
    -- a four-set with six pairs of colour `a` has one of the two other colours
    have vier {a b : Fin 3} (ab : a ≠ b) (a2 : a ≠ 2) (b2 : b ≠ 2) {k m : ℕ} (G : Gut g a k)
        (lt : m < 1024) (c4 : (menge m).card = 4) (mo : mono k (teile m &&& zweier) = true) :
        Treffer g b m ∨ Treffer g 2 m := by
      have all := mono_wahr G mo
      obtain ⟨s, sa, gs⟩ := Z.1.vierer _ c4 a all
      by_cases sb : s = b
      · exact .inl ⟨lt, sb ▸ gs, .inr ⟨c4, a, ab, all⟩⟩
      · exact .inr ⟨lt, (by omega : s = 2) ▸ gs, .inr ⟨c4, a, a2, all⟩⟩
    rw [schritt_eq] at h
    simp only [schritt, wenn_eq, mit_eq] at h
    cases t4 : Nat.beq (Nat.mod x 8) 4 with
    | true =>
      rw [t4, Bool.cond_true] at h
      obtain ⟨p, hp, e⟩ := hol_eq (β := ℕ) neunerT (Nat.mod (Nat.div x 8) 16)
      obtain ⟨c9, hU⟩ := neuner_tab p hp
      rw [e, hU] at h
      exact blatt_wahr Z G0 G1 G2 (by rw [card_menge, c9]) h
    | false =>
    rw [t4, Bool.cond_false] at h
    cases t1 : Nat.beq (Nat.mod x 8) 1 with
    | true =>
      rw [t1, Bool.cond_true] at h
      cases iv : Nat.blt (Nat.mod (Nat.div x 8) 16) v with
      | false => rw [iv] at h; exact h rfl
      | true =>
        rw [iv, Bool.cond_true] at h
        have iv : Nat.mod (Nat.div x 8) 16 < v := by simpa [Nat.blt_eq] using iv
        have c2 := card_paar (iv.trans hv) hv iv.ne
        have lt := paar_lt _ (iv.trans hv) v hv
        obtain ⟨t, gt⟩ := Z.1.paare _ c2
        match t with
        | 0 => exact ih (G0.zu ⟨lt, gt, .inl c2⟩) G1 G2 (zwei h)
        | 1 => exact ih G0 (G1.zu ⟨lt, gt, .inl c2⟩) G2 h
        | 2 => exact Z.2 _ c2 gt
    | false =>
    rw [t1, Bool.cond_false] at h
    cases t2 : Nat.beq (Nat.mod x 8) 2 with
    | true =>
      rw [t2, Bool.cond_true] at h
      obtain ⟨p, hp, e⟩ := hol_eq (β := ℕ) viererT (Nat.mod (Nat.div x 8) 256)
      obtain ⟨lt, c4, hU⟩ := vierer_tab p hp
      rw [e, hU] at h
      cases mo : mono h0 (teile p.1 &&& zweier) with
      | false => rw [mo] at h; exact h rfl
      | true =>
        rw [mo, Bool.cond_true] at h
        rcases vier (b := 1) (by decide) (by decide) (by decide) G0 lt (by rw [card_menge, c4]) mo
          with T | T
        · exact ih G0 (G1.zu T) G2 (zwei h)
        · exact ih G0 G1 (G2.zu T) h
    | false =>
    rw [t2, Bool.cond_false] at h
    cases t7 : Nat.beq (Nat.mod x 8) 7 with
    | true =>
      rw [t7, Bool.cond_true] at h
      cases zi : zitat C n (Nat.mod (Nat.div x 8) 2) (Nat.mod (Nat.div (Nat.div x 8) 2) 1024)
          (Nat.mod (Nat.div (Nat.div x 8) 2048) (Nat.pow 16 10)) h0 h1 with
      | false => rw [zi] at h; exact h rfl
      | true => exact zitat_wahr A Z G0 G1 zi
    | false =>
    rw [t7, Bool.cond_false] at h
    cases t5 : Nat.beq (Nat.mod x 8) 5 with
    | true =>
      rw [t5, Bool.cond_true] at h
      obtain ⟨p, hp, e⟩ := hol_eq (β := ℕ) neunerT (Nat.mod (Nat.div x 8) 16)
      obtain ⟨c9, hU⟩ := neuner_tab p hp
      rw [e, hU] at h
      cases zb : zblatt h0 h1 h2 (teile p.1) (Nat.mod (Nat.div (Nat.div x 8) 16) 64) with
      | false => rw [zb] at h; exact h rfl
      | true =>
        exact zblatt_wahr Z (by decide) (by decide) (by decide) G0 G1 G2
          (by rw [card_menge, c9]) zb
    | false =>
    rw [t5, Bool.cond_false] at h
    cases t3 : Nat.beq (Nat.mod x 8) 3 with
    | true =>
      rw [t3, Bool.cond_true] at h
      obtain ⟨p, hp, e⟩ := hol_eq (β := ℕ) viererT (Nat.mod (Nat.div x 8) 256)
      obtain ⟨lt, c4, hU⟩ := vierer_tab p hp
      rw [e, hU] at h
      cases mo : mono h1 (teile p.1 &&& zweier) with
      | false => rw [mo] at h; exact h rfl
      | true =>
        rw [mo, Bool.cond_true] at h
        rcases vier (b := 0) (by decide) (by decide) (by decide) G1 lt (by rw [card_menge, c4]) mo
          with T | T
        · exact ih (G0.zu T) G1 G2 (zwei h)
        · exact ih G0 G1 (G2.zu T) h
    | false =>
    rw [t3, Bool.cond_false] at h
    cases t6 : Nat.beq (Nat.mod x 8) 6 with
    | true =>
      rw [t6, Bool.cond_true] at h
      obtain ⟨p, hp, e⟩ := hol_eq (β := ℕ) neunerT (Nat.mod (Nat.div x 8) 16)
      obtain ⟨c9, hU⟩ := neuner_tab p hp
      rw [e, hU] at h
      cases zb : zblatt h1 h0 h2 (teile p.1) (Nat.mod (Nat.div (Nat.div x 8) 16) 64) with
      | false => rw [zb] at h; exact h rfl
      | true =>
        exact zblatt_wahr Z (by decide) (by decide) (by decide) G1 G0 G2
          (by rw [card_menge, c9]) zb
    | false =>
      rw [t6, Bool.cond_false] at h
      exact h rfl

/-- A list of data excludes its patterns. -/
theorem ok_wahr {C : Tab} {n x : ℕ} (A : ∀ j < n, Aus C j) (h : ok C n x = true) : Aus C n := by
  intro g Z V
  unfold ok at h
  rw [hol_code C n fun c => _] at h
  simp only [wenn_eq, mit_eq, Bool.cond_false_right, Bool.and_eq_true] at h
  exact lauf_wahr (h2 := 0) (by simpa [Nat.blt_eq] using h.1) A Z (anfang_gut V false) (anfang_gut V true)
    (fun m hm => by simp at hm) (Nat.pos_iff_ne_zero.mp (by simpa [Nat.blt_eq] using h.2))

theorem folge_wahr {C : Tab} {l : List ℕ} {n : ℕ} (A : ∀ j < n, Aus C j) (h : folge C l n = true) :
    ∀ j < n + l.length, Aus C j := by
  induction l generalizing n with
  | nil => exact A
  | cons x l ih =>
    change (@Bool.rec (fun _ => Bool) false (mit (Nat.succ n) (folge C l)) (ok C n x)) = true at h
    rw [wenn_eq, mit_eq, Bool.cond_false_right, Bool.and_eq_true] at h
    have := ih (n := n+1) (fun j hj => (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (A j) fun e =>
      e ▸ ok_wahr A h.1) h.2
    intro j hj
    exact this j (by rw [List.length_cons] at hj; omega)

theorem kette_wahr {C : Tab} {l : List (List ℕ)} {n : ℕ} (A : ∀ j < n, Aus C j)
    (h : kette C l n) : ∀ j < n + (l.map List.length).sum, Aus C j := by
  induction l generalizing n with
  | nil => exact A
  | cons x l ih =>
    intro j hj
    exact ih (folge_wahr A h.1) h.2 j (by rw [List.map_cons, List.sum_cons] at hj; omega)

/-- The rules on ten points force pairs of colour 2. -/
theorem nicht_zul (g : Finset (Fin 10) → Option (Fin 3)) : ¬ Zul g := fun Z =>
  kette_wahr (n := 0) (by simp) gesamt (letztes codes) (by decide +kernel) g Z (by
    rw [show muster (code codes (letztes codes)) = [] by decide +kernel]
    intro p hp; cases hp)

end Kern.Zehner

namespace Kern
variable {n : ℕ} {f : Finset (Fin n) → Option (Fin 3)}

/-- Under the local rules of `Lokal17` every set of ten points contains pairs of all three
colours. -/
theorem zehn (R : Regeln17 f) {X : Finset (Fin n)} (ten : X.card = 10) (t : Fin 3) :
    ∃ Q ⊆ X, Q.card = 2 ∧ f Q = some t := by
  by_contra no
  push Not at no
  let e : Fin 10 ↪ Fin n := (X.orderEmbOfFin ten).toEmbedding
  refine Zehner.nicht_zul _ ⟨R.umbenannt e (Equiv.swap t 2), fun Q two h => ?_⟩
  obtain ⟨a, ha, h⟩ := Option.map_eq_some_iff.mp h
  have at' : a = t := (Equiv.swap t 2).injective (h.trans (Equiv.swap_apply_left t 2).symm)
  refine no (Q.map e) (fun x hx => ?_) (by rwa [card_map]) (at' ▸ ha)
  obtain ⟨i, _, rfl⟩ := mem_map.mp hx
  exact X.orderEmbOfFin_mem ten i

/-- On every nine-set one of the three colours has at most five pairs. -/
theorem neun_schwach (R : Regeln17 f) {X : Finset (Fin n)} (nine : X.card = 9) :
    ∃ t : Fin 3, ((X.powersetCard 2).filter fun Q => f Q = some t).card ≤ 5 := by
  obtain ⟨t, h⟩ := R.neuner X nine
  refine ⟨t, ?_⟩
  by_contra big
  obtain ⟨F, sub, six⟩ := exists_subset_card_eq (by omega :
    6 ≤ ((X.powersetCard 2).filter fun Q => f Q = some t).card)
  have k {x} (hx : x ∈ F) : x ⊆ X ∧ x.card = 2 ∧ f x = some t := by
    obtain ⟨a, b⟩ := mem_filter.mp (sub hx)
    exact ⟨(mem_powersetCard.mp a).1, (mem_powersetCard.mp a).2, b⟩
  refine h ⟨F, six, fun x hx => ⟨(k hx).2.2, ?_, .inl (k hx).2.1⟩, fun x hx y hy ne le => ?_⟩
  · exact Finset.ssubset_iff_subset_ne.mpr ⟨(k hx).1, fun e => by
      have := (k hx).2.1; rw [e, nine] at this; omega⟩
  · exact ne (eq_of_subset_of_card_le le (by rw [(k hx).2.1, (k hy).2.1]))

end Kern
