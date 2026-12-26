/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.DrittKopf
import SevenColors.DrittWelt

/-! # Soundness of the checker for eleven points

`Elf g` collects what the search uses: the rules of `Lokal17`, the five- and six-point facts for both
minority colours, the nine-set `0..8` without colour 2, the pair `9 10` of colour 2, and the absence
of the exception.  `nicht_elf` (in DrittBaum.lean) says that there is no such colouring. -/

open Finset
namespace Kern.Elfer
open Zehner (Tab mit bit hol mind mono wenn_eq mit_eq bit_eq hol_eq mind_wahr)
open Neuner (anz)

/-! ### Point sets as bit patterns -/

/-- The point set of a bit pattern. -/
def menge (m : ℕ) : Finset (Fin 11) := univ.filter fun i => m.testBit i = true

theorem mem_menge {m : ℕ} {i : Fin 11} : i ∈ menge m ↔ m.testBit i = true := by simp [menge]

theorem menge_inj {a b : ℕ} (ha : a < 2048) (hb : b < 2048) (e : menge a = menge b) : a = b := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < 11
  · have := congrArg ((⟨i, hi⟩ : Fin 11) ∈ ·) e
    simp only [mem_menge, eq_iff_iff] at this
    exact Bool.eq_iff_iff.mpr this
  · have h : 2048 ≤ 2^i := (by norm_num : 2048 = 2^11) ▸ Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (ha.trans_le h), Nat.testBit_lt_two_pow (hb.trans_le h)]

/-- All sets that avoid the point `i`. -/
def frei (i : ℕ) : ℕ := (2^2048 - 1) / (2^2^i + 1)

theorem frei_bit0 : ∀ a < 64, ∀ b < 32,
    (frei 0).testBit (32*a+b) = !(32*a+b).testBit 0 := by decide +kernel
theorem frei_bit1 : ∀ a < 64, ∀ b < 32,
    (frei 1).testBit (32*a+b) = !(32*a+b).testBit 1 := by decide +kernel
theorem frei_bit2 : ∀ a < 64, ∀ b < 32,
    (frei 2).testBit (32*a+b) = !(32*a+b).testBit 2 := by decide +kernel
theorem frei_bit3 : ∀ a < 64, ∀ b < 32,
    (frei 3).testBit (32*a+b) = !(32*a+b).testBit 3 := by decide +kernel
theorem frei_bit4 : ∀ a < 64, ∀ b < 32,
    (frei 4).testBit (32*a+b) = !(32*a+b).testBit 4 := by decide +kernel
theorem frei_bit5 : ∀ a < 64, ∀ b < 32,
    (frei 5).testBit (32*a+b) = !(32*a+b).testBit 5 := by decide +kernel
theorem frei_bit6 : ∀ a < 64, ∀ b < 32,
    (frei 6).testBit (32*a+b) = !(32*a+b).testBit 6 := by decide +kernel
theorem frei_bit7 : ∀ a < 64, ∀ b < 32,
    (frei 7).testBit (32*a+b) = !(32*a+b).testBit 7 := by decide +kernel
theorem frei_bit8 : ∀ a < 64, ∀ b < 32,
    (frei 8).testBit (32*a+b) = !(32*a+b).testBit 8 := by decide +kernel
theorem frei_bit9 : ∀ a < 64, ∀ b < 32,
    (frei 9).testBit (32*a+b) = !(32*a+b).testBit 9 := by decide +kernel
theorem frei_bit10 : ∀ a < 64, ∀ b < 32,
    (frei 10).testBit (32*a+b) = !(32*a+b).testBit 10 := by decide +kernel

theorem zerlegt {P : ℕ → Prop} (h : ∀ a < 64, ∀ b < 32, P (32*a+b)) : ∀ m < 2048, P m := by
  intro m hm
  have := h (m/32) (by omega) (m%32) (by omega)
  rwa [Nat.div_add_mod] at this

theorem frei_bit : ∀ i < 11, ∀ m < 2048, (frei i).testBit m = !m.testBit i := by
  intro i hi
  interval_cases i
  exacts [zerlegt frei_bit0, zerlegt frei_bit1, zerlegt frei_bit2, zerlegt frei_bit3, zerlegt frei_bit4, zerlegt frei_bit5,
    zerlegt frei_bit6, zerlegt frei_bit7, zerlegt frei_bit8, zerlegt frei_bit9, zerlegt frei_bit10]

/-- All sets. -/
def alles : ℕ := 2^2048 - 1

theorem alles_bit (m : ℕ) : alles.testBit m = decide (m < 2048) := by
  obtain ⟨n, hn, e⟩ : ∃ n, n = 2048 ∧ alles = 2^n - 1 := ⟨_, rfl, by rw [alles]⟩
  rw [e, Nat.testBit_two_pow_sub_one, hn]

/-- All subsets of `T`. -/
def teile (T : ℕ) : ℕ :=
  (List.range 11).foldr (fun i a => bif T.testBit i then a else a &&& frei i) alles

theorem teile_bit {T m : ℕ} : (teile T).testBit m = true ↔ m < 2048 ∧ menge m ⊆ menge T := by
  have key (l : List ℕ) (hl : ∀ i ∈ l, i < 11) : (l.foldr (fun i a =>
      bif T.testBit i then a else a &&& frei i) alles).testBit m = true ↔
      m < 2048 ∧ ∀ i ∈ l, m.testBit i = true → T.testBit i = true := by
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
def anzahl (m : ℕ) : ℕ := (List.range 11).foldr (fun i s => (m.testBit i).toNat + s) 0

theorem card_menge (m : ℕ) : (menge m).card = anzahl m := by
  have e (b : Bool) : (if b = true then 1 else 0) = b.toNat := by cases b <;> rfl
  rw [menge, card_filter]
  simp only [Fin.sum_univ_succ, e]
  rfl

theorem paar_tab : ∀ p ∈ paarT.liste, p.1 < 2048 ∧ anzahl p.1 = 2 ∧ p.2 = 2^p.1 := by
  decide +kernel

theorem vierer_tab : ∀ p ∈ viererT.liste,
    p.1 < 2048 ∧ anzahl p.1 = 4 ∧ p.2 = teile p.1 &&& zweier := by decide +kernel

theorem fuenfer_tab : ∀ p ∈ fuenferT.liste, anzahl p.1 = 5 ∧ p.2 = teile p.1 &&& zweier := by
  decide +kernel

theorem sechser_tab : ∀ p ∈ sechserT.liste, p.1 < 2048 ∧ anzahl p.1 = 6 ∧ p.2 = teile p.1 := by
  decide +kernel

theorem neuner_tab : ∀ p ∈ neunerT.liste, anzahl p.1 = 9 ∧ p.2 = teile p.1 := by decide +kernel

theorem zweier_bit0 : ∀ a < 64, ∀ b < 32,
    zweier.testBit (32*a+b) = decide (anzahl (32*a+b) = 2) := by decide +kernel

theorem zweier_bit : ∀ m < 2048, zweier.testBit m = decide (anzahl m = 2) := zerlegt zweier_bit0

theorem menge_surj (Q : Finset (Fin 11)) : ∃ q < 2048, menge q = Q := by
  have inj : Function.Injective fun m : Fin 2048 => menge m := fun a b e =>
    Fin.ext (menge_inj a.2 b.2 e)
  obtain ⟨q, h⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inj, by simp [Fintype.card_finset]⟩).2 Q
  exact ⟨q, q.2, h⟩

theorem menge_paar : ∀ i j : Fin 11, menge (paar i j) = {i, j} := by decide +kernel

theorem paar_lt : ∀ i < 11, ∀ j < 11, paar i j < 2048 := by decide +kernel

theorem bit_oder {h m i : ℕ} (b : (h ||| 2^m).testBit i = true) : h.testBit i = true ∨ i = m := by
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at b
  exact b.imp id Eq.symm

/-! ### The colouring and the state -/

/-- What the search uses. -/
structure Elf (g : Finset (Fin 11) → Option (Fin 3)) : Prop where
  R : Regeln17 g
  neun : ∀ X, X.card = 9 → Gesperrt246 g 1 X → Gesperrt246 g 2 X → False
  fuenf : ∀ t, t ≠ 0 → ∀ X, X.card = 5 → anz g X t ≤ 5
  sechs : ∀ s t, s ≠ 0 → t ≠ 0 → s ≠ t → ∀ X, X.card = 6 → 6 ≤ anz g X s → anz g X t ≤ 3
  innen : ∀ X, X.card = 2 → (∀ i ∈ X, i.val < 9) → g X ≠ some 2
  aussen : g {9, 10} = some 2
  leer : ∀ u : Fin 11, 9 ≤ u.val → ∃ i : Fin 11, i.val < 9 ∧ g {i, u} = some 2
  ausn : ∀ u w s z l k : Fin 11, 9 ≤ u.val → 9 ≤ w.val → u ≠ w → s.val < 9 → z.val < 9 →
    l.val < 9 → k.val < 9 → k ≠ l → l ≠ s → k ≠ s → g {s, u} = some 2 →
    (∀ i : Fin 11, i.val < 9 → i ≠ s → g {i, u} ≠ some 2) → g {l, s} = some 1 →
    (∀ i : Fin 11, i.val < 9 → i ≠ l → i ≠ s → g {i, l} = some 0) → g {k, s} = some 1 →
    (z = s ∧ g {s, w} ≠ some 2 ∨ z ≠ s ∧ g {z, w} = some 2) → False

variable {g : Finset (Fin 11) → Option (Fin 3)}

/-- The set `m` has colour `r`; it is a pair or, for a minority colour, a four-set with six pairs of
colour 0. -/
def Treffer (g : Finset (Fin 11) → Option (Fin 3)) (r : Fin 3) (m : ℕ) : Prop :=
  m < 2048 ∧ g (menge m) = some r ∧ ((menge m).card = 2 ∨ r ≠ 0 ∧ (menge m).card = 4 ∧
    ∀ Q ⊆ menge m, Q.card = 2 → g Q = some 0)

/-- All bits of `h` are hits of colour `r`. -/
def Gut (g : Finset (Fin 11) → Option (Fin 3)) (r : Fin 3) (h : ℕ) : Prop :=
  ∀ m, h.testBit m = true → Treffer g r m

/-- All bits of `h` are pairs not of colour 2. -/
def Nicht (g : Finset (Fin 11) → Option (Fin 3)) (h : ℕ) : Prop :=
  ∀ m, h.testBit m = true → m < 2048 ∧ (menge m).card = 2 ∧ g (menge m) ≠ some 2

theorem Gut.zu {r : Fin 3} {h m : ℕ} (G : Gut g r h) (T : Treffer g r m) :
    Gut g r (h ||| 2^m) := fun i hi => (bit_oder hi).elim (G i) fun e => e ▸ T

theorem Nicht.zu {h m : ℕ} (G : Nicht g h) (lt : m < 2048) (c : (menge m).card = 2)
    (n : g (menge m) ≠ some 2) : Nicht g (h ||| 2^m) := fun i hi =>
  (bit_oder hi).elim (G i) fun e => e ▸ ⟨lt, c, n⟩

theorem Treffer.anti {r : Fin 3} {a b : ℕ} (ha : Treffer g r a) (hb : Treffer g r b)
    (ne : a ≠ b) : ¬ menge a ⊆ menge b := by
  intro sub
  have le := card_le_card sub
  have gl (e : (menge b).card ≤ (menge a).card) : False :=
    ne (menge_inj ha.1 hb.1 (eq_of_subset_of_card_le sub e))
  rcases ha.2.2 with a2 | ⟨_, a4, _⟩ <;> rcases hb.2.2 with b2 | ⟨r0, b4, hx⟩
  · exact gl (by omega)
  · have := hx _ sub a2
    rw [ha.2.1] at this
    exact r0 (Option.some.inj this)
  · omega
  · exact gl (by omega)

/-- Six incomparable hits block. -/
theorem gesperrt_von {r : Fin 3} {X : Finset (Fin 11)} (S : Finset ℕ) (six : 6 ≤ S.card)
    (h : ∀ m ∈ S, m < 2048 ∧ g (menge m) = some r ∧ menge m ⊂ X ∧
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

theorem ssub_of {a b : Finset (Fin 11)} (h : a ⊆ b) (lt : a.card < b.card) : a ⊂ b :=
  Finset.ssubset_iff_subset_ne.mpr ⟨h, fun e => by rw [e] at lt; omega⟩

theorem Treffer.klein {r : Fin 3} {m : ℕ} (h : Treffer g r m) : (menge m).card ≤ 4 := by
  rcases h.2.2 with h | ⟨_, h, _⟩ <;> omega

theorem Treffer.rang {r : Fin 3} {m : ℕ} (h : Treffer g r m) :
    (menge m).card = 2 ∨ (menge m).card = 4 ∨ (menge m).card = 6 :=
  h.2.2.imp id fun h => .inl h.2.1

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

/-- Counting the pairs of a colour. -/
theorem mind_anz {r : Fin 3} {h T k : ℕ} (G : Gut g r h)
    (m : mind k (h &&& (teile T &&& zweier)) = true) : k ≤ anz g (menge T) r := by
  obtain ⟨S, c, hS⟩ := mind_wahr m
  have k (i) (hi : i ∈ S) : i < 2048 ∧ g (menge i) = some r ∧ menge i ⊆ menge T ∧
      (menge i).card = 2 := by
    have := hS i hi
    rw [Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true, teile_bit] at this
    obtain ⟨a, ⟨lt, b⟩, z⟩ := this
    rw [zweier_bit i lt, decide_eq_true_eq] at z
    exact ⟨lt, (G i a).2.1, b, by rw [card_menge, z]⟩
  rw [← c]
  refine card_le_card_of_injOn menge (fun i hi => ?_) fun i hi j hj e =>
    menge_inj (k i hi).1 (k j hj).1 e
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(k i hi).2.2.1, (k i hi).2.2.2⟩, (k i hi).2.1⟩

theorem dritte {r s t u : Fin 3} (st : s ≠ t) (sr : s ≠ r) (tr : t ≠ r) (us : u ≠ s) (ut : u ≠ t) :
    u = r := by omega

theorem gruppe_succ (hs ht W c y x : ℕ) : gruppe hs ht W (c+1) y x =
    hol sechserT (Nat.mod y 512) fun T U =>
      @Bool.rec (fun _ => Bool) false (@Bool.rec (fun _ => Bool) false (@Bool.rec (fun _ => Bool)
        false (mit (Nat.div y 512) fun y => mit (Nat.lor (Nat.xor x (Nat.land x U)) (Nat.pow 2 T))
          fun x => gruppe hs ht W c y x) (mind 6 (Nat.land ht U))) (mind 6 (Nat.land hs U)))
        (bit W T) := rfl

/-- Reading of `gruppe`: the bits of `x` are incomparable hits, six-sets included. -/
theorem gruppe_wahr (Z : Regeln17 g) {r s t : Fin 3} (st : s ≠ t) (sr : s ≠ r) (tr : t ≠ r)
    {hs ht W : ℕ} (Gs : Gut g s hs) (Gt : Gut g t ht) (nine : (menge W).card = 9) {c : ℕ} :
    ∀ {y x : ℕ},
    (∀ m, x.testBit m = true → m < 2048 ∧ g (menge m) = some r ∧ menge m ⊆ menge W ∧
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
    obtain ⟨⟨T, U⟩, hp, e⟩ := hol_eq (β := Bool) sechserT (Nat.mod y 512)
    obtain ⟨lt, c6, hU⟩ := sechser_tab _ hp
    dsimp only at lt c6 hU e
    subst hU
    rw [← card_menge] at c6
    rw [gruppe_succ, e] at h
    simp only [wenn_eq, mit_eq, bit_eq, Bool.cond_false_right, Bool.and_eq_true] at h
    obtain ⟨hW, h1, h2, h⟩ := h
    obtain ⟨u, us, ut, gu⟩ := Z.sechser _ c6 s t st (mind_gesperrt Gs (by omega) h1)
      (mind_gesperrt Gt (by omega) h2)
    rw [dritte st sr tr us ut] at gu
    have neu (m) : (Nat.lor (Nat.xor x (Nat.land x (teile T))) (Nat.pow 2 T)).testBit m = true ↔
        (x.testBit m = true ∧ (m < 2048 → ¬ menge m ⊆ menge T)) ∨ m = T := by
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

/-- Both minority colours are blocked below `W`. -/
theorem blatt_wahr (E : Elf g) {s r : Fin 3} (s0 : s ≠ 0) (r0 : r ≠ 0) (sr : s ≠ r)
    {ha hs hr W c y : ℕ} (Ga : Gut g 0 ha) (Gs : Gut g s hs) (Gr : Gut g r hr)
    (nine : (menge W).card = 9) (h : blatt (teile W) ha hs hr c y = true) : False := by
  simp only [blatt, wenn_eq, Bool.cond_false_right, Bool.and_eq_true] at h
  have a := mind_gesperrt Gs (by omega) h.1
  have k (m) (hm : (hr &&& teile W).testBit m = true) : Treffer g r m ∧ menge m ⊆ menge W := by
    rw [Nat.testBit_and, Bool.and_eq_true, teile_bit] at hm
    exact ⟨Gr m hm.1, hm.2.2⟩
  have b := gruppe_wahr E.R (Ne.symm s0) (Ne.symm r0) sr Ga Gs nine
    (fun m hm => ⟨(k m hm).1.1, (k m hm).1.2.1, (k m hm).2, (k m hm).1.rang⟩)
    (fun a b ha hb => (k a ha).1.anti (k b hb).1) h.2
  have : s = 1 ∧ r = 2 ∨ s = 2 ∧ r = 1 := by omega
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact E.neun _ nine a b
  · exact E.neun _ nine b a

theorem mono_wahr {h m : ℕ} (G : Gut g 0 h) (e : mono h (teile m &&& zweier) = true)
    (Q : Finset (Fin 11)) (Qm : Q ⊆ menge m) (two : Q.card = 2) : g Q = some 0 := by
  obtain ⟨q, lt, rfl⟩ := menge_surj Q
  have e : h &&& (teile m &&& zweier) = teile m &&& zweier := Nat.eq_of_beq_eq_true e
  have b : (teile m &&& zweier).testBit q = true := by
    rw [Nat.testBit_and, teile_bit.mpr ⟨lt, Qm⟩, zweier_bit q lt, ← card_menge, two]; rfl
  rw [← e, Nat.testBit_and, Bool.and_eq_true] at b
  exact (G q b.1).2.1

/-! ### The small leaves -/

theorem hol_zwei {β : Type} (C : Tab) (j : ℕ) (f : ℕ → β) :
    hol C j (fun _ c => f c) = f (hol C j fun _ c => c) := by
  induction C generalizing j with
  | b m U => rfl
  | k l r il ir =>
    have e {γ : Type} (f : ℕ → ℕ → γ) : hol (.k l r) j f = @Nat.rec (fun _ => γ)
      (hol l (Nat.div j 2) f) (fun _ _ => hol r (Nat.div j 2) f) (Nat.mod j 2) := rfl
    rw [e, e]
    cases Nat.mod j 2 with
    | zero => exact il _
    | succ a => exact ir _

theorem stern_bit : ∀ v < 11, ∀ i < 9, i ≠ v →
    (hol sternT v fun _ c => c).testBit (paar i v) = true := by decide +kernel

theorem mono_bit {h P m : ℕ} (e : mono h P = true) (b : P.testBit m = true) :
    h.testBit m = true := by
  have e : h &&& P = P := Nat.eq_of_beq_eq_true e
  rw [← e, Nat.testBit_and, Bool.and_eq_true] at b
  exact b.1

theorem paar_inj : ∀ i < 11, ∀ j < 11, ∀ v < 11, paar i v = paar j v → i = j := by decide +kernel

theorem paar_sym (i j : ℕ) : paar i j = paar j i := Nat.or_comm _ _

theorem ausnahme_wahr (E : Elf g) {u w s z l k ha hb hc hn : ℕ} (Ga : Gut g 0 ha) (Gb : Gut g 1 hb)
    (Gc : Gut g 2 hc) (Gn : Nicht g hn) (u9 : 9 ≤ u) (u11 : u < 11) (w9 : 9 ≤ w) (w11 : w < 11)
    (uw : u ≠ w) (h : ausnahme u w s z l k ha hb hc hn = true) : False := by
  unfold ausnahme at h
  simp only [hol_zwei sternT _ fun U => _] at h
  simp only [wenn_eq, bit_eq, Bool.cond_false_right, Bool.and_eq_true] at h
  obtain ⟨s9, z9, l9, k9, h⟩ := h
  have s9 : s < 9 := by simpa [Nat.blt_eq] using s9
  have z9 : z < 9 := by simpa [Nat.blt_eq] using z9
  have l9 : l < 9 := by simpa [Nat.blt_eq] using l9
  have k9 : k < 9 := by simpa [Nat.blt_eq] using k9
  cases kl : Nat.beq k l with
  | true => rw [kl] at h; cases h
  | false =>
  rw [kl] at h
  simp only [Bool.cond_false, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have p {i j : ℕ} (hi : i < 11) (hj : j < 11) :
      menge (paar i j) = {(⟨i, hi⟩ : Fin 11), ⟨j, hj⟩} := menge_paar ⟨i, hi⟩ ⟨j, hj⟩
  -- a hit is no single point
  have zw {i j : ℕ} (hi : i < 11) (hj : j < 11) (T : Treffer g 1 (paar i j)) :
      (⟨i, hi⟩ : Fin 11) ≠ ⟨j, hj⟩ := fun e => by
    have := T.2.2
    rw [p hi hj, e, pair_eq_singleton, card_singleton] at this
    omega
  refine E.ausn ⟨u, u11⟩ ⟨w, w11⟩ ⟨s, by omega⟩ ⟨z, by omega⟩ ⟨l, by omega⟩ ⟨k, by omega⟩ u9 w9
    (fun e => uw (congrArg Fin.val e)) s9 z9 l9 k9 (fun e => ?_) (zw _ _ (Gb _ h2))
    (zw _ _ (Gb _ h3)) ?_ (fun i hi is => ?_) ?_
    (fun i hi il is => ?_) ?_ ?_
  · rw [Fin.mk.inj e, Nat.beq_refl] at kl; cases kl
  · rw [← p]; exact (Gc _ h1).2.1
  · have b := bit_oder (mono_bit h4 (stern_bit u u11 i hi (by omega)))
    rcases b with b | b
    · rw [← p i.2 u11]; exact (Gn _ b).2.2
    · exact absurd (Fin.ext (paar_inj _ i.2 _ (by omega) _ u11 b)) is
  · rw [← p]; exact (Gb _ h2).2.1
  · have b := bit_oder (mono_bit h5 (stern_bit l (by omega) i hi fun e => il (Fin.ext e)))
    rcases b with b | b
    · rw [← p i.2 (by omega)]; exact (Ga _ b).2.1
    · rw [paar_sym l s] at b
      exact absurd (Fin.ext (paar_inj _ i.2 _ (by omega) _ (by omega) b)) is
  · rw [← p]; exact (Gb _ h3).2.1
  · cases zs : Nat.beq z s with
    | true =>
      rw [zs] at h6
      refine .inl ⟨Fin.ext (Nat.eq_of_beq_eq_true zs), ?_⟩
      rw [← p]; exact (Gn _ h6).2.2
    | false =>
      rw [zs] at h6
      refine .inr ⟨fun e => ?_, ?_⟩
      · rw [Fin.mk.inj e, Nat.beq_refl] at zs; cases zs
      · rw [← p]; exact (Gc _ h6).2.1

theorem klein_wahr (E : Elf g) {y ha hb hc hn : ℕ} (Ga : Gut g 0 ha) (Gb : Gut g 1 hb)
    (Gc : Gut g 2 hc) (Gn : Nicht g hn) (h : klein y ha hb hc hn ≠ 0) : False := by
  simp only [klein, wenn_eq, mit_eq] at h
  have f2 : Nat.mod (Nat.div y 4) 2 < 2 := Nat.mod_lt _ (by omega)
  generalize Nat.mod (Nat.div y 4) 2 = f at h f2
  have u11 : Nat.add 9 f < 11 := by change 9 + f < 11; omega
  cases t0 : Nat.beq (Nat.mod y 4) 0 with
  | true =>
    rw [t0, Bool.cond_true] at h
    obtain ⟨p, hp, e⟩ := hol_eq (β := ℕ) fuenferT (Nat.mod (Nat.div y 8) 512)
    obtain ⟨c5, hU⟩ := fuenfer_tab p hp
    rw [e, hU] at h
    rw [← card_menge] at c5
    cases f0 : Nat.beq f 0 with
    | true =>
      rw [f0, Bool.cond_true] at h
      cases m : mind 6 (Nat.land hb (teile p.1 &&& zweier)) with
      | false => rw [m] at h; exact h rfl
      | true => have := mind_anz Gb m; have := E.fuenf 1 (by decide) _ c5; omega
    | false =>
      rw [f0, Bool.cond_false] at h
      cases m : mind 6 (Nat.land hc (teile p.1 &&& zweier)) with
      | false => rw [m] at h; exact h rfl
      | true => have := mind_anz Gc m; have := E.fuenf 2 (by decide) _ c5; omega
  | false =>
  rw [t0, Bool.cond_false] at h
  cases t1 : Nat.beq (Nat.mod y 4) 1 with
  | true =>
    rw [t1, Bool.cond_true] at h
    obtain ⟨p, hp, e⟩ := hol_eq (β := ℕ) sechserT (Nat.mod (Nat.div y 8) 512)
    obtain ⟨-, c6, hU⟩ := sechser_tab p hp
    rw [e, hU] at h
    rw [← card_menge] at c6
    have k {s t : Fin 3} (s0 : s ≠ 0) (t0 : t ≠ 0) (st : s ≠ t) {hs ht : ℕ} (Gs : Gut g s hs)
        (Gt : Gut g t ht) (h : (bif mind 6 (Nat.land hs (Nat.land (teile p.1) zweier)) then
          bif mind 4 (Nat.land ht (Nat.land (teile p.1) zweier)) then
            Nat.div (Nat.div y 8) 512 else 0 else 0) ≠ 0) : False := by
      cases m : mind 6 (Nat.land hs (Nat.land (teile p.1) zweier)) with
      | false => rw [m] at h; exact h rfl
      | true =>
      cases m' : mind 4 (Nat.land ht (Nat.land (teile p.1) zweier)) with
      | false => rw [m, m'] at h; exact h rfl
      | true =>
        have := mind_anz Gs m
        have := mind_anz Gt m'
        have := E.sechs s t s0 t0 st _ c6 (by omega)
        omega
    cases f0 : Nat.beq f 0 with
    | true => rw [f0] at h; exact k (by decide) (by decide) (by decide) Gb Gc h
    | false => rw [f0] at h; exact k (by decide) (by decide) (by decide) Gc Gb h
  | false =>
  rw [t1, Bool.cond_false] at h
  cases t2 : Nat.beq (Nat.mod y 4) 2 with
  | true =>
    rw [t2, Bool.cond_true, hol_zwei sternT _ fun U => _] at h
    cases m : mono hn (hol sternT (Nat.add 9 f) fun _ c => c) with
    | false => rw [m] at h; exact h rfl
    | true =>
      obtain ⟨i, hi, gi⟩ := E.leer ⟨Nat.add 9 f, u11⟩ (Nat.le_add_right 9 f)
      have b := (Gn _ (mono_bit m (stern_bit _ u11 i hi (by
        change (i : ℕ) ≠ 9 + f; omega)))).2.2
      rw [menge_paar i ⟨Nat.add 9 f, u11⟩] at b
      exact b gi
  | false =>
    rw [t2, Bool.cond_false] at h
    cases a : ausnahme (Nat.add 9 f) (Nat.sub 10 f) (Nat.mod (Nat.div y 8) 16)
        (Nat.mod (Nat.div (Nat.div y 8) 16) 16) (Nat.mod (Nat.div (Nat.div y 8) 256) 16)
        (Nat.mod (Nat.div (Nat.div y 8) 4096) 16) ha hb hc hn with
    | false => rw [a] at h; exact h rfl
    | true =>
      exact ausnahme_wahr E Ga Gb Gc Gn (Nat.le_add_right 9 f) u11 (by change 9 ≤ 10 - f; omega)
        (by change 10 - f < 11; omega) (by change 9 + f ≠ 10 - f; omega) a

/-! ### Patterns -/

theorem sammle_bit (F : ℕ → ℕ) (w c x h m : ℕ) : (sammle F w c x h).testBit m = true ↔
    h.testBit m = true ∨ ∃ i < c, F (x / w^i) = m := by
  induction c generalizing x h with
  | zero => simp [sammle]
  | succ c ih =>
    have e : sammle F w (c+1) x h = mit (Nat.lor h (Nat.pow 2 (F x))) fun h =>
      mit (Nat.div x w) fun x => sammle F w c x h := rfl
    rw [e, mit_eq, mit_eq, ih]
    change (h ||| 2^F x).testBit m = true ∨ _ ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, or_assoc]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨0, by omega, by simpa using h⟩
      · refine ⟨i+1, by omega, ?_⟩
        rw [pow_succ', ← Nat.div_div_eq_div_mul]; exact h
    · rintro ⟨i, hi, h⟩
      cases i with
      | zero => exact .inl (by simpa using h)
      | succ i =>
        refine .inr ⟨i, by omega, ?_⟩
        rw [pow_succ', ← Nat.div_div_eq_div_mul] at h; exact h

/-- The state of a pattern in `g`. -/
structure Zustand (g : Finset (Fin 11) → Option (Fin 3)) (ha hb hc hn : ℕ) : Prop where
  a : Gut g 0 ha
  b : Gut g 1 hb
  c : Gut g 2 hc
  n : Nicht g hn

/-- The lists of a pattern: `a`-, `b`-, `c`- and `n`-pairs, `b`- and `c`-four-sets. -/
theorem lies_liste (c : ℕ) : ∃ Pa Pb Pc Pn Qb Qc : ℕ → Prop, ∀ q ha hb hc hn, ∃ a b c' n,
    (∀ (β : Type) (k : ℕ → ℕ → ℕ → ℕ → β), lies q c ha hb hc hn k = k a b c' n) ∧
    (∀ m, a.testBit m = true ↔ ha.testBit m = true ∨ ∃ x, Pa x ∧ zwei q x = m) ∧
    (∀ m, b.testBit m = true ↔ (hb.testBit m = true ∨ ∃ x, Pb x ∧ zwei q x = m) ∨
      ∃ x, Qb x ∧ vier q x = m) ∧
    (∀ m, c'.testBit m = true ↔ (hc.testBit m = true ∨ ∃ x, Pc x ∧ zwei q x = m) ∨
      ∃ x, Qc x ∧ vier q x = m) ∧
    (∀ m, n.testBit m = true ↔ hn.testBit m = true ∨ ∃ x, Pn x ∧ zwei q x = m) := by
  have key (F : ℕ → ℕ) (w c x h m : ℕ) : (sammle F w c x h).testBit m = true ↔
      h.testBit m = true ∨ ∃ y, (∃ i < c, y = x / w^i) ∧ F y = m := by
    rw [sammle_bit]
    refine or_congr Iff.rfl ⟨fun ⟨i, hi, h⟩ => ⟨_, ⟨i, hi, rfl⟩, h⟩, ?_⟩
    rintro ⟨_, ⟨i, hi, rfl⟩, h⟩
    exact ⟨i, hi, h⟩
  let na := Nat.mod c 64
  let nb := Nat.mod (Nat.div c 64) 64
  let nc := Nat.mod (Nat.div c 4096) 64
  let nn := Nat.mod (Nat.div c 262144) 64
  let mb := Nat.mod (Nat.div c 16777216) 64
  let mc := Nat.mod (Nat.div c 1073741824) 64
  let x0 := Nat.div c 68719476736
  let x1 := Nat.div x0 (Nat.pow 121 na)
  let x2 := Nat.div x1 (Nat.pow 121 nb)
  let x3 := Nat.div x2 (Nat.pow 121 nc)
  let x4 := Nat.div x3 (Nat.pow 121 nn)
  let x5 := Nat.div x4 (Nat.pow 14641 mb)
  refine ⟨fun y => ∃ i < na, y = x0 / 121^i, fun y => ∃ i < nb, y = x1 / 121^i,
    fun y => ∃ i < nc, y = x2 / 121^i, fun y => ∃ i < nn, y = x3 / 121^i,
    fun y => ∃ i < mb, y = x4 / 14641^i, fun y => ∃ i < mc, y = x5 / 14641^i, fun q ha hb hc hn =>
    ⟨sammle (zwei q) 121 na x0 ha, sammle (vier q) 14641 mb x4 (sammle (zwei q) 121 nb x1 hb),
      sammle (vier q) 14641 mc x5 (sammle (zwei q) 121 nc x2 hc), sammle (zwei q) 121 nn x3 hn,
      fun β k => ?_, fun m => key _ _ _ _ _ m, fun m => ?_, fun m => ?_, fun m => key _ _ _ _ _ m⟩⟩
  · simp only [lies, mit_eq]; rfl
  · rw [key, key]
  · rw [key, key]

/-- Pattern `c` is refuted. -/
def Aus (c : ℕ) : Prop := ∀ g : Finset (Fin 11) → Option (Fin 3), Elf g → ∀ a b c' n,
  (lies eigen c 0 0 aussen innen fun a' b' c'' n' => a = a' ∧ b = b' ∧ c' = c'' ∧ n = n') →
    ¬ Zustand g a b c' n

/-- `q` as a renaming that keeps the nine-set. -/
theorem umb_wahr {q : ℕ} (h : umb q = true) :
    ∃ e : Fin 11 ↪ Fin 11, (∀ i, ((e i : Fin 11) : ℕ) = stelle q i) ∧
      ∀ i : Fin 11, (e i).val < 9 ↔ i.val < 9 := by
  rw [umb, Bool.and_eq_true] at h
  have h1 : (((2^stelle q 0 ||| 2^stelle q 1) ||| (2^stelle q 2 ||| 2^stelle q 3)) |||
      ((2^stelle q 4 ||| 2^stelle q 5) ||| (2^stelle q 6 ||| 2^stelle q 7))) |||
      2^stelle q 8 = 511 := Nat.eq_of_beq_eq_true h.1
  have h2 : 2^stelle q 9 ||| 2^stelle q 10 = 1536 := Nat.eq_of_beq_eq_true h.2
  have t1 (a : ℕ) := congrArg (·.testBit a) h1
  have t2 (a : ℕ) := congrArg (·.testBit a) h2
  simp only [Nat.testBit_or, Nat.testBit_two_pow] at t1 t2
  have b1 (a : ℕ) : (511 : ℕ).testBit a = decide (a < 9) := by
    rw [show 511 = 2^9 - 1 from rfl, Nat.testBit_two_pow_sub_one]
  have b2 (a : ℕ) (h : (1536 : ℕ).testBit a = true) : a = 9 ∨ a = 10 := by
    have : 1536 = 2^9 ||| 2^10 := rfl
    rw [this, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow] at h
    simp at h; omega
  have key (a : ℕ) (ha : a < 11) : ∃ i : Fin 11, stelle q i = a := by
    by_cases a9 : a < 9
    · have t := t1 a
      rw [b1, decide_eq_true a9] at t
      simp only [Bool.or_eq_true, decide_eq_true_eq] at t
      rcases t with (((t | t) | (t | t)) | ((t | t) | (t | t))) | t
      exacts [⟨0, t⟩, ⟨1, t⟩, ⟨2, t⟩, ⟨3, t⟩, ⟨4, t⟩, ⟨5, t⟩, ⟨6, t⟩, ⟨7, t⟩, ⟨8, t⟩]
    · have t := t2 a
      rw [show (1536 : ℕ).testBit a = true by
        have : a = 9 ∨ a = 10 := by omega
        rcases this with rfl | rfl <;> rfl] at t
      simp only [Bool.or_eq_true, decide_eq_true_eq] at t
      rcases t with t | t
      exacts [⟨9, t⟩, ⟨10, t⟩]
  have unten : ∀ i : Fin 11, i.val < 9 → stelle q i < 9 := by
    intro i hi
    have t := t1 (stelle q i)
    rw [b1] at t
    have : stelle q i = stelle q 0 ∨ stelle q i = stelle q 1 ∨ stelle q i = stelle q 2 ∨
        stelle q i = stelle q 3 ∨ stelle q i = stelle q 4 ∨ stelle q i = stelle q 5 ∨
        stelle q i = stelle q 6 ∨ stelle q i = stelle q 7 ∨ stelle q i = stelle q 8 := by
      obtain ⟨i, _⟩ := i
      dsimp only at hi ⊢
      interval_cases i <;> simp
    refine of_decide_eq_true (t.symm.trans ?_)
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  have oben : ∀ i : Fin 11, ¬ i.val < 9 → stelle q i = 9 ∨ stelle q i = 10 := by
    intro i hi
    refine b2 _ ?_
    rw [← t2]
    have : i.val = 9 ∨ i.val = 10 := by omega
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    rcases this with e | e
    · exact .inl (by rw [e])
    · exact .inr (by rw [e])
  choose i hi using fun a : Fin 11 => key a a.2
  have inj : Function.Injective i := fun a b e => Fin.ext (by rw [← hi a, ← hi b, e])
  have sur := Finite.injective_iff_surjective.mp inj
  have lt (k : Fin 11) : stelle q k < 11 := by
    obtain ⟨a, rfl⟩ := sur k; rw [hi]; exact a.2
  refine ⟨⟨fun k => ⟨stelle q k, lt k⟩, fun k l e => ?_⟩, fun _ => rfl, fun k => ⟨fun h => ?_,
    unten k⟩⟩
  · obtain ⟨a, rfl⟩ := sur k
    obtain ⟨b, rfl⟩ := sur l
    have := congrArg Fin.val e
    dsimp only at this
    rw [hi, hi] at this
    rw [Fin.ext this]
  · by_contra c
    have h : stelle q k < 9 := h
    have := oben k c
    omega

/-- The hypotheses pass to renamed points. -/
theorem Elf.umbenannt (E : Elf g) (e : Fin 11 ↪ Fin 11) (h9 : ∀ i : Fin 11, (e i).val < 9 ↔ i.val < 9) :
    Elf fun X => g (X.map e) := by
  have hR : Regeln17 fun X => g (X.map e) := by
    have := E.R.umbenannt e (Equiv.refl _)
    simpa using this
  have heb {t X} (h : Gesperrt246 (fun X : Finset (Fin 11) => g (X.map e)) t X) :
      Gesperrt246 g t (X.map e) := by
    obtain ⟨F, six, hF, anti⟩ := h
    refine ⟨F.image (·.map e), by rw [card_image_of_injective _ (map_injective e), six], ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      obtain ⟨a, b, c⟩ := hF y hy
      exact ⟨a, map_ssubset_map.mpr b, by rwa [card_map]⟩
    · intro x hx y hy ne sub
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
      exact anti a ha b hb (fun e' => ne (by rw [e'])) (map_subset_map.mp sub)
  have zahl (X t) : anz (fun X => g (X.map e)) X t = anz g (X.map e) t := by
    unfold Neuner.anz
    rw [← card_map (Finset.mapEmbedding e).toEmbedding, map_filter', ← powersetCard_map]
    congr 1
    ext Q
    simp only [mem_filter]
    refine and_congr_right fun hQ => ?_
    obtain ⟨P, hP, rfl⟩ := mem_map.mp (powersetCard_map e 2 X ▸ hQ)
    constructor
    · rintro ⟨P', h, e'⟩
      rw [← (Finset.mapEmbedding e).injective e']; exact h
    · exact fun h => ⟨P, h, rfl⟩
  have pa (i j : Fin 11) : ({i, j} : Finset (Fin 11)).map e = {e i, e j} := by
    rw [map_insert, map_singleton]
  have sur := Finite.injective_iff_surjective.mp e.injective
  refine ⟨hR, fun X c a b => E.neun _ (by rwa [card_map]) (heb a) (heb b), fun t t0 X c => ?_,
    fun s t s0 t0 st X c h => ?_, fun X c h => E.innen _ (by rwa [card_map]) fun i hi => ?_, ?_,
    fun u hu => ?_, ?_⟩
  · rw [zahl]; exact E.fuenf t t0 _ (by rwa [card_map])
  · rw [zahl] at h ⊢; exact E.sechs s t s0 t0 st _ (by rwa [card_map]) h
  · obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
    exact (h9 j).mpr (h j hj)
  · rw [pa, ← E.aussen]
    have a : ¬ (e 9).val < 9 := fun h => absurd ((h9 9).mp h) (by decide)
    have b : ¬ (e 10).val < 9 := fun h => absurd ((h9 10).mp h) (by decide)
    have ne : e 9 ≠ e 10 := fun h => absurd (e.injective h) (by decide)
    have : e 9 = 9 ∧ e 10 = 10 ∨ e 9 = 10 ∧ e 10 = 9 := by omega
    rcases this with ⟨h, k⟩ | ⟨h, k⟩
    · rw [h, k]
    · rw [h, k, pair_comm]
  · obtain ⟨i, hi, h⟩ := E.leer (e u) (by have := h9 u; omega)
    obtain ⟨j, rfl⟩ := sur i
    exact ⟨j, (h9 j).mp hi, by rw [pa]; exact h⟩
  · intro u w s z l k hu hw uw hs hz hl hk kl ls ks h1 h2 h3 h4 h5 h6
    simp only [pa] at h1 h2 h3 h4 h5 h6
    refine E.ausn (e u) (e w) (e s) (e z) (e l) (e k) (by have := h9 u; omega)
      (by have := h9 w; omega) (fun h => uw (e.injective h)) ((h9 _).mpr hs) ((h9 _).mpr hz)
      ((h9 _).mpr hl) ((h9 _).mpr hk) (fun h => kl (e.injective h))
      (fun h => ls (e.injective h)) (fun h => ks (e.injective h)) h1 (fun i hi ne => ?_) h3
      (fun i hi n1 n2 => ?_) h5 (h6.imp (fun h => ⟨by rw [h.1], h.2⟩)
        fun h => ⟨fun e' => h.1 (e.injective e'), h.2⟩)
    · obtain ⟨j, rfl⟩ := sur i
      exact h2 j ((h9 j).mp hi) fun h => ne (by rw [h])
    · obtain ⟨j, rfl⟩ := sur i
      exact h4 j ((h9 j).mp hi) (fun h => n1 (by rw [h])) fun h => n2 (by rw [h])

theorem eigen_stelle : ∀ i < 11, stelle eigen i = i := by decide +kernel

theorem menge_oder (a b : ℕ) : menge (Nat.lor a b) = menge a ∪ menge b := by
  ext i
  rw [mem_union, mem_menge, mem_menge, mem_menge]
  change (a ||| b).testBit i = true ↔ _
  rw [Nat.testBit_or, Bool.or_eq_true]

theorem oder_lt {a b : ℕ} (ha : a < 2048) (hb : b < 2048) : Nat.lor a b < 2048 :=
  Nat.or_lt_two_pow (n := 11) ha hb

set_option exponentiation.threshold 2100 in
theorem xy_bit {m : ℕ} (h : aussen.testBit m = true) : m = 1536 := by
  obtain ⟨n, hn, e⟩ : ∃ n, n = 1536 ∧ aussen = 2^n := ⟨_, rfl, by rw [aussen]⟩
  rw [e, Nat.testBit_two_pow, decide_eq_true_eq] at h
  exact h.symm.trans hn

set_option exponentiation.threshold 2100 in
theorem innen_bit {m : ℕ} (h : innen.testBit m = true) : m < 512 ∧ zweier.testBit m = true := by
  obtain ⟨n, hn, e⟩ : ∃ n, n = 512 ∧ innen = zweier &&& (2^n - 1) := ⟨_, rfl, by rw [innen]⟩
  rw [e, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at h
  exact ⟨by omega, h.1⟩

theorem menge_xy : menge 1536 = {9, 10} := by decide +kernel

theorem unter_neun : ∀ m < 512, ∀ i : Fin 11, m.testBit i = true → i.val < 9 := by
  intro m hm i hi
  by_contra c
  have : 2^9 ≤ 2^i.val := Nat.pow_le_pow_right (by omega) (by omega)
  rw [Nat.testBit_lt_two_pow (hm.trans_le this)] at hi
  cases hi

/-- The state in which all patterns start. -/
theorem grund (E : Elf g) : Gut g 2 aussen ∧ Nicht g innen := by
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩
  · rw [xy_bit hm]
    exact ⟨by omega, by rw [menge_xy]; exact E.aussen, .inl (by rw [menge_xy]; rfl)⟩
  · obtain ⟨lt, z⟩ := innen_bit hm
    rw [zweier_bit m (by omega), decide_eq_true_eq] at z
    have c2 : (menge m).card = 2 := by rw [card_menge, z]
    exact ⟨by omega, c2, E.innen _ c2 fun i hi => unter_neun m lt i (mem_menge.mp hi)⟩

/-- An earlier pattern, renamed. -/
theorem zitat_wahr {C : Tab} {n j q ha hb hc hn : ℕ} (A : ∀ j < n, Aus (Zehner.code C j))
    (E : Elf g) (Z : Zustand g ha hb hc hn) (h : zitat C n j q ha hb hc hn = true) : False := by
  unfold zitat at h
  rw [Zehner.hol_code C j fun c => _] at h
  simp only [wenn_eq, Bool.cond_false_right, Bool.and_eq_true] at h
  obtain ⟨jn, u, h⟩ := h
  obtain ⟨e, he, h9⟩ := umb_wahr u
  obtain ⟨Pa, Pb, Pc, Pn, Qb, Qc, li⟩ := lies_liste (Zehner.code C j)
  obtain ⟨a, b, c, n', e1, ba, bb, bc, bn⟩ := li q ha hb hc hn
  rw [e1] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨ea, eb, ec, en⟩ := h
  have ea := Nat.eq_of_beq_eq_true ea
  have eb := Nat.eq_of_beq_eq_true eb
  have ec := Nat.eq_of_beq_eq_true ec
  have en := Nat.eq_of_beq_eq_true en
  subst ea eb ec en
  obtain ⟨a', b', c', n'', e2, ba', bb', bc', bn'⟩ := li eigen 0 0 aussen innen
  have E' := E.umbenannt e h9
  have mp (i j : ℕ) (hi : i < 11) (hj : j < 11) : menge (paar (stelle q i) (stelle q j)) =
      (menge (paar i j)).map e := by
    have a := menge_paar ⟨i, hi⟩ ⟨j, hj⟩
    have c := menge_paar (e ⟨i, hi⟩) (e ⟨j, hj⟩)
    rw [he, he] at c
    dsimp only at a c
    rw [a, c, map_insert, map_singleton]
  have m2 (x) : menge (zwei q x) = (menge (zwei eigen x)).map e ∧ zwei eigen x < 2048 := by
    have h1 : Nat.mod x 11 < 11 := Nat.mod_lt _ (by omega)
    have h2 : Nat.mod (Nat.div x 11) 11 < 11 := Nat.mod_lt _ (by omega)
    unfold zwei
    rw [eigen_stelle _ h1, eigen_stelle _ h2]
    exact ⟨mp _ _ h1 h2, paar_lt _ h1 _ h2⟩
  have m4 (x) : menge (vier q x) = (menge (vier eigen x)).map e ∧ vier eigen x < 2048 := by
    unfold vier
    rw [menge_oder, menge_oder, (m2 _).1, (m2 _).1, map_union]
    exact ⟨rfl, oder_lt (m2 _).2 (m2 _).2⟩
  have tr {r : Fin 3} {m m' : ℕ} (hm : menge m = (menge m').map e ∧ m' < 2048)
      (T : Treffer g r m) : Treffer (fun X => g (X.map e)) r m' := by
    obtain ⟨-, h1, h2⟩ := T
    rw [hm.1] at h1 h2
    rw [card_map] at h2
    exact ⟨hm.2, h1, h2.imp id fun ⟨a, b, c⟩ => ⟨a, b, fun Q hQ two =>
      c _ (map_subset_map.mpr hQ) (by rwa [card_map])⟩⟩
  refine A j (by simpa [Nat.blt_eq] using jn) _ E' a' b' c' n'' ?_ ⟨fun m hm => ?_, fun m hm => ?_,
    fun m hm => ?_, fun m hm => ?_⟩
  · rw [e2]; exact ⟨rfl, rfl, rfl, rfl⟩
  · rcases (ba' m).mp hm with h | ⟨x, hx, rfl⟩
    · simp at h
    · exact tr (m2 x) (Z.a _ ((ba _).mpr (.inr ⟨x, hx, rfl⟩)))
  · rcases (bb' m).mp hm with (h | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
    · simp at h
    · exact tr (m2 x) (Z.b _ ((bb _).mpr (.inl (.inr ⟨x, hx, rfl⟩))))
    · exact tr (m4 x) (Z.b _ ((bb _).mpr (.inr ⟨x, hx, rfl⟩)))
  · rcases (bc' m).mp hm with (h | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
    · exact (grund E').1 m h
    · exact tr (m2 x) (Z.c _ ((bc _).mpr (.inl (.inr ⟨x, hx, rfl⟩))))
    · exact tr (m4 x) (Z.c _ ((bc _).mpr (.inr ⟨x, hx, rfl⟩)))
  · rcases (bn' m).mp hm with h | ⟨x, hx, rfl⟩
    · exact (grund E').2 m h
    · obtain ⟨-, h1, h2⟩ := Z.n _ ((bn _).mpr (.inr ⟨x, hx, rfl⟩))
      rw [(m2 x).1] at h1 h2
      rw [card_map] at h1
      exact ⟨(m2 x).2, h1, h2⟩

/-! ### The trees -/

theorem lauf_null (C : Tab) (n d ha hb hc hn : ℕ) : lauf C n d 0 ha hb hc hn = 0 := by
  cases d <;> rfl

theorem schritt_eq (C : Tab) (n d x ha hb hc hn : ℕ) :
    lauf C n (d+1) x ha hb hc hn = schritt C n (lauf C n d) x ha hb hc hn := rfl

/-- A tree that is read to its end has no colouring. -/
theorem lauf_wahr {C : Tab} {n : ℕ} (A : ∀ j < n, Aus (Zehner.code C j)) (E : Elf g) {d : ℕ} :
    ∀ {x ha hb hc hn : ℕ}, Zustand g ha hb hc hn → lauf C n d x ha hb hc hn ≠ 0 → False := by
  induction d with
  | zero => intro x ha hb hc hn _ h; exact h rfl
  | succ d ih =>
    intro x ha hb hc hn Z h
    obtain ⟨Ga, Gb, Gc, Gn⟩ := Z
    have zwei {z a b c n' a' b' c' n'' : ℕ}
        (h : lauf C n d (lauf C n d z a b c n') a' b' c' n'' ≠ 0) :
        lauf C n d z a b c n' ≠ 0 := fun e => h (by rw [e, lauf_null])
    rw [schritt_eq] at h
    simp only [schritt, wenn_eq, mit_eq] at h
    generalize Nat.div x 8 = y at h
    cases t5 : Nat.beq (Nat.mod x 8) 5 with
    | true =>
      rw [t5, Bool.cond_true] at h
      obtain ⟨p, hp, e⟩ := hol_eq (β := ℕ) neunerT (Nat.mod (Nat.div y 2) 64)
      obtain ⟨c9, hU⟩ := neuner_tab p hp
      rw [e, hU] at h
      rw [← card_menge] at c9
      cases f : Nat.beq (Nat.mod y 2) 0 with
      | true =>
        rw [f, Bool.cond_true] at h
        cases b : blatt (teile p.1) ha hb hc (Nat.mod (Nat.div y 128) 8) (Nat.div y 1024) with
        | false => rw [b] at h; exact h rfl
        | true => exact blatt_wahr E (by decide) (by decide) (by decide) Ga Gb Gc c9 b
      | false =>
        rw [f, Bool.cond_false] at h
        cases b : blatt (teile p.1) ha hc hb (Nat.mod (Nat.div y 128) 8) (Nat.div y 1024) with
        | false => rw [b] at h; exact h rfl
        | true => exact blatt_wahr E (by decide) (by decide) (by decide) Ga Gc Gb c9 b
    | false =>
    rw [t5, Bool.cond_false] at h
    obtain ⟨p, hp, e⟩ := hol_eq (β := ℕ) paarT (Nat.mod y 64)
    obtain ⟨lt, c2, hU⟩ := paar_tab p hp
    rw [← card_menge] at c2
    have T {r : Fin 3} (gt : g (menge p.1) = some r) : Treffer g r p.1 := ⟨lt, gt, .inl c2⟩
    have nz {r : Fin 3} (gt : g (menge p.1) = some r) (ne : r ≠ 2) : Nicht g (hn ||| 2^p.1) :=
      Gn.zu lt c2 fun h => ne (Option.some.inj (gt.symm.trans h))
    obtain ⟨t, gt⟩ := E.R.paare _ c2
    cases t1 : Nat.beq (Nat.mod x 8) 1 with
    | true =>
      rw [t1, Bool.cond_true, e, hU] at h
      cases b : bit hn p.1 with
      | false => rw [b] at h; exact h rfl
      | true =>
        rw [b, Bool.cond_true] at h
        rw [bit_eq] at b
        match t with
        | 0 => exact ih ⟨Ga.zu (T gt), Gb, Gc, Gn⟩ (zwei h)
        | 1 => exact ih ⟨Ga, Gb.zu (T gt), Gc, Gn⟩ h
        | 2 => exact (Gn _ b).2.2 gt
    | false =>
    rw [t1, Bool.cond_false] at h
    cases t4 : Nat.beq (Nat.mod x 8) 4 with
    | true =>
      rw [t4, Bool.cond_true] at h
      obtain ⟨p, hp, e⟩ := hol_eq (β := ℕ) viererT (Nat.mod y 512)
      obtain ⟨lt, c4, hU⟩ := vierer_tab p hp
      rw [e, hU] at h
      rw [← card_menge] at c4
      cases mo : mono ha (teile p.1 &&& zweier) with
      | false => rw [mo] at h; exact h rfl
      | true =>
        rw [mo, Bool.cond_true] at h
        have all := mono_wahr Ga mo
        obtain ⟨s, s0, gs⟩ := E.R.vierer _ c4 0 all
        match s with
        | 0 => exact s0 rfl
        | 1 => exact ih ⟨Ga, Gb.zu ⟨lt, gs, .inr ⟨s0, c4, all⟩⟩, Gc, Gn⟩ (zwei h)
        | 2 => exact ih ⟨Ga, Gb, Gc.zu ⟨lt, gs, .inr ⟨s0, c4, all⟩⟩, Gn⟩ h
    | false =>
    rw [t4, Bool.cond_false] at h
    cases t2 : Nat.beq (Nat.mod x 8) 2 with
    | true =>
      rw [t2, Bool.cond_true, e, hU] at h
      match t with
      | 0 => exact ih ⟨Ga.zu (T gt), Gb, Gc, nz gt (by decide)⟩ (zwei h)
      | 1 => exact ih ⟨Ga, Gb.zu (T gt), Gc, nz gt (by decide)⟩ h
      | 2 => exact ih ⟨Ga, Gb, Gc.zu (T gt), Gn⟩ (zwei (zwei h))
    | false =>
    rw [t2, Bool.cond_false] at h
    cases t3 : Nat.beq (Nat.mod x 8) 3 with
    | true =>
      rw [t3, Bool.cond_true, e, hU] at h
      by_cases t' : t = 2
      · subst t'
        exact ih ⟨Ga, Gb, Gc.zu (T gt), Gn⟩ (zwei h)
      · exact ih ⟨Ga, Gb, Gc, nz gt t'⟩ h
    | false =>
    rw [t3, Bool.cond_false] at h
    cases t7 : Nat.beq (Nat.mod x 8) 7 with
    | true =>
      rw [t7, Bool.cond_true] at h
      cases zi : zitat C n (Nat.mod y 32768) (Nat.mod (Nat.div y 32768) (Nat.pow 16 11))
          ha hb hc hn with
      | false => rw [zi] at h; exact h rfl
      | true => exact zitat_wahr A E ⟨Ga, Gb, Gc, Gn⟩ zi
    | false =>
    rw [t7, Bool.cond_false] at h
    cases t6 : Nat.beq (Nat.mod x 8) 6 with
    | true => rw [t6, Bool.cond_true] at h; exact klein_wahr E Ga Gb Gc Gn h
    | false => rw [t6, Bool.cond_false] at h; exact h rfl

/-- The data `x` refute pattern `n`. -/
theorem ok_wahr {C : Tab} {n x : ℕ} (A : ∀ j < n, Aus (Zehner.code C j)) (h : ok C n x = true) :
    Aus (Zehner.code C n) := by
  intro g E a b c m z Z
  unfold ok at h
  rw [Zehner.hol_code C n fun c => _] at h
  obtain ⟨Pa, Pb, Pc, Pn, Qb, Qc, li⟩ := lies_liste (Zehner.code C n)
  obtain ⟨a', b', c', n'', e2, -⟩ := li eigen 0 0 aussen innen
  rw [e2] at h z
  obtain ⟨rfl, rfl, rfl, rfl⟩ := z
  exact lauf_wahr A E Z (Nat.pos_iff_ne_zero.mp (by simpa [Nat.blt_eq] using h))

theorem folge_wahr {C : Tab} {l : List ℕ} {n : ℕ} (A : ∀ j < n, Aus (Zehner.code C j))
    (h : folge C l n = true) : ∀ j < n + l.length, Aus (Zehner.code C j) := by
  induction l generalizing n with
  | nil => exact A
  | cons x l ih =>
    change (@Bool.rec (fun _ => Bool) false (mit (Nat.succ n) (folge C l)) (ok C n x)) = true at h
    rw [wenn_eq, mit_eq, Bool.cond_false_right, Bool.and_eq_true] at h
    have := ih (n := n+1) (fun j hj => (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (A j) fun e =>
      e ▸ ok_wahr A h.1) h.2
    intro j hj
    exact this j (by rw [List.length_cons] at hj; omega)

theorem kette_wahr {C : Tab} {l : List (List ℕ)} {n : ℕ} (A : ∀ j < n, Aus (Zehner.code C j))
    (h : kette C l n) : ∀ j < n + (l.map List.length).sum, Aus (Zehner.code C j) := by
  induction l generalizing n with
  | nil => exact A
  | cons x l ih =>
    intro j hj
    exact ih (folge_wahr A h.1) h.2 j (by rw [List.map_cons, List.sum_cons] at hj; omega)

/-- The empty pattern occurs everywhere. -/
theorem anfang (E : Elf g) (h : Aus 0) : False := by
  obtain ⟨Pa, Pb, Pc, Pn, Qb, Qc, li⟩ := lies_liste 0
  refine h g E 0 0 aussen innen (by
    simp only [lies, mit_eq]; exact ⟨rfl, rfl, rfl, rfl⟩) ⟨fun m hm => by simp at hm,
    fun m hm => by simp at hm, (grund E).1, (grund E).2⟩

end Kern.Elfer
