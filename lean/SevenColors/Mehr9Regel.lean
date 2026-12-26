/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Mehr9Kopf
import SevenColors.Zehn

/-! Soundness of the checker in Mehr9Kopf.lean. -/

open Finset
namespace Kern.Neuner
open Zehner (mit bit mind hol Tab wenn_eq mit_eq bit_eq mind_wahr hol_eq bit_weg)

/-! ### Tables -/

/-- The pair with number `e`. -/
def paar (e : ℕ) : Finset (Fin 9) :=
  univ.filter fun i => i.val = ende e % 16 ∨ i.val = ende e / 16

/-- The six-set with number `t`. -/
def menge (t : ℕ) : Finset (Fin 9) := univ.filter fun i => (punkte t).testBit i = true

def voll : ℕ := 0xfffffffff

theorem voll_bit : ∀ e < 36, voll.testBit e = true := by decide +kernel

theorem paar_index : ∀ x y : Fin 9, x ≠ y → index x y < 36 ∧ paar (index x y) = {x, y} := by
  decide +kernel

theorem ende_tab : ∀ e < 36, ende e % 16 < 9 ∧ ende e / 16 < 9 ∧ ende e % 16 ≠ ende e / 16 := by
  decide +kernel

theorem paar_inj : ∀ e < 36, ∀ f < 36, paar e = paar f → e = f := by decide +kernel

theorem paar_card : ∀ e < 36, (paar e).card = 2 := by decide +kernel

theorem menge_card : ∀ t < 84, (menge t).card = 6 := by decide +kernel

theorem menge_inj : ∀ t < 84, ∀ s < 84, menge t = menge s → t = s := by decide +kernel

theorem sechs_bit : ∀ t < 84, ∀ e < 36, (sechs t).testBit e = true ↔ paar e ⊆ menge t := by
  decide +kernel

theorem sechs_lt {t e : ℕ} (h : (sechs t).testBit e = true) : e < 36 := by
  by_contra c
  have : sechs t < 2^e := lt_of_lt_of_le (Nat.mod_lt _ (by decide))
    ((by norm_num : (0x1000000000 : ℕ) = 2^36) ▸ Nat.pow_le_pow_right (by omega) (by omega))
  rw [Nat.testBit_lt_two_pow this] at h
  cases h

theorem paar_eq {e : ℕ} (h : e < 36) : ∃ x y : Fin 9, x ≠ y ∧ x.val = ende e % 16 ∧
    y.val = ende e / 16 ∧ paar e = {x, y} := by
  obtain ⟨a, b, c⟩ := ende_tab e h
  refine ⟨⟨_, a⟩, ⟨_, b⟩, fun h => c (Fin.val_eq_of_eq h), rfl, rfl, ?_⟩
  ext i
  simp [paar, Fin.ext_iff]

theorem paar_sur {X : Finset (Fin 9)} (h : X.card = 2) : ∃ e < 36, paar e = X := by
  obtain ⟨x, y, ne, rfl⟩ := card_eq_two.mp h
  exact ⟨_, paar_index x y ne⟩

/-! ### Counting bits -/

theorem bit_eins {x : ℕ} (h : x ≠ 0) :
    ∃ j, ∀ i ≠ j, x.testBit i = true → (x &&& (x-1)).testBit i = true := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rcases Nat.even_or_odd' x with ⟨m, rfl | rfl⟩
    · obtain ⟨j, hj⟩ := ih m (by omega) (by omega)
      refine ⟨j+1, fun i ne hi => ?_⟩
      cases i with
      | zero => simp at hi
      | succ i =>
        have := hj i (by omega)
        rw [Nat.testBit_and, Bool.and_eq_true] at this ⊢
        rw [Nat.testBit_succ, Nat.mul_div_cancel_left _ (by omega)] at hi
        refine ⟨by rwa [Nat.testBit_succ, Nat.mul_div_cancel_left _ (by omega)], ?_⟩
        rw [Nat.testBit_succ, (by omega : (2*m-1)/2 = m-1)]
        exact (this hi).2
    · refine ⟨0, fun i ne hi => ?_⟩
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ne
      rw [Nat.testBit_and, Bool.and_eq_true]
      refine ⟨hi, ?_⟩
      rw [Nat.testBit_succ] at hi ⊢
      rwa [(by omega : (2*m+1-1)/2 = (2*m+1)/2)]

theorem mind_viel {k x : ℕ} {S : Finset ℕ} (hS : ∀ i ∈ S, x.testBit i = true) (c : k ≤ S.card) :
    mind k x = true := by
  induction k generalizing x S with
  | zero => rfl
  | succ k ih =>
    cases x with
    | zero =>
      obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < S.card)
      simpa using hS i hi
    | succ p =>
      obtain ⟨j, hj⟩ := bit_eins (x := p+1) (by omega)
      refine ih (x := (p+1) &&& p) (S := S.erase j) (fun i hi => ?_) ?_
      · exact hj i (ne_of_mem_erase hi) (hS i (mem_of_mem_erase hi))
      · have := pred_card_le_card_erase (s := S) (a := j); omega

theorem xor_bit {c u e : ℕ} (h : (c ^^^ (c &&& u)).testBit e = true) :
    c.testBit e = true ∧ u.testBit e = false := by
  rw [Nat.testBit_xor, Nat.testBit_and] at h
  cases a : c.testBit e <;> cases b : u.testBit e <;> simp_all

theorem bit_xor {c u e : ℕ} (a : c.testBit e = true) (b : u.testBit e = false) :
    (c ^^^ (c &&& u)).testBit e = true := by
  rw [Nat.testBit_xor, Nat.testBit_and, a, b]; rfl

/-! ### Colourings -/

abbrev Farbung := Finset (Fin 9) → Option (Fin 3)

/-- The pairs of colour `r` in the set `m`. -/
def zahl (g : Farbung) (r : Fin 3) (m : ℕ) : ℕ :=
  ((range 36).filter fun e => m.testBit e = true ∧ g (paar e) = some r).card

/-- All bits of `h` are pairs of colour `r`. -/
def Hat (g : Farbung) (r : Fin 3) (h : ℕ) : Prop :=
  ∀ e, h.testBit e = true → e < 36 ∧ g (paar e) = some r

/-- The rules, and two colours have at least 13 pairs. -/
structure Neu (g : Farbung) : Prop where
  R : Regeln17 g
  a : 13 ≤ zahl g 0 voll
  b : 13 ≤ zahl g 1 voll

variable {g : Farbung}

theorem Hat.zu {r : Fin 3} {h e : ℕ} (H : Hat g r h) (lt : e < 36) (c : g (paar e) = some r) :
    Hat g r (h ||| 2^e) := by
  intro i hi
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hi
  rcases hi with hi | rfl
  · exact H i hi
  · exact ⟨lt, c⟩

theorem le_zahl {r : Fin 3} {m : ℕ} {S : Finset ℕ}
    (h : ∀ e ∈ S, e < 36 ∧ m.testBit e = true ∧ g (paar e) = some r) : S.card ≤ zahl g r m :=
  card_le_card fun e he => mem_filter.mpr ⟨mem_range.mpr (h e he).1, (h e he).2⟩

theorem Hat.mind {r : Fin 3} {h m k : ℕ} (H : Hat g r h) (c : Zehner.mind k (h &&& m) = true) :
    k ≤ zahl g r m := by
  obtain ⟨S, rfl, hS⟩ := mind_wahr c
  refine le_zahl fun e he => ?_
  have := hS e he
  rw [Nat.testBit_and, Bool.and_eq_true] at this
  exact ⟨(H e this.1).1, this.2, (H e this.1).2⟩

theorem zahl_mono {r : Fin 3} {m m' : ℕ} (h : ∀ e < 36, m.testBit e = true → m'.testBit e = true) :
    zahl g r m ≤ zahl g r m' :=
  card_le_card fun e he => by
    obtain ⟨a, b, c⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨a, h e (mem_range.mp a) b, c⟩

/-- Pairs of other colours leave less room. -/
theorem zahl_rest {r : Fin 3} {S : Finset ℕ} (h : ∀ e ∈ S, e < 36 ∧ g (paar e) ≠ some r) :
    zahl g r voll + S.card ≤ 36 := by
  rw [zahl, ← card_union_of_disjoint]
  · refine (card_le_card (union_subset (filter_subset _ _) fun e he => mem_range.mpr (h e he).1)).trans ?_
    simp
  · exact disjoint_left.mpr fun e he hs => (h e hs).2 (mem_filter.mp he).2.2

theorem zahl_rest2 {r s : Fin 3} (rs : r ≠ s) {S : Finset ℕ}
    (h : ∀ e ∈ S, e < 36 ∧ g (paar e) ≠ some r ∧ g (paar e) ≠ some s) :
    zahl g r voll + zahl g s voll + S.card ≤ 36 := by
  have k := zahl_rest (g := g) (r := r)
    (S := S ∪ (range 36).filter fun e => voll.testBit e = true ∧ g (paar e) = some s) (fun e he => by
      rcases mem_union.mp he with he | he
      · exact ⟨(h e he).1, (h e he).2.1⟩
      · obtain ⟨a, _, b⟩ := mem_filter.mp he
        exact ⟨mem_range.mp a, by rw [b]; exact fun e => rs (Option.some.inj e).symm⟩)
  rw [card_union_of_disjoint] at k
  · change zahl g r voll + (S.card + zahl g s voll) ≤ 36 at k
    omega
  · exact disjoint_left.mpr fun e he hs => (h e he).2.2 (mem_filter.mp hs).2.2

theorem gesperrt_paare {r : Fin 3} {m : ℕ} {X : Finset (Fin 9)} (h : 6 ≤ zahl g r m)
    (sub : ∀ e < 36, m.testBit e = true → paar e ⊆ X) (big : 2 < X.card) : Gesperrt246 g r X := by
  obtain ⟨F, FS, six⟩ := exists_subset_card_eq h
  have k (e) (he : e ∈ F) := mem_filter.mp (FS he)
  refine ⟨F.image paar, ?_, ?_, ?_⟩
  · rw [card_image_of_injOn, six]
    exact fun a ha b hb e => paar_inj a (mem_range.mp (k a ha).1) b (mem_range.mp (k b hb).1) e
  · intro x hx
    obtain ⟨e, he, rfl⟩ := mem_image.mp hx
    obtain ⟨a, b, c⟩ := k e he
    have a := mem_range.mp a
    have c2 := paar_card e a
    exact ⟨c, Finset.ssubset_iff_subset_ne.mpr ⟨sub e a b, fun e' => by rw [e'] at c2; omega⟩, .inl c2⟩
  · intro x hx y hy ne le
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    exact ne (eq_of_subset_of_card_le le (by
      rw [paar_card a (mem_range.mp (k a ha).1), paar_card b (mem_range.mp (k b hb).1)]))

/-- Six pairs of colour 0 and of colour 1. -/
def Bal (g : Farbung) (t : ℕ) : Prop :=
  t < 84 ∧ 6 ≤ zahl g 0 (sechs t) ∧ 6 ≤ zahl g 1 (sechs t)

theorem Bal.farbe (R : Regeln17 g) {t : ℕ} (h : Bal g t) : g (menge t) = some 2 := by
  have c := menge_card t h.1
  obtain ⟨r, r0, r1, e⟩ := R.sechser (menge t) c 0 1 (by decide)
    (gesperrt_paare h.2.1 (fun e he => (sechs_bit t h.1 e he).mp) (by omega))
    (gesperrt_paare h.2.2 (fun e he => (sechs_bit t h.1 e he).mp) (by omega))
  rw [e, (by omega : r = 2)]

/-- Balanced six-sets and pairs of colour 2 outside them are at most five. -/
theorem antikette (N : Neu g) {Z S : Finset ℕ} (hZ : ∀ t ∈ Z, Bal g t)
    (hS : ∀ e ∈ S, e < 36 ∧ g (paar e) = some 2)
    (frei : ∀ t ∈ Z, ∀ e ∈ S, (sechs t).testBit e = false) : Z.card + S.card ≤ 5 := by
  by_contra big
  obtain ⟨t, h⟩ := N.R.neuner univ (by simp)
  have p {r : Fin 3} (a : 13 ≤ zahl g r voll) : Gesperrt246 g r univ :=
    gesperrt_paare (m := voll) (by omega) (fun _ _ _ => subset_univ _) (by simp)
  match t with
  | 0 => exact h (p N.a)
  | 1 => exact h (p N.b)
  | 2 =>
    have dis : Disjoint (Z.image menge) (S.image paar) := disjoint_left.mpr fun x hx hy => by
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
      obtain ⟨e, he, e'⟩ := mem_image.mp hy
      have a := menge_card t (hZ t ht).1
      have b := paar_card e (hS e he).1
      rw [e'] at b; omega
    have c : 6 ≤ (Z.image menge ∪ S.image paar).card := by
      rw [card_union_of_disjoint dis, card_image_of_injOn, card_image_of_injOn]
      · omega
      · exact fun a ha b hb => paar_inj a (hS a ha).1 b (hS b hb).1
      · exact fun a ha b hb => menge_inj a (hZ a ha).1 b (hZ b hb).1
    obtain ⟨F, FS, six⟩ := exists_subset_card_eq c
    refine h ⟨F, six, fun x hx => ?_, fun x hx y hy ne le => ?_⟩
    · rcases mem_union.mp (FS hx) with hx | hx
      · obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
        have c := menge_card t (hZ t ht).1
        exact ⟨(hZ t ht).farbe N.R, Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun e => by
          rw [e] at c; simp at c⟩, by omega⟩
      · obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
        have c := paar_card t (hS t ht).1
        exact ⟨(hS t ht).2, Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun e => by
          rw [e] at c; simp at c⟩, by omega⟩
    · rcases mem_union.mp (FS hx) with hx | hx <;> rcases mem_union.mp (FS hy) with hy | hy <;>
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hx <;> obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
      · exact ne (eq_of_subset_of_card_le le (by
          rw [menge_card a (hZ a ha).1, menge_card b (hZ b hb).1]))
      · have := card_le_card le
        rw [menge_card a (hZ a ha).1, paar_card b (hS b hb).1] at this; omega
      · have := (sechs_bit b (hZ b hb).1 a (hS a ha).1).mpr le
        rw [frei b hb a ha] at this; cases this
      · exact ne (eq_of_subset_of_card_le le (by
          rw [paar_card a (hS a ha).1, paar_card b (hS b hb).1]))

/-! ### Renaming -/

/-- Points renamed by `σ`, colours by `τ`. -/
def wirk (σ : Equiv.Perm (Fin 9)) (τ : Equiv.Perm (Fin 3)) (g : Farbung) : Farbung :=
  fun z => (g (z.map σ.toEmbedding)).map τ

/-- The renamed pair. -/
def kante (σ : Equiv.Perm (Fin 9)) (e : ℕ) : ℕ :=
  index (σ (Fin.ofNat 9 (ende e % 16))) (σ (Fin.ofNat 9 (ende e / 16)))

theorem kante_wahr (σ : Equiv.Perm (Fin 9)) {e : ℕ} (h : e < 36) :
    kante σ e < 36 ∧ paar (kante σ e) = (paar e).map σ.toEmbedding := by
  obtain ⟨x, y, ne, hx, hy, p⟩ := paar_eq h
  have ex : Fin.ofNat 9 (ende e % 16) = x := by
    apply Fin.ext; rw [Fin.val_ofNat, ← hx, Nat.mod_eq_of_lt x.2]
  have ey : Fin.ofNat 9 (ende e / 16) = y := by
    apply Fin.ext; rw [Fin.val_ofNat, ← hy, Nat.mod_eq_of_lt y.2]
  have := paar_index (σ x) (σ y) (fun h => ne (σ.injective h))
  rw [kante, ex, ey, p, map_insert, map_singleton]
  exact this

theorem kante_inj (σ : Equiv.Perm (Fin 9)) {e f : ℕ} (he : e < 36) (hf : f < 36)
    (h : kante σ e = kante σ f) : e = f := by
  have := (kante_wahr σ he).2.symm.trans (h ▸ (kante_wahr σ hf).2)
  exact paar_inj e he f hf (map_injective _ this)

theorem wirk_paar {σ : Equiv.Perm (Fin 9)} {τ : Equiv.Perm (Fin 3)} {e : ℕ} (h : e < 36) {r : Fin 3} :
    wirk σ τ g (paar e) = some r ↔ g (paar (kante σ e)) = some (τ.symm r) := by
  rw [wirk, (kante_wahr σ h).2, Option.map_eq_some_iff]
  constructor
  · rintro ⟨a, h, rfl⟩; rw [h, τ.symm_apply_apply]
  · exact fun h => ⟨_, h, τ.apply_symm_apply r⟩

theorem zahl_wirk {σ : Equiv.Perm (Fin 9)} {τ : Equiv.Perm (Fin 3)} {r : Fin 3} {m m' : ℕ}
    (h : ∀ e < 36, m.testBit e = m'.testBit (kante σ e)) :
    zahl (wirk σ τ g) r m = zahl g (τ.symm r) m' := by
  refine card_bij (fun e _ => kante σ e) (fun e he => ?_) (fun a ha b hb e => ?_) fun f hf => ?_
  · obtain ⟨a, b, c⟩ := mem_filter.mp he
    have a := mem_range.mp a
    exact mem_filter.mpr ⟨mem_range.mpr (kante_wahr σ a).1, by rwa [← h e a], (wirk_paar a).mp c⟩
  · exact kante_inj σ (mem_range.mp (mem_filter.mp ha).1) (mem_range.mp (mem_filter.mp hb).1) e
  · obtain ⟨a, b, c⟩ := mem_filter.mp hf
    have a := mem_range.mp a
    obtain ⟨e, he, p⟩ := paar_sur (X := (paar f).map σ.symm.toEmbedding)
      (by rw [card_map, paar_card f a])
    have k : kante σ e = f := by
      obtain ⟨k1, k2⟩ := kante_wahr σ he
      refine paar_inj _ k1 f a ?_
      rw [k2, p, map_map]
      convert map_refl using 2
      ext x; simp
    exact ⟨e, mem_filter.mpr ⟨mem_range.mpr he, by rwa [h e he, k], (wirk_paar he).mpr (by rwa [k])⟩, k⟩

theorem zahl_voll {σ : Equiv.Perm (Fin 9)} {τ : Equiv.Perm (Fin 3)} {r : Fin 3} :
    zahl (wirk σ τ g) r voll = zahl g (τ.symm r) voll :=
  zahl_wirk fun e he => by rw [voll_bit e he, voll_bit _ (kante_wahr σ he).1]

theorem tau_fall {τ : Equiv.Perm (Fin 3)} (h : τ 2 = 2) :
    τ.symm 2 = 2 ∧ (τ.symm 0 = 0 ∧ τ.symm 1 = 1 ∨ τ.symm 0 = 1 ∧ τ.symm 1 = 0) := by
  revert τ; decide

theorem Neu.wirk (N : Neu g) (σ : Equiv.Perm (Fin 9)) {τ : Equiv.Perm (Fin 3)} (h : τ 2 = 2) :
    Neu (wirk σ τ g) := by
  refine ⟨N.R.umbenannt σ.toEmbedding τ, ?_, ?_⟩ <;> rw [zahl_voll] <;>
    rcases (tau_fall h).2 with ⟨a, b⟩ | ⟨a, b⟩ <;> simp only [a, b, N.a, N.b]

theorem wirk_wirk (σ σ' : Equiv.Perm (Fin 9)) (τ τ' : Equiv.Perm (Fin 3)) :
    wirk σ' τ' (wirk σ τ g) = wirk (σ'.trans σ) (τ.trans τ') g := by
  funext z
  simp only [wirk, Option.map_map, map_map]
  rfl

/-! ### Patterns -/

/-- Colour of pair `e` in the pattern. -/
def ton (p : ℕ × ℕ) (e : ℕ) : Fin 3 :=
  if p.1.testBit e = true then 0 else if p.2.testBit e = true then 1 else 2

/-- The first `n` pairs are coloured as in the pattern. -/
def Vor (n : ℕ) (g : Farbung) (p : ℕ × ℕ) : Prop := ∀ e < n, g (paar e) = some (ton p e)

/-- Pattern `j` of a table. -/
noncomputable def ein (C : Tab) (j : ℕ) : ℕ × ℕ := hol C j Prod.mk

theorem hol_ein {β : Type} (C : Tab) (j : ℕ) (f : ℕ → ℕ → β) :
    hol C j f = f (ein C j).1 (ein C j).2 := by
  induction C generalizing j with
  | b m U => rfl
  | k l r il ir =>
    have e {γ : Type} (f : ℕ → ℕ → γ) : hol (.k l r) j f = @Nat.rec (fun _ => γ)
      (hol l (Nat.div j 2) f) (fun _ _ => hol r (Nat.div j 2) f) (Nat.mod j 2) := rfl
    unfold ein
    rw [e, e]
    cases Nat.mod j 2 with
    | zero => exact il _
    | succ a => exact ir _

/-- The exception: two points of B-degree eight, colour 2 is a triangle and two single pairs. -/
def Ausnahme (g : Farbung) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 9)) (τ : Equiv.Perm (Fin 3)), τ 2 = 2 ∧ Vor 36 (wirk σ τ g) (ein tN 0)

theorem Ausnahme.wirk {σ : Equiv.Perm (Fin 9)} {τ : Equiv.Perm (Fin 3)} (h : τ 2 = 2)
    (A : Ausnahme (wirk σ τ g)) : Ausnahme g := by
  obtain ⟨σ', τ', h', V⟩ := A
  rw [wirk_wirk] at V
  exact ⟨_, _, by rw [Equiv.trans_apply, h, h'], V⟩

/-- The colourings that a tree with side conditions `P` refutes. -/
structure Zul (P : Par) (g : Farbung) : Prop where
  N : Neu g
  aus : ¬ Ausnahme g
  x : zahl g 1 P.mx ≤ 5
  y : zahl g 0 P.my ≤ 5
  w : zahl g 2 P.mw ≤ P.k
  lo : P.lo ≤ zahl g 2 voll
  hi : zahl g 2 voll ≤ P.hi

/-- `σ` is the renaming `q`. -/
def Ist (q : ℕ) (σ : Equiv.Perm (Fin 9)) : Prop := ∀ i : Fin 9, (σ i).val = stelle q i

def tau (f : ℕ) : Equiv.Perm (Fin 3) := if f = 0 then Equiv.refl _ else Equiv.swap 0 1

theorem tau_zwei (f : ℕ) : tau f 2 = 2 := by unfold tau; split <;> decide

/-- What a reference may use. -/
def Darf (C : Tab) (cz n : ℕ) (P : Par) (g : Farbung) : Prop :=
  ∀ j < cz, ∀ q f σ, Ist q σ → q / 16^P.s = (if f = 0 then P.f0 else P.f1) →
    ¬ Vor n (wirk σ (tau f) g) (ein C j)

theorem umb_wahr {q : ℕ} (h : umb q = true) : ∃ σ, Ist q σ := by
  have key : ∀ a < 9, ∃ i : Fin 9, stelle q i = a := by
    intro a ha
    have e := Nat.eq_of_beq_eq_true h
    have t := congrArg (Nat.testBit · a) e
    simp only [Nat.lor_eq] at t
    have r : (511 : ℕ).testBit a = true := (by decide : ∀ a < 9, (511 : ℕ).testBit a = true) a ha
    simp only [Nat.testBit_or, Nat.pow_eq, Nat.testBit_two_pow, r, Bool.or_eq_true, decide_eq_true_eq] at t
    rcases t with ((((t | t) | (t | t)) | ((t | t) | (t | t))) | t)
    exacts [⟨0, t⟩, ⟨1, t⟩, ⟨2, t⟩, ⟨3, t⟩, ⟨4, t⟩, ⟨5, t⟩, ⟨6, t⟩, ⟨7, t⟩, ⟨8, t⟩]
  choose i hi using fun a : Fin 9 => key a a.2
  have inj : Function.Injective i := fun a b e => Fin.ext (by rw [← hi a, ← hi b, e])
  have sur := Finite.injective_iff_surjective.mp inj
  have lt (k : Fin 9) : stelle q k < 9 := by
    obtain ⟨a, rfl⟩ := sur k; rw [hi]; exact a.2
  have inj' : Function.Injective fun k : Fin 9 => (⟨stelle q k, lt k⟩ : Fin 9) := fun k l e => by
    obtain ⟨a, rfl⟩ := sur k
    obtain ⟨b, rfl⟩ := sur l
    have := congrArg Fin.val e
    dsimp only at this
    rw [hi, hi] at this
    rw [Fin.ext this]
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj'), fun _ => rfl⟩

theorem bild_eq {q : ℕ} {σ : Equiv.Perm (Fin 9)} (h : Ist q σ) {e : ℕ} (he : e < 36) :
    bild q e = kante σ e := by
  obtain ⟨a, b, _⟩ := ende_tab e he
  have k (i) (hi : i < 9) : (σ (Fin.ofNat 9 i)).val = stelle q i := by
    rw [h, Fin.val_ofNat, Nat.mod_eq_of_lt hi]
  unfold bild kante
  rw [mit_eq, k _ a, k _ b]
  rfl

theorem farbe_eq (p : ℕ × ℕ) (e x y z : ℕ) :
    farbe p.1 p.2 e x y z = if ton p e = 0 then x else if ton p e = 1 then y else z := by
  unfold farbe ton
  rw [wenn_eq, wenn_eq, bit_eq, bit_eq]
  cases p.1.testBit e <;> cases p.2.testBit e <;> rfl

theorem passt_wahr {q : ℕ} {p : ℕ × ℕ} {a b c n : ℕ} (h : passt q p.1 p.2 a b c n = true) :
    ∀ e < n, (farbe p.1 p.2 e a b c).testBit (bild q e) = true := by
  induction n with
  | zero => intro e he; omega
  | succ n ih =>
    change (@Bool.rec (fun _ => Bool) false (passt q p.1 p.2 a b c n)
      (bit (farbe p.1 p.2 n a b c) (bild q n))) = true at h
    rw [wenn_eq, bit_eq, Bool.cond_false_right, Bool.and_eq_true] at h
    intro e he
    rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | rfl
    · exact ih h.2 e he
    · exact h.1

theorem zitat_wahr {C : Tab} {cz n f j q a b c : ℕ} {P : Par} (hn : n ≤ 36) (D : Darf C cz n P g)
    (A : Hat g 0 a) (B : Hat g 1 b) (E : Hat g 2 c) (h : zitat C cz n P f j q a b c = true) : False := by
  unfold zitat at h
  rw [hol_ein C j fun ma mb => _] at h
  simp only [wenn_eq, Bool.cond_false_right, Bool.and_eq_true] at h
  obtain ⟨jn, u, s, h⟩ := h
  obtain ⟨σ, hσ⟩ := umb_wahr u
  have fz : (Nat.beq f 0 = true) = (f = 0) := by simp
  refine D j (by simpa [Nat.blt_eq] using jn) q f σ hσ ?_ fun e he => ?_
  · have := Nat.eq_of_beq_eq_true s
    by_cases f0 : f = 0
    · subst f0; exact this
    · rw [ite_eq_right f0]
      cases c : Nat.beq f 0 with
      | true => rw [fz] at c; exact absurd c f0
      | false => rw [c] at this; exact this
  · have he' : e < 36 := by omega
    rw [wirk_paar he', ← bild_eq hσ he']
    by_cases f0 : f = 0
    · subst f0
      have k := passt_wahr h e he
      rw [farbe_eq] at k
      generalize ton (ein C j) e = t at k ⊢
      match t with
      | 0 => exact (A _ k).2
      | 1 => exact (B _ k).2
      | 2 => exact (E _ k).2
    · have c' : Nat.beq f 0 = false := by
        cases c : Nat.beq f 0 with
        | true => rw [fz] at c; exact absurd c f0
        | false => rfl
      rw [c'] at h
      have k := passt_wahr h e he
      rw [farbe_eq] at k
      rw [tau, ite_eq_right f0]
      generalize ton (ein C j) e = t at k ⊢
      match t with
      | 0 => exact (B _ k).2
      | 1 => exact (A _ k).2
      | 2 => exact (E _ k).2

/-! ### Leaves -/

theorem Hat.oder {r s t : Fin 3} {a b : ℕ} (A : Hat g r a) (B : Hat g s b) (rt : r ≠ t) (st : s ≠ t)
    {e : ℕ} (h : (a ||| b).testBit e = true) : e < 36 ∧ g (paar e) ≠ some t := by
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with h | h
  · exact ⟨(A e h).1, by rw [(A e h).2]; exact fun e => rt (Option.some.inj e)⟩
  · exact ⟨(B e h).1, by rw [(B e h).2]; exact fun e => st (Option.some.inj e)⟩

theorem zaehl_wahr {P : Par} (Z : Zul P g) {a b c i : ℕ} (A : Hat g 0 a) (B : Hat g 1 b)
    (E : Hat g 2 c) (h : zaehl P a b c i = true) : False := by
  have ha := Z.N.a
  have hb := Z.N.b
  have lo := Z.lo
  unfold zaehl at h
  simp only [wenn_eq] at h
  cases h4 : Nat.ble 4 i with
  | true =>
    rw [h4, Bool.cond_true] at h
    cases h6 : Nat.ble 6 i with
    | true =>
      rw [h6, Bool.cond_true] at h
      cases h7 : Nat.beq i 6 with
      | true =>
        rw [h7] at h
        obtain ⟨S, cS, hS⟩ := mind_wahr h
        have := zahl_rest2 (g := g) (r := 0) (s := 2) (by decide) (S := S) fun e he => by
          obtain ⟨x, y⟩ := B e (hS e he); rw [y]; exact ⟨x, by decide, by decide⟩
        rw [cS, Nat.sub_eq] at this; omega
      | false =>
        rw [h7] at h
        obtain ⟨S, cS, hS⟩ := mind_wahr h
        have := zahl_rest2 (g := g) (r := 1) (s := 2) (by decide) (S := S) fun e he => by
          obtain ⟨x, y⟩ := A e (hS e he); rw [y]; exact ⟨x, by decide, by decide⟩
        rw [cS, Nat.sub_eq] at this; omega
    | false =>
      rw [h6, Bool.cond_false] at h
      cases h7 : Nat.beq i 4 with
      | true =>
        rw [h7] at h
        obtain ⟨S, cS, hS⟩ := mind_wahr h
        have := zahl_rest (g := g) (r := 0) (S := S)
          fun e he => E.oder B (by decide) (by decide) (hS e he)
        omega
      | false =>
        rw [h7] at h
        obtain ⟨S, cS, hS⟩ := mind_wahr h
        have := zahl_rest (g := g) (r := 1) (S := S)
          fun e he => E.oder A (by decide) (by decide) (hS e he)
        omega
  | false =>
    rw [h4, Bool.cond_false] at h
    cases h6 : Nat.ble 2 i with
    | true =>
      rw [h6, Bool.cond_true] at h
      cases h7 : Nat.beq i 2 with
      | true =>
        rw [h7, Bool.cond_true] at h
        have := E.mind h
        have := Z.w
        omega
      | false =>
        rw [h7, Bool.cond_false] at h
        obtain ⟨S, cS, hS⟩ := mind_wahr h
        have := le_zahl (g := g) (r := 2) (m := voll) (S := S) fun e he =>
          ⟨(E e (hS e he)).1, voll_bit e (E e (hS e he)).1, (E e (hS e he)).2⟩
        have := Z.hi
        omega
    | false =>
      rw [h6, Bool.cond_false] at h
      cases h7 : Nat.beq i 0 with
      | true =>
        rw [h7] at h
        have := B.mind h
        have := Z.x
        omega
      | false =>
        rw [h7] at h
        have := A.mind h
        have := Z.y
        omega

theorem balance_wahr {a b : ℕ} (A : Hat g 0 a) (B : Hat g 1 b) {f : ℕ → Bool} {k : ℕ} :
    ∀ {y v u : ℕ}, balance a b f k y v u = true → ∃ (Z : Finset ℕ) (w : ℕ), Z.card = k ∧
      (∀ t ∈ Z, v ≤ t ∧ Bal g t) ∧ f w = true ∧ (∀ e, u.testBit e = true → w.testBit e = true) ∧
      ∀ t ∈ Z, ∀ e, (sechs t).testBit e = true → w.testBit e = true := by
  induction k with
  | zero => intro y v u h; exact ⟨∅, u, rfl, by simp, h, fun _ h => h, by simp⟩
  | succ k ih =>
    intro y v u h
    have e : balance a b f (k+1) y v u = mit (Nat.mod y 128) (fun t =>
      @Bool.rec (fun _ => Bool) false (@Bool.rec (fun _ => Bool) false
      (mit (sechs t) fun U => @Bool.rec (fun _ => Bool) false (@Bool.rec (fun _ => Bool) false
        (mit (Nat.div y 128) fun y => mit (Nat.lor u U) fun u => balance a b f k y (Nat.succ t) u)
        (mind 6 (Nat.land b U))) (mind 6 (Nat.land a U))) (Nat.blt t 84)) (Nat.ble v t)) := rfl
    rw [e] at h
    simp only [wenn_eq, mit_eq, Bool.cond_false_right, Bool.and_eq_true] at h
    obtain ⟨vt, lt, ma, mb, h⟩ := h
    obtain ⟨Z, w, cZ, hZ, fw, uw, Zw⟩ := ih h
    have vt : v ≤ Nat.mod y 128 := Nat.le_of_ble_eq_true vt
    have lt : Nat.mod y 128 < 84 := by simpa [Nat.blt_eq] using lt
    refine ⟨insert (Nat.mod y 128) Z, w, ?_, ?_, fw, fun e he => uw e ?_, ?_⟩
    · rw [card_insert_of_notMem fun m => ?_, cZ]
      have := (hZ _ m).1; omega
    · intro t ht
      rcases mem_insert.mp ht with rfl | ht
      · exact ⟨vt, lt, A.mind ma, B.mind mb⟩
      · exact ⟨by have := (hZ t ht).1; omega, (hZ t ht).2⟩
    · change (u ||| sechs (Nat.mod y 128)).testBit e = true
      rw [Nat.testBit_or, he]; rfl
    · intro t ht e he
      rcases mem_insert.mp ht with rfl | ht
      · refine uw e ?_
        change (u ||| sechs (Nat.mod y 128)).testBit e = true
        rw [Nat.testBit_or, he, Bool.or_true]
      · exact Zw t ht e he

theorem blatt_wahr {P : Par} (Z : Zul P g) {a b c k w y : ℕ} (A : Hat g 0 a) (B : Hat g 1 b)
    (E : Hat g 2 c) (h : balance a b (aussen P a b c k w) k y 0 0 = true) : False := by
  obtain ⟨T, u, cT, hT, h, _, hu⟩ := balance_wahr A B h
  unfold aussen at h
  simp only [wenn_eq] at h
  cases h0 : Nat.beq w 0 with
  | true =>
    rw [h0, Bool.cond_true] at h
    obtain ⟨S, cS, hS⟩ := mind_wahr h
    have := antikette Z.N (Z := T) (S := S) (fun t ht => (hT t ht).2)
      (fun e he => E e (xor_bit (hS e he)).1) fun t ht e he => by
        cases m : (sechs t).testBit e with
        | false => rfl
        | true => rw [← (xor_bit (hS e he)).2, hu t ht e m]
    rw [cS, Nat.sub_eq] at this
    omega
  | false =>
    rw [h0, Bool.cond_false] at h
    cases m : mind (Nat.sub (Nat.add P.lo k) 5) (Nat.xor u (Nat.land u (Nat.lor a b))) with
    | true => rw [m] at h; cases h
    | false =>
      let S := (range 36).filter fun e => u.testBit e = false ∧ g (paar e) = some 2
      let S' := (range 36).filter fun e => u.testBit e = true ∧ g (paar e) = some 2
      have k1 := antikette Z.N (Z := T) (S := S) (fun t ht => (hT t ht).2)
        (fun e he => ⟨mem_range.mp (mem_filter.mp he).1, (mem_filter.mp he).2.2⟩) fun t ht e he => by
          cases m : (sechs t).testBit e with
          | false => rfl
          | true => rw [← (mem_filter.mp he).2.1, hu t ht e m]
      have k2 : zahl g 2 voll ≤ S.card + S'.card := by
        refine (card_le_card fun e he => ?_).trans (card_union_le S S')
        obtain ⟨a, _, b⟩ := mem_filter.mp he
        cases m : u.testBit e with
        | false => exact mem_union_left _ (mem_filter.mpr ⟨a, m, b⟩)
        | true => exact mem_union_right _ (mem_filter.mpr ⟨a, m, b⟩)
      have k3 : S'.card < P.lo + k - 5 := by
        by_contra big
        refine Bool.noConfusion (m.symm.trans (mind_viel (S := S') (fun e he => ?_) (not_lt.mp big)))
        · obtain ⟨_, a', b'⟩ := mem_filter.mp he
          refine bit_xor a' ?_
          cases o : (Nat.lor a b).testBit e with
          | false => rfl
          | true => exact absurd b' (A.oder B (by decide) (by decide) o).2
      have := Z.lo
      omega

/-! ### Trees -/

variable {C : Tab} {cz n : ℕ} {P : Par}

theorem lauf_null (d a b c : ℕ) : lauf C cz n P d 0 a b c = 0 := by cases d <;> rfl

theorem schritt_eq (d x a b c : ℕ) :
    lauf C cz n P (d+1) x a b c = schritt C cz n P (lauf C cz n P d) x a b c := rfl

theorem lauf_wahr (Z : Zul P g) (hn : n ≤ 36) (D : Darf C cz n P g) {d : ℕ} :
    ∀ {x a b c : ℕ}, Hat g 0 a → Hat g 1 b → Hat g 2 c → lauf C cz n P d x a b c ≠ 0 → False := by
  induction d with
  | zero => intro x a b c _ _ _ h; exact h rfl
  | succ d ih =>
    intro x a b c A B E h
    have zwei {z a0 a1 a2 b0 b1 b2 : ℕ}
        (h : lauf C cz n P d (lauf C cz n P d z a0 a1 a2) b0 b1 b2 ≠ 0) :
        lauf C cz n P d z a0 a1 a2 ≠ 0 := fun e => h (by rw [e, lauf_null])
    rw [schritt_eq] at h
    simp only [schritt, wenn_eq, mit_eq] at h
    cases t3 : Nat.beq (Nat.mod x 8) 3 with
    | true =>
      rw [t3, Bool.cond_true] at h
      cases m : balance a b (aussen P a b c (Nat.mod (Nat.div x 8) 8)
          (Nat.mod (Nat.div (Nat.div x 8) 8) 2)) (Nat.mod (Nat.div x 8) 8)
          (Nat.div (Nat.div x 8) 16) 0 0 with
      | false => rw [m] at h; exact h rfl
      | true => exact blatt_wahr Z A B E m
    | false =>
    rw [t3, Bool.cond_false] at h
    cases t2 : Nat.beq (Nat.mod x 8) 2 with
    | true =>
      rw [t2, Bool.cond_true] at h
      cases m : zaehl P a b c (Nat.mod (Nat.div x 8) 8) with
      | false => rw [m] at h; exact h rfl
      | true => exact zaehl_wahr Z A B E m
    | false =>
    rw [t2, Bool.cond_false] at h
    cases t1 : Nat.beq (Nat.mod x 8) 1 with
    | true =>
      rw [t1, Bool.cond_true] at h
      cases lt : Nat.blt (Nat.mod (Nat.div x 8) 64) 36 with
      | false => rw [lt] at h; exact h rfl
      | true =>
        rw [lt, Bool.cond_true] at h
        have lt : Nat.mod (Nat.div x 8) 64 < 36 := by simpa [Nat.blt_eq] using lt
        obtain ⟨t, gt⟩ := Z.N.R.paare _ (paar_card _ lt)
        match t with
        | 0 => exact ih (A.zu lt gt) B E (zwei (zwei h))
        | 1 => exact ih A (B.zu lt gt) E (zwei h)
        | 2 => exact ih A B (E.zu lt gt) h
    | false =>
    rw [t1, Bool.cond_false] at h
    cases t4 : Nat.beq (Nat.mod x 8) 4 with
    | true =>
      rw [t4, Bool.cond_true] at h
      cases m : zitat C cz n P (Nat.mod (Nat.div x 8) 2) (Nat.mod (Nat.div (Nat.div x 8) 2) 4096)
          (Nat.mod (Nat.div (Nat.div x 8) 8192) 0x1000000000) a b c with
      | false => rw [m] at h; exact h rfl
      | true => exact zitat_wahr hn D A B E m
    | false =>
    rw [t4, Bool.cond_false] at h
    cases t5 : Nat.beq (Nat.mod x 8) 5 with
    | true =>
      rw [t5, Bool.cond_true] at h
      cases m : mind (Nat.sub 37 P.lo) (Nat.lor a b) with
      | false => rw [m] at h; exact h rfl
      | true =>
        obtain ⟨S, cS, hS⟩ := mind_wahr m
        have := zahl_rest (g := g) (r := 2) (S := S)
          fun e he => A.oder B (by decide) (by decide) (hS e he)
        rw [cS, Nat.sub_eq] at this
        have := Z.lo
        omega
    | false => rw [t5] at h; exact h rfl

theorem ton_num : ∀ t i : Fin 3, (if t = 0 then 0 else if t = 1 then 1 else 2) = i.val → t = i := by
  decide

theorem anfang_wahr {p : ℕ × ℕ} {m : ℕ} (hm : m ≤ 36) (V : Vor m g p) (i : Fin 3) :
    Hat g i (anfang p.1 p.2 i m) := by
  induction m with
  | zero => intro e he; simp [anfang] at he
  | succ m ih =>
    have ih := ih (by omega) fun e he => V e (by omega)
    have e : anfang p.1 p.2 i (m+1) = @Bool.rec (fun _ => ℕ) (anfang p.1 p.2 i m)
      (anfang p.1 p.2 i m ||| 2^m) (Nat.beq (farbe p.1 p.2 m 0 1 2) i) := rfl
    rw [e, wenn_eq]
    cases c : Nat.beq (farbe p.1 p.2 m 0 1 2) i with
    | false => exact ih
    | true =>
      refine ih.zu (by omega) ?_
      rw [V m (by omega)]
      have c := Nat.eq_of_beq_eq_true c
      rw [farbe_eq] at c
      exact congrArg some (ton_num _ _ c)

theorem ok_wahr {T : Tab} {m x i : ℕ} (hn : n ≤ 36) (hm : m ≤ 36) (h : ok T C cz n m P x i = true)
    (Z : Zul P g) (D : Darf C cz n P g) : ¬ Vor m g (ein T i) := by
  intro V
  unfold ok at h
  rw [hol_ein T i fun ma mb => _] at h
  simp only [mit_eq] at h
  exact lauf_wahr Z hn D (anfang_wahr hm V 0) (anfang_wahr hm V 1) (anfang_wahr hm V 2)
    (Nat.pos_iff_ne_zero.mp (by simpa [Nat.blt_eq] using h))

/-- Pattern `i` does not occur under the side conditions. -/
def Weg (T C : Tab) (cz n m : ℕ) (P : Par) (i : ℕ) : Prop :=
  ∀ g, Zul P g → Darf C cz n P g → ¬ Vor m g (ein T i)

theorem folge_wahr {T : Tab} {m : ℕ} (hn : n ≤ 36) (hm : m ≤ 36) {l : List ℕ} {i : ℕ}
    (h : folge T C cz n m P l i = true) (k : ℕ) (e : i + l.length = k) :
    ∀ j < k, i ≤ j → Weg T C cz n m P j := by
  induction l generalizing i with
  | nil => intro j a b; simp at e; omega
  | cons x l ih =>
    change (@Bool.rec (fun _ => Bool) false (mit (Nat.succ i) (folge T C cz n m P l))
      (ok T C cz n m P x i)) = true at h
    rw [wenn_eq, mit_eq, Bool.cond_false_right, Bool.and_eq_true] at h
    intro j jk ij
    rcases Nat.eq_or_lt_of_le ij with rfl | ij
    · exact fun g Z D => ok_wahr hn hm h.1 Z D
    · exact ih h.2 (by rw [List.length_cons] at e; omega) j jk ij

end Kern.Neuner
