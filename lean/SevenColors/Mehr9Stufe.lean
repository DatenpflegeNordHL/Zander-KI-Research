/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Mehr9Alle

/-! From the trees to one statement: there is no mixed seven-set with at most two pairs of colour 2. -/

open Finset
namespace Kern.Neuner

variable {g : Farbung}

theorem zahl_null (r : Fin 3) : zahl g r 0 = 0 := by simp [zahl]

/-- `m` consists of the pairs in `X`. -/
def Auf (m : ℕ) (X : Finset (Fin 9)) : Prop := ∀ e < 36, m.testBit e = true ↔ paar e ⊆ X

theorem zahl_auf {σ : Equiv.Perm (Fin 9)} {τ : Equiv.Perm (Fin 3)} {r : Fin 3} {m m' : ℕ}
    {X X' : Finset (Fin 9)} (h : Auf m X) (h' : Auf m' X') (e : X.map σ.toEmbedding = X') :
    zahl (wirk σ τ g) r m = zahl g (τ.symm r) m' :=
  zahl_wirk fun f hf => by
    have k := kante_wahr σ hf
    rw [Bool.eq_iff_iff, h f hf, h' _ k.1, k.2, ← e, map_subset_map]

def frei (lo hi : ℕ) : Par := ⟨0, 0, 0, 0, lo, hi, 9, 0, 0⟩

theorem Zul.frei {P : Par} (Z : Zul P g) : Zul (frei P.lo P.hi) g :=
  ⟨Z.N, Z.aus, by rw [Neuner.frei, zahl_null]; omega, by rw [Neuner.frei, zahl_null]; omega,
    by rw [Neuner.frei, zahl_null], Z.lo, Z.hi⟩

theorem Zul.wirk {lo hi : ℕ} (Z : Zul (Neuner.frei lo hi) g) (σ : Equiv.Perm (Fin 9)) {τ : Equiv.Perm (Fin 3)}
    (h : τ 2 = 2) : Zul (Neuner.frei lo hi) (wirk σ τ g) := by
  have c := (tau_fall h).1
  refine ⟨Z.N.wirk σ h, fun A => Z.aus (A.wirk h), ?_, ?_, ?_, ?_, ?_⟩
  · rw [Neuner.frei, zahl_null]; omega
  · rw [Neuner.frei, zahl_null]; omega
  · rw [Neuner.frei, zahl_null]
  · rw [zahl_voll, c]; exact Z.lo
  · rw [zahl_voll, c]; exact Z.hi

/-- Eight points. -/
theorem stufeA {T : Zehner.Tab} {cA lo hi : ℕ} (hA : ∀ j < cA, Weg T tN 1 36 28 (frei lo hi) j)
    (Z : Zul (frei lo hi) g) : ∀ j < cA, ¬ Vor 28 g (ein T j) := fun j hj =>
  hA j hj g Z fun i hi _ f σ _ _ V => Z.aus ⟨σ, tau f, tau_zwei f, by
    rwa [(by omega : i = 0)] at V⟩

def E7 : ℕ := pW.mw
def E8 : ℕ := pS0.mw
/-- The pairs of all points but 7. -/
def E8' : ℕ := 0x7f01fffff

theorem auf7 : Auf E7 (univ \ {7, 8}) := by unfold Auf; decide +kernel
theorem auf8 : Auf E8 (univ \ {8}) := by unfold Auf; decide +kernel
theorem auf8' : Auf E8' (univ \ {7}) := by unfold Auf; decide +kernel
theorem aufX : Auf pW.mx (univ \ {6, 7, 8}) := by unfold Auf; decide +kernel
theorem aufY : Auf pW.my (univ \ {5, 7, 8}) := by unfold Auf; decide +kernel

theorem acht_sum : zahl g 2 E8 + zahl g 2 E8' ≤ zahl g 2 voll + zahl g 2 E7 := by
  unfold zahl
  rw [← card_union_add_card_inter]
  refine Nat.add_le_add (card_le_card fun e he => ?_) (card_le_card fun e he => ?_)
  · rcases mem_union.mp he with he | he <;> obtain ⟨a, _, b⟩ := mem_filter.mp he <;>
      exact mem_filter.mpr ⟨a, voll_bit e (mem_range.mp a), b⟩
  · obtain ⟨h, h'⟩ := mem_inter.mp he
    obtain ⟨a, b, c⟩ := mem_filter.mp h
    obtain ⟨_, b', _⟩ := mem_filter.mp h'
    have := (by decide +kernel : ∀ e < 36, E8.testBit e = true → E8'.testBit e = true →
      E7.testBit e = true) e (mem_range.mp a) b b'
    exact mem_filter.mpr ⟨a, this, c⟩

def achtP (k lo hi : ℕ) : Par := ⟨0, 0, E8, k, lo, hi, 9, 0, 0⟩

/-- Seven points: the eighth is the one of the two with fewer pairs of colour 2. -/
theorem stufeS {T T' : Zehner.Tab} {cA cS k lo hi : ℕ} (A : ∀ g, Zul (frei lo hi) g → ∀ j < cA, ¬ Vor 28 g (ein T' j))
    (hS : ∀ j < cS, Weg T T' cA 28 21 (achtP k lo hi) j) (hk : hi < 2*k)
    (Z : Zul (frei lo hi) g) (c7 : zahl g 2 E7 ≤ 2) : ∀ j < cS, ¬ Vor 21 g (ein T j) := by
  intro j hj V
  have key (g) (Z : Zul (frei lo hi) g) (c8 : zahl g 2 E8 ≤ k) : ¬ Vor 21 g (ein T j) :=
    hS j hj g ⟨Z.N, Z.aus, Z.x, Z.y, c8, Z.lo, Z.hi⟩ fun i hi _ f σ _ _ =>
      A _ (Z.wirk σ (tau_zwei f)) i hi
  by_cases c8 : zahl g 2 E8 ≤ k
  · exact key g Z c8 V
  · have s := acht_sum (g := g)
    have h := Z.hi
    change zahl g 2 voll ≤ hi at h
    refine key _ (Z.wirk (Equiv.swap 7 8) (τ := Equiv.refl _) rfl) ?_ fun e he => ?_
    · rw [zahl_auf auf8 auf8' (by decide +kernel)]
      change zahl g 2 E8' ≤ k
      omega
    · rw [wirk_paar (by omega), (by decide +kernel : ∀ e < 21, kante (Equiv.swap 7 8) e = e) e he]
      exact V e he

theorem ziffer {q s i : ℕ} (w : ℕ) (h : q / 16^s = w) : stelle q (s+i) = w / 16^i % 16 := by
  change q / 16^(s+i) % 16 = _
  rw [pow_add, ← Nat.div_div_eq_div_mul, h]

theorem map_ohne {σ : Equiv.Perm (Fin 9)} (X : Finset (Fin 9)) :
    (univ \ X).map σ.toEmbedding = univ \ X.map σ.toEmbedding := by
  ext i
  simp only [mem_map_equiv, mem_sdiff, mem_univ, true_and]

def siebenP (lo hi : ℕ) : Par := ⟨pW.mx, pW.my, E7, 2, lo, hi, 7, 0x87, 0x87⟩

/-- Five points of a mixed seven-set. -/
theorem stufeF {T' : Zehner.Tab} {cS lo hi : ℕ}
    (S : ∀ g, Zul (frei lo hi) g → zahl g 2 E7 ≤ 2 → ∀ j < cS, ¬ Vor 21 g (ein T' j))
    (hF : ∀ j < 70, Weg tF T' cS 21 10 (siebenP lo hi) j) (Z : Zul (siebenP lo hi) g) :
    ∀ j < 70, ¬ Vor 10 g (ein tF j) := fun j hj =>
  hF j hj g Z fun i hi q f σ hq w => by
    have w : q / 16^7 = 0x87 := w.trans (ite_self _)
    have a : σ 7 = 7 := Fin.ext (by rw [hq]; exact ziffer (i := 0) _ w)
    have b : σ 8 = 8 := Fin.ext (by rw [hq]; exact ziffer (i := 1) _ w)
    refine S _ (Z.frei.wirk σ (tau_zwei f)) ?_ i hi
    rw [zahl_auf auf7 auf7 (by rw [map_ohne, map_insert, map_singleton]; simp [a, b]),
      (tau_fall (tau_zwei f)).1]
    exact Z.w

theorem alleF0 (Z : Zul (siebenP 0 3) g) : ∀ j < 70, ¬ Vor 10 g (ein tF j) :=
  stufeF (fun _ Z => stufeS (fun _ Z => stufeA wegA0 Z) wegS0 (by decide) Z) wegF0 Z
theorem alleF4 (Z : Zul (siebenP 4 4) g) : ∀ j < 70, ¬ Vor 10 g (ein tF j) :=
  stufeF (fun _ Z => stufeS (fun _ Z => stufeA wegA4 Z) wegS4 (by decide) Z) wegF4 Z
theorem alleF5 (Z : Zul (siebenP 5 5) g) : ∀ j < 70, ¬ Vor 10 g (ein tF j) :=
  stufeF (fun _ Z => stufeS (fun _ Z => stufeA wegA5 Z) wegS5 (by decide) Z) wegF5 Z

theorem Neu.c (N : Neu g) : zahl g 2 voll ≤ 5 := by
  have := antikette N (Z := ∅) (S := (range 36).filter fun e => voll.testBit e = true ∧ g (paar e) = some 2)
    (by simp) (fun e he => ⟨mem_range.mp (mem_filter.mp he).1, (mem_filter.mp he).2.2⟩) (by simp)
  rwa [card_empty, zero_add] at this

theorem wechsel (Z : Zul pW g) {q f : ℕ} {σ : Equiv.Perm (Fin 9)} (hq : Ist q σ)
    (h : q / 16^pW.s = if f = 0 then pW.f0 else pW.f1) : Zul pW (wirk σ (tau f) g) := by
  obtain ⟨N, aus, x, y, w, _, _⟩ := Z
  have t := (tau_fall (tau_zwei f)).1
  have w : zahl g 2 E7 ≤ 2 := w
  have key : zahl (wirk σ (tau f) g) 1 pW.mx ≤ 5 ∧ zahl (wirk σ (tau f) g) 0 pW.my ≤ 5 ∧
      zahl (wirk σ (tau f) g) 2 E7 ≤ 2 := by
    by_cases f0 : f = 0
    · subst f0
      have h : q / 16^5 = 0x8765 := h
      have a : σ 5 = 5 := Fin.ext (by rw [hq]; exact ziffer (i := 0) _ h)
      have b : σ 6 = 6 := Fin.ext (by rw [hq]; exact ziffer (i := 1) _ h)
      have c : σ 7 = 7 := Fin.ext (by rw [hq]; exact ziffer (i := 2) _ h)
      have d : σ 8 = 8 := Fin.ext (by rw [hq]; exact ziffer (i := 3) _ h)
      refine ⟨?_, ?_, ?_⟩
      · rw [zahl_auf aufX aufX (by simp only [map_ohne, map_insert, map_singleton]; simp [b, c, d])]; exact x
      · rw [zahl_auf aufY aufY (by simp only [map_ohne, map_insert, map_singleton]; simp [a, c, d])]; exact y
      · rw [zahl_auf auf7 auf7 (by simp only [map_ohne, map_insert, map_singleton]; simp [c, d])]; exact w
    · rw [ite_eq_right f0] at h
      have h : q / 16^5 = 0x8756 := h
      have a : σ 5 = 6 := Fin.ext (by rw [hq]; exact ziffer (i := 0) _ h)
      have b : σ 6 = 5 := Fin.ext (by rw [hq]; exact ziffer (i := 1) _ h)
      have c : σ 7 = 7 := Fin.ext (by rw [hq]; exact ziffer (i := 2) _ h)
      have d : σ 8 = 8 := Fin.ext (by rw [hq]; exact ziffer (i := 3) _ h)
      rw [tau, ite_eq_right f0]
      refine ⟨?_, ?_, ?_⟩
      · rw [zahl_auf aufX aufY (by simp only [map_ohne, map_insert, map_singleton]; simp [b, c, d])]; exact y
      · rw [zahl_auf aufY aufX (by simp only [map_ohne, map_insert, map_singleton]; simp [a, c, d])]; exact x
      · rw [zahl_auf auf7 auf7 (by simp only [map_ohne, map_insert, map_singleton]; simp [c, d])]; exact w
  exact ⟨N.wirk σ (tau_zwei f), fun A => aus (A.wirk (tau_zwei f)), key.1, key.2.1, key.2.2,
    Nat.zero_le _, (N.wirk σ (tau_zwei f)).c⟩

/-- No mixed seven-set in the standard position. -/
theorem gemischt (N : Neu g) (aus : ¬ Ausnahme g) (x : zahl g 1 pW.mx ≤ 5) (y : zahl g 0 pW.my ≤ 5)
    (w : zahl g 2 E7 ≤ 2) : False := by
  refine wegV 0 (by decide) g ⟨N, aus, x, y, w, Nat.zero_le _, N.c⟩ ?_ fun e he => by omega
  intro i hi q f σ hq h
  refine wegW i hi _ (wechsel ⟨N, aus, x, y, w, Nat.zero_le _, N.c⟩ hq h) ?_
  intro j hj q' f' σ' hq' h'
  obtain ⟨N', aus', k1, k2, k3, _, c⟩ := wechsel (wechsel ⟨N, aus, x, y, w, Nat.zero_le _, N.c⟩ hq h) hq' h'
  generalize wirk σ' (tau f') (wirk σ (tau f) g) = g' at N' aus' k1 k2 k3 c ⊢
  by_cases c3 : zahl g' 2 voll ≤ 3
  · exact alleF0 ⟨N', aus', k1, k2, k3, Nat.zero_le _, c3⟩ j hj
  · by_cases c4 : zahl g' 2 voll = 4
    · exact alleF4 ⟨N', aus', k1, k2, k3, c4.ge, c4.le⟩ j hj
    · exact alleF5 ⟨N', aus', k1, k2, k3, (by change 5 ≤ _; omega), c⟩ j hj

/-- The seven-set without the pair `w`. -/
def sieben (w : ℕ) : ℕ :=
  (List.range 36).foldr (fun e r => if Disjoint (paar e) (paar w) then r ||| 2^e else r) 0

theorem sieben_auf : ∀ w < 36, Auf (sieben w) (univ \ paar w) := by unfold Auf; decide +kernel

theorem sechs_auf {t : ℕ} (h : t < 84) : Auf (sechs t) (menge t) := fun e he => sechs_bit t h e he

theorem perm_vier : ∀ s t u v : Fin 9, s ≠ t → s ≠ u → s ≠ v → t ≠ u → t ≠ v → u ≠ v →
    ∃ σ : Equiv.Perm (Fin 9), σ 5 = s ∧ σ 6 = t ∧ σ 7 = u ∧ σ 8 = v := by
  intro s t u v st su sv tu tv uv
  let a := Equiv.swap 5 s
  let b := a.trans (Equiv.swap (a 6) t)
  let c := b.trans (Equiv.swap (b 7) u)
  have a5 : a 5 = s := Equiv.swap_apply_left _ _
  have b5 : b 5 = s := by
    change Equiv.swap (a 6) t (a 5) = s
    rw [a5, Equiv.swap_apply_of_ne_of_ne _ st]
    rw [← a5]; exact fun h => absurd (a.injective h) (by decide)
  have b6 : b 6 = t := Equiv.swap_apply_left _ _
  have c5 : c 5 = s := by
    change Equiv.swap (b 7) u (b 5) = s
    rw [b5, Equiv.swap_apply_of_ne_of_ne _ su]
    rw [← b5]; exact fun h => absurd (b.injective h) (by decide)
  have c6 : c 6 = t := by
    change Equiv.swap (b 7) u (b 6) = t
    rw [b6, Equiv.swap_apply_of_ne_of_ne _ tu]
    rw [← b6]; exact fun h => absurd (b.injective h) (by decide)
  have c7 : c 7 = u := Equiv.swap_apply_left _ _
  refine ⟨c.trans (Equiv.swap (c 8) v), ?_, ?_, ?_, Equiv.swap_apply_left _ _⟩
  · rw [Equiv.trans_apply, c5, Equiv.swap_apply_of_ne_of_ne _ sv]
    rw [← c5]; exact fun h => absurd (c.injective h) (by decide)
  · rw [Equiv.trans_apply, c6, Equiv.swap_apply_of_ne_of_ne _ tv]
    rw [← c6]; exact fun h => absurd (c.injective h) (by decide)
  · rw [Equiv.trans_apply, c7, Equiv.swap_apply_of_ne_of_ne _ uv]
    rw [← c7]; exact fun h => absurd (c.injective h) (by decide)

/-- Below a seven-set with at most two pairs of colour 2 the six-sets are of one kind. -/
theorem einheitlich (N : Neu g) (aus : ¬ Ausnahme g) {w : ℕ} (hw : w < 36) (c : zahl g 2 (sieben w) ≤ 2) :
    (∀ t < 84, Disjoint (menge t) (paar w) → 6 ≤ zahl g 0 (sechs t)) ∨
    ∀ t < 84, Disjoint (menge t) (paar w) → 6 ≤ zahl g 1 (sechs t) := by
  by_contra no
  push Not at no
  obtain ⟨⟨t', ht', d', y⟩, t, ht, d, x⟩ := no
  obtain ⟨u, v, uv, _, _, pw⟩ := paar_eq hw
  have ct := menge_card t ht
  have ct' := menge_card t' ht'
  rw [pw, disjoint_insert_right, disjoint_singleton_right] at d d'
  -- the third missing point
  have dritt {t : ℕ} (ct : (menge t).card = 6) (d : u ∉ menge t ∧ v ∉ menge t) :
      ∃ r, r ≠ u ∧ r ≠ v ∧ menge t = univ \ {r, u, v} := by
    have c3 : (univ \ menge t).card = 3 := by rw [card_univ_sdiff, ct]; rfl
    have sub : ({u, v} : Finset (Fin 9)) ⊆ univ \ menge t := by
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · simpa using d.1
      · rw [mem_singleton.mp hi]; simpa using d.2
    have c1 : ((univ \ menge t) \ {u, v}).card = 1 := by
      rw [card_sdiff_of_subset sub, c3, card_pair uv]
    obtain ⟨r, hr⟩ := card_eq_one.mp c1
    have mr : r ∈ (univ \ menge t) \ {u, v} := by rw [hr]; exact mem_singleton_self r
    simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at mr
    refine ⟨r, mr.2.1, mr.2.2, ?_⟩
    have := sdiff_union_of_subset sub
    rw [hr] at this
    rw [insert_eq, this, sdiff_sdiff_right_self]
    simp
  obtain ⟨r, ru, rv, er⟩ := dritt ct d
  obtain ⟨s, su, sv, es⟩ := dritt ct' d'
  by_cases sr : s = r
  · have tt : t' = t := menge_inj _ ht' _ ht (by rw [er, es, sr])
    subst tt
    -- both small: too many pairs of colour 2
    have tot : 15 ≤ zahl g 0 (sechs t') + zahl g 1 (sechs t') + zahl g 2 (sechs t') := by
      have f15 := (by decide +kernel : ∀ t < 84, ((range 36).filter fun e => (sechs t).testBit e = true).card = 15) t' ht'
      rw [← f15]
      refine (card_le_card fun e he => ?_).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
      obtain ⟨a, b⟩ := mem_filter.mp he
      obtain ⟨c, hc⟩ := N.R.paare _ (paar_card e (mem_range.mp a))
      match c with
      | 0 => exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨a, b, hc⟩))
      | 1 => exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨a, b, hc⟩))
      | 2 => exact mem_union_right _ (mem_filter.mpr ⟨a, b, hc⟩)
    have le : zahl g 2 (sechs t') ≤ zahl g 2 (sieben w) := zahl_mono fun e he h => by
      refine (sieben_auf w hw e he).mpr (((sechs_auf ht') e he).mp h |>.trans ?_)
      rw [er, pw]
      exact sdiff_subset_sdiff (Subset.refl _) (subset_insert _ _)
    omega
  · obtain ⟨σ, h5, h6, h7, h8⟩ := perm_vier s r u v sr su sv ru rv uv
    refine gemischt (N.wirk σ (τ := Equiv.refl _) rfl) (fun A => aus (A.wirk rfl)) ?_ ?_ ?_
    · rw [zahl_auf aufX (sechs_auf ht) (by
        simp only [map_ohne, map_insert, map_singleton, Equiv.coe_toEmbedding, h6, h7, h8, er])]
      exact Nat.le_of_lt_succ x
    · rw [zahl_auf aufY (sechs_auf ht') (by
        simp only [map_ohne, map_insert, map_singleton, Equiv.coe_toEmbedding, h5, h7, h8, es])]
      exact Nat.le_of_lt_succ y
    · rw [zahl_auf auf7 (sieben_auf w hw) (by
        simp only [map_ohne, map_insert, map_singleton, Equiv.coe_toEmbedding, h7, h8, pw])]
      exact c

end Kern.Neuner
