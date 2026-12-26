/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Mehr9Ende

/-! # The majority colour on nine points

`mehrheit_neun`: under the local rules on at least 17 points one fixed colour has at least 19 pairs
on every nine-set, and every other colour has at most 12.
The computation (Mehr9Stufe, Mehr9Ende) shows: if two colours have at least 13 pairs each on nine
points, the colouring is one exceptional colouring up to renaming.  Here the exception is excluded
by the points outside, and the majority colour is transported by exchanging single points. -/

open Finset
namespace Kern.Neuner

variable {n : ℕ} {f : Finset (Fin n) → Option (Fin 3)}

/-- The colouring on nine embedded points with renamed colours. -/
def zieh (f : Finset (Fin n) → Option (Fin 3)) (e : Fin 9 ↪ Fin n) (τ : Equiv.Perm (Fin 3)) :
    Farbung := fun z => (f (z.map e)).map τ

/-- Number of pairs of colour `t` in `X`. -/
def anz (f : Finset (Fin n) → Option (Fin 3)) (X : Finset (Fin n)) (t : Fin 3) : ℕ :=
  ((X.powersetCard 2).filter fun Q => f Q = some t).card

theorem zieh_eq {e : Fin 9 ↪ Fin n} {τ : Equiv.Perm (Fin 3)} {z : Finset (Fin 9)} {t : Fin 3} :
    zieh f e τ z = some (τ t) ↔ f (z.map e) = some t := by
  unfold zieh
  rw [Option.map_eq_some_iff]
  exact ⟨fun ⟨a, h, k⟩ => by rw [h, τ.injective k], fun h => ⟨t, h, rfl⟩⟩

theorem zieh_wirk (e : Fin 9 ↪ Fin n) (τ τ' : Equiv.Perm (Fin 3)) (σ : Equiv.Perm (Fin 9)) :
    wirk σ τ' (zieh f e τ) = zieh f (σ.toEmbedding.trans e) (τ.trans τ') := by
  funext z
  simp only [wirk, zieh, Option.map_map, Finset.map_map]
  rfl

theorem zahl_anz (e : Fin 9 ↪ Fin n) (τ : Equiv.Perm (Fin 3)) (t : Fin 3) :
    zahl (zieh f e τ) (τ t) voll = anz f (univ.map e) t := by
  refine card_bij (fun k _ => (paar k).map e) (fun k h => ?_) (fun k h l h' q => ?_) fun Q h => ?_
  · obtain ⟨a, _, c⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨map_subset_map.mpr (subset_univ _),
      by rw [card_map, paar_card _ (mem_range.mp a)]⟩, zieh_eq.mp c⟩
  · exact paar_inj _ (mem_range.mp (mem_filter.mp h).1) _ (mem_range.mp (mem_filter.mp h').1)
      (map_injective e q)
  · obtain ⟨a, c⟩ := mem_filter.mp h
    obtain ⟨a, two⟩ := mem_powersetCard.mp a
    obtain ⟨P, _, rfl⟩ := subset_map_iff.mp a
    obtain ⟨k, hk, rfl⟩ := paar_sur (by rwa [card_map] at two)
    exact ⟨k, mem_filter.mpr ⟨mem_range.mpr hk, voll_bit k hk, zieh_eq.mpr c⟩, rfl⟩

theorem schwach_neun {g : Farbung} (R : Regeln17 g) : ∃ t, zahl g t voll ≤ 5 := by
  obtain ⟨t, h⟩ := neun_schwach R (X := univ) (by simp)
  have k := zahl_anz (f := g) (Function.Embedding.refl _) (Equiv.refl _) t
  have : zieh g (Function.Embedding.refl _) (Equiv.refl _) = g := by
    funext z; simp [zieh]
  rw [this, map_refl] at k
  exact ⟨t, by rw [show t = Equiv.refl _ t from rfl, k]; exact h⟩

/-! ### The exception does not occur on 17 points -/

/-- The colours of the exceptional colouring. -/
def norm (k : ℕ) : Fin 3 := ton (507891, 68717379584) k

theorem norm_eq : ein tN 0 = (507891, 68717379584) := by decide +kernel

/-- The embedded points carry the exceptional colouring. -/
def Normal (f : Finset (Fin n) → Option (Fin 3)) (e : Fin 9 ↪ Fin n) (τ : Equiv.Perm (Fin 3)) :
    Prop := ∀ k < 36, zieh f e τ (paar k) = some (norm k)

theorem Ausnahme.normal {e : Fin 9 ↪ Fin n} {τ : Equiv.Perm (Fin 3)} (A : Ausnahme (zieh f e τ)) :
    ∃ e' τ', Normal f e' τ' := by
  obtain ⟨σ, τ', _, V⟩ := A
  rw [zieh_wirk, norm_eq] at V
  exact ⟨_, _, V⟩

theorem Ausnahme.fuenf {g : Farbung} (A : Ausnahme g) : 5 ≤ zahl g 2 voll := by
  obtain ⟨σ, τ, h, V⟩ := A
  rw [norm_eq] at V
  have k := zahl_voll (g := g) (σ := σ) (τ := τ) (r := 2)
  rw [(tau_fall h).1] at k
  rw [← k]
  refine le_trans ?_ (le_zahl (S := (range 36).filter fun k => norm k = 2) fun k hk => ?_)
  · decide +kernel
  · obtain ⟨a, b⟩ := mem_filter.mp hk
    have a := mem_range.mp a
    exact ⟨a, voll_bit k a, by rw [V k a]; exact congrArg some b⟩

/-- Point `v` is replaced by `x`. -/
def ersatz (e : Fin 9 ↪ Fin n) (v : Fin 9) (x : Fin n) (h : ∀ i, e i ≠ x) : Fin 9 ↪ Fin n :=
  ⟨fun i => if i = v then x else e i, fun i j q => by
    dsimp only at q
    split at q <;> split at q
    · rename_i a b; rw [a, b]
    · exact (h _ q.symm).elim
    · exact (h _ q).elim
    · exact e.injective q⟩

section
variable {e : Fin 9 ↪ Fin n} {τ : Equiv.Perm (Fin 3)} {v : Fin 9} {x : Fin n} {h : ∀ i, e i ≠ x}

theorem ersatz_v : ersatz e v x h v = x := ite_eq_left rfl

theorem ersatz_ne {i : Fin 9} (ne : i ≠ v) : ersatz e v x h i = e i := ite_eq_right ne

theorem ersatz_paar (N : Normal f e τ) {k : ℕ} (hk : k < 36) (hv : v ∉ paar k) :
    zieh f (ersatz e v x h) τ (paar k) = some (norm k) := by
  rw [← N k hk]
  unfold zieh
  congr 2
  rw [map_eq_image, map_eq_image]
  exact image_congr fun i hi => ersatz_ne fun q => hv (q ▸ hi)

/-- The pairs without `v` of colour `c`. -/
def ohne (v : Fin 9) (c : Fin 3) : Finset ℕ := (range 36).filter fun k => v ∉ paar k ∧ norm k = c

theorem ohne_zahl (N : Normal f e τ) (c : Fin 3) :
    (ohne v c).card ≤ zahl (zieh f (ersatz e v x h) τ) c voll := by
  refine le_zahl fun k hk => ?_
  obtain ⟨a, b, d⟩ := mem_filter.mp hk
  have a := mem_range.mp a
  exact ⟨a, voll_bit k a, by rw [ersatz_paar N a b, d]⟩

theorem ohne_mehr (N : Normal f e τ) {c : Fin 3} {k : ℕ} (hk : k < 36) (hv : v ∈ paar k)
    (col : zieh f (ersatz e v x h) τ (paar k) = some c) :
    (ohne v c).card + 1 ≤ zahl (zieh f (ersatz e v x h) τ) c voll := by
  rw [← card_insert_of_notMem (a := k) (s := ohne v c) fun q => (mem_filter.mp q).2.1 hv]
  refine le_zahl fun l hl => ?_
  rcases mem_insert.mp hl with rfl | hl
  · exact ⟨hk, voll_bit _ hk, col⟩
  · obtain ⟨a, b, d⟩ := mem_filter.mp hl
    have a := mem_range.mp a
    exact ⟨a, voll_bit _ a, by rw [ersatz_paar N a b, d]⟩

theorem paar_zu {v i : Fin 9} (ne : i ≠ v) : ∃ k < 36, v ∈ paar k ∧ paar k = {v, i} := by
  obtain ⟨a, b⟩ := paar_index v i ne.symm
  exact ⟨_, a, by rw [b]; simp, b⟩

theorem ersatz_bild {i : Fin 9} (ne : i ≠ v) :
    ({v, i} : Finset (Fin 9)).map (ersatz e v x h) = {x, e i} := by
  rw [map_insert, map_singleton, ersatz_v, ersatz_ne ne]

/-- An outer point has no pair of the third colour to a normal nine-set. -/
theorem kein_zwei (R : Regeln17 f) (N : Normal f e τ) (h : ∀ i, e i ≠ x) (i : Fin 9) :
    f {x, e i} ≠ some (τ.symm 2) := by
  have key (v : Fin 9) (hv : (ohne v 0).card = 16 ∧ (ohne v 1).card = 7 ∧ (ohne v 2).card = 5)
      (ne : i ≠ v) : f {x, e i} ≠ some (τ.symm 2) := by
    intro c
    obtain ⟨k, hk, vk, e'⟩ := paar_zu ne
    have m := ohne_mehr (h := h) N (c := 2) hk vk (by
      rw [e', ← τ.apply_symm_apply 2, zieh_eq, ersatz_bild ne]; exact c)
    have a := ohne_zahl (v := v) (h := h) N 0
    have b := ohne_zahl (v := v) (h := h) N 1
    obtain ⟨t, ht⟩ := schwach_neun (R.umbenannt (ersatz e v x h) τ)
    change zahl (zieh f (ersatz e v x h) τ) t voll ≤ 5 at ht
    match t with
    | 0 => omega
    | 1 => omega
    | 2 => omega
  by_cases q : i = 7
  · exact key 8 (by decide +kernel) (by rw [q]; decide)
  · exact key 7 (by decide +kernel) q

/-- Nor a pair of the first colour. -/
theorem kein_null (R : Regeln17 f) (N : Normal f e τ) (h : ∀ i, e i ≠ x) (i : Fin 9) :
    f {x, e i} ≠ some (τ.symm 0) := by
  have key (v : Fin 9) (hv : (ohne v 0).card = 12 ∧ (ohne v 1).card = 13 ∧ (ohne v 2).card = 3)
      (ne : i ≠ v) : f {x, e i} ≠ some (τ.symm 0) := by
    intro c
    obtain ⟨k, hk, vk, e'⟩ := paar_zu ne
    have m := ohne_mehr (h := h) N (c := 0) hk vk (by
      rw [e', ← τ.apply_symm_apply 0, zieh_eq, ersatz_bild ne]; exact c)
    have b := ohne_zahl (v := v) (h := h) N 1
    have A := (neun_ausnahme (g := zieh f (ersatz e v x h) τ)
      ⟨R.umbenannt _ _, by omega, by omega⟩).fuenf
    have le : zahl (zieh f (ersatz e v x h) τ) 2 voll ≤ (ohne v 2).card := by
      refine card_le_card fun l hl => ?_
      obtain ⟨a, _, col⟩ := mem_filter.mp hl
      have a := mem_range.mp a
      by_cases vl : v ∈ paar l
      · exfalso
        obtain ⟨j, jv, q⟩ : ∃ j ≠ v, paar l = {v, j} := by
          obtain ⟨y, z, yz, q⟩ := card_eq_two.mp (paar_card l a)
          rw [q, mem_insert, mem_singleton] at vl
          rcases vl with rfl | rfl
          · exact ⟨z, yz.symm, q⟩
          · exact ⟨y, yz, by rw [q, pair_comm]⟩
        rw [q, ← τ.apply_symm_apply 2, zieh_eq, ersatz_bild jv] at col
        exact kein_zwei R N h j col
      · rw [ersatz_paar N a vl] at col
        exact mem_filter.mpr ⟨mem_range.mpr a, vl, Option.some.inj col⟩
    omega
  by_cases q : i = 4
  · exact key 5 (by decide +kernel) (by rw [q]; decide)
  · exact key 4 (by decide +kernel) q

theorem nur_eins (R : Regeln17 f) (N : Normal f e τ) (h : ∀ i, e i ≠ x) (i : Fin 9) :
    f {x, e i} = some (τ.symm 1) := by
  obtain ⟨t, ht⟩ := R.paare {x, e i} (card_pair (h i).symm)
  have a := kein_null R N h i
  have b := kein_zwei R N h i
  rw [ht] at a b ⊢
  obtain ⟨s, rfl⟩ := τ.symm.surjective t
  match s with
  | 0 => exact (a rfl).elim
  | 1 => rfl
  | 2 => exact (b rfl).elim

/-- An outer point may take the place of the centre 7. -/
theorem ersatz_normal (R : Regeln17 f) (N : Normal f e τ) (h : ∀ i, e i ≠ x) :
    Normal f (ersatz e 7 x h) τ := by
  intro k hk
  by_cases v : (7 : Fin 9) ∈ paar k
  · obtain ⟨j, jv, q⟩ : ∃ j ≠ (7 : Fin 9), paar k = {7, j} := by
      obtain ⟨y, z, yz, q⟩ := card_eq_two.mp (paar_card k hk)
      rw [q, mem_insert, mem_singleton] at v
      rcases v with rfl | rfl
      · exact ⟨z, yz.symm, q⟩
      · exact ⟨y, yz, by rw [q, pair_comm]⟩
    have : ∀ k < 36, (7 : Fin 9) ∈ paar k → norm k = 1 := by decide +kernel
    rw [this k hk v, q, ← τ.apply_symm_apply 1, zieh_eq, ersatz_bild jv]
    exact nur_eins R N h j
  · exact ersatz_paar N hk v

end

theorem nicht_normal (R : Regeln17 f) (hn : 17 ≤ n) (e : Fin 9 ↪ Fin n) (τ : Equiv.Perm (Fin 3)) :
    ¬ Normal f e τ := by
  intro N
  have mem {x} : x ∈ (univ.map e)ᶜ ↔ ∀ i, e i ≠ x := by simp
  have acht : 8 ≤ (univ.map e)ᶜ.card := by
    rw [card_compl, card_map, Fintype.card_fin, card_univ, Fintype.card_fin]; omega
  have zz : e 7 ≠ e 8 := fun q => absurd (e.injective q) (by decide)
  have dis : Disjoint (univ.map e)ᶜ {e 7, e 8} := by
    rw [disjoint_left]
    intro x hx hy
    rcases mem_insert.mp hy with rfl | hy
    · exact mem.mp hx 7 rfl
    · exact mem.mp hx 8 (mem_singleton.mp hy).symm
  obtain ⟨W, WX, ten⟩ := exists_subset_card_eq (s := (univ.map e)ᶜ ∪ {e 7, e 8}) (n := 10) (by
    rw [card_union_of_disjoint dis, card_pair zz]; omega)
  obtain ⟨Q, QW, two, col⟩ := zehn R ten (τ.symm 0)
  obtain ⟨x, y, ne, rfl⟩ := card_eq_two.mp two
  have eins : f {x, y} = some (τ.symm 1) := by
    have hx := mem_union.mp (WX (QW (mem_insert_self x {y})))
    have hy := mem_union.mp (WX (QW (mem_insert_of_mem (mem_singleton_self y))))
    have zen {z} (h : z ∈ ({e 7, e 8} : Finset (Fin n))) : ∃ i, z = e i := by
      rcases mem_insert.mp h with h | h
      · exact ⟨7, h⟩
      · exact ⟨8, mem_singleton.mp h⟩
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · have hx := mem.mp hx
      have hy := mem.mp hy
      have := nur_eins (x := y) R (ersatz_normal R N hx) (fun i => by
        by_cases q : i = 7
        · rw [q, ersatz_v]; exact ne
        · rw [ersatz_ne q]; exact hy i) 7
      rwa [ersatz_v, pair_comm] at this
    · obtain ⟨i, rfl⟩ := zen hy
      exact nur_eins R N (mem.mp hx) i
    · obtain ⟨i, rfl⟩ := zen hx
      rw [pair_comm]
      exact nur_eins R N (mem.mp hy) i
    · have k : zieh f e τ {7, 8} = some (norm (index 7 8)) := by
        have := paar_index 7 8 (by decide)
        rw [← this.2]; exact N _ this.1
      rw [show norm (index 7 8) = τ (τ.symm 1) by rw [τ.apply_symm_apply]; decide +kernel,
        zieh_eq, map_insert, map_singleton] at k
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (ne rfl).elim
      · exact k
      · rw [pair_comm]; exact k
      · exact (ne rfl).elim
  rw [eins] at col
  exact absurd (τ.symm.injective (Option.some.inj col)) (by decide)

/-! ### Counting on a nine-set -/

/-- Two colours never both have 13 pairs on nine points. -/
theorem nicht_beide (R : Regeln17 f) (hn : 17 ≤ n) {X : Finset (Fin n)} (nine : X.card = 9)
    {s t : Fin 3} (ne : s ≠ t) (a : 13 ≤ anz f X s) (b : 13 ≤ anz f X t) : False := by
  let e : Fin 9 ↪ Fin n := (X.orderEmbOfFin nine).toEmbedding
  have eX : univ.map e = X := by
    refine eq_of_subset_of_card_le (fun x hx => ?_) (by rw [card_map, nine]; simp)
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact X.orderEmbOfFin_mem nine i
  obtain ⟨τ, hs, ht⟩ : ∃ τ : Equiv.Perm (Fin 3), τ s = 0 ∧ τ t = 1 := by
    clear a b; revert s t; decide +kernel
  have A := zahl_anz (f := f) e τ s
  have B := zahl_anz (f := f) e τ t
  rw [eX] at A B
  rw [hs] at A
  rw [ht] at B
  obtain ⟨e', τ', N⟩ := (neun_ausnahme (g := zieh f e τ)
    ⟨R.umbenannt e τ, by omega, by omega⟩).normal
  exact nicht_normal R hn e' τ' N

/-- `A` is the majority colour of `X`. -/
def Mehr (f : Finset (Fin n) → Option (Fin 3)) (X : Finset (Fin n)) (A : Fin 3) : Prop :=
  19 ≤ anz f X A ∧ ∀ t, t ≠ A → anz f X t ≤ 12

theorem summe (R : Regeln17 f) {X : Finset (Fin n)} (nine : X.card = 9) :
    36 ≤ anz f X 0 + anz f X 1 + anz f X 2 := by
  have c : (X.powersetCard 2).card = 36 := by rw [card_powersetCard, nine]; rfl
  rw [← c]
  unfold anz
  refine le_trans (card_le_card fun Q hQ => ?_)
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  obtain ⟨t, ht⟩ := R.paare Q (mem_powersetCard.mp hQ).2
  simp only [mem_union, mem_filter]
  match t with
  | 0 => exact .inl (.inl ⟨hQ, ht⟩)
  | 1 => exact .inl (.inr ⟨hQ, ht⟩)
  | 2 => exact .inr ⟨hQ, ht⟩

theorem mehr (R : Regeln17 f) (hn : 17 ≤ n) {X : Finset (Fin n)} (nine : X.card = 9) :
    ∃ A, Mehr f X A := by
  have s := summe R nine
  have a : ¬ (13 ≤ anz f X 0 ∧ 13 ≤ anz f X 1) := fun h => nicht_beide R hn nine (by decide) h.1 h.2
  have b : ¬ (13 ≤ anz f X 0 ∧ 13 ≤ anz f X 2) := fun h => nicht_beide R hn nine (by decide) h.1 h.2
  have c : ¬ (13 ≤ anz f X 1 ∧ 13 ≤ anz f X 2) := fun h => nicht_beide R hn nine (by decide) h.1 h.2
  obtain ⟨t, ht⟩ := neun_schwach R nine
  change anz f X t ≤ 5 at ht
  have bau (A : Fin 3) (h : 19 ≤ anz f X A) : ∃ A, Mehr f X A := by
    refine ⟨A, h, fun t ne => ?_⟩
    by_contra q
    exact nicht_beide R hn nine ne (by omega) (by omega)
  have : 19 ≤ anz f X 0 ∨ 19 ≤ anz f X 1 ∨ 19 ≤ anz f X 2 := by
    match t with
    | 0 => omega
    | 1 => omega
    | 2 => omega
  rcases this with h | h | h
  · exact bau _ h
  · exact bau _ h
  · exact bau _ h

/-! ### Exchanging one point -/

theorem anz_mono {X Y : Finset (Fin n)} (h : X ⊆ Y) (t : Fin 3) : anz f X t ≤ anz f Y t :=
  card_le_card (filter_subset_filter _ (powersetCard_mono h))

/-- Number of pairs of colour `t` in `X` at the point `p`. -/
def grad (f : Finset (Fin n) → Option (Fin 3)) (X : Finset (Fin n)) (t : Fin 3) (p : Fin n) : ℕ :=
  ((X.powersetCard 2).filter fun Q => f Q = some t ∧ p ∈ Q).card

theorem anz_ohne (X : Finset (Fin n)) (t : Fin 3) (p : Fin n) :
    anz f X t = anz f (X.erase p) t + grad f X t p := by
  unfold anz grad
  rw [← card_filter_add_card_filter_not (s := (X.powersetCard 2).filter fun Q => f Q = some t)
    (fun Q => p ∈ Q), add_comm, filter_filter, filter_filter]
  congr 2
  ext Q
  simp only [mem_filter, mem_powersetCard, subset_erase]
  tauto

theorem grad_ohne (X : Finset (Fin n)) (t : Fin 3) {p q : Fin n} (ne : p ≠ q) :
    grad f X t p ≤ grad f (X.erase q) t p + 1 := by
  unfold grad
  refine le_trans (card_le_card (t := insert {p, q} _) fun Q hQ => ?_) (card_insert_le _ _)
  simp only [mem_filter, mem_powersetCard, mem_insert, subset_erase] at hQ ⊢
  obtain ⟨⟨a, two⟩, c, d⟩ := hQ
  by_cases h : q ∈ Q
  · refine .inl (eq_of_subset_of_card_le (fun z hz => ?_) (by rw [two, card_pair ne])).symm
    rcases mem_insert.mp hz with rfl | hz
    · exact d
    · rw [mem_singleton.mp hz]; exact h
  · exact .inr ⟨⟨⟨a, h⟩, two⟩, c, d⟩

/-- Three points of degree six give 15 pairs. -/
theorem drei_grad {E : Finset (Fin n)} {t : Fin 3}
    (h : 2 < (E.filter fun p => 6 ≤ grad f E t p).card) : 15 ≤ anz f E t := by
  obtain ⟨p, hp, q, hq, r, hr, pq, pr, qr⟩ := two_lt_card.mp h
  have hp := (mem_filter.mp hp).2
  have hq := (mem_filter.mp hq).2
  have hr := (mem_filter.mp hr).2
  have a := anz_ohne (f := f) E t p
  have b := anz_ohne (f := f) (E.erase p) t q
  have c := anz_ohne (f := f) ((E.erase p).erase q) t r
  have d := grad_ohne (f := f) E t pq.symm
  have d' := grad_ohne (f := f) E t pr.symm
  have d'' := grad_ohne (f := f) (E.erase p) t qr.symm
  omega

theorem tausch_mehr (R : Regeln17 f) (hn : 17 ≤ n) {X : Finset (Fin n)} (nine : X.card = 9)
    {A : Fin 3} (M : Mehr f X A) {p x : Fin n} (hp : p ∈ X) (hx : x ∉ X) :
    Mehr f (insert x (X.erase p)) A := by
  have hx' : x ∉ X.erase p := fun h => hx (mem_of_mem_erase h)
  have eight : (X.erase p).card = 8 := by rw [card_erase_of_mem hp, nine]
  obtain ⟨B, M'⟩ := mehr R hn (X := insert x (X.erase p)) (by rw [card_insert_of_notMem hx', eight])
  by_cases AB : B = A
  · exact AB ▸ M'
  exfalso
  have back : (insert x (X.erase p)).erase x = X.erase p := erase_insert hx'
  have a12 := (anz_mono (f := f) (subset_insert x (X.erase p)) A).trans (M'.2 A (Ne.symm AB))
  have b12 := (anz_mono (f := f) (erase_subset p X) B).trans (M.2 B AB)
  have all : ∀ q ∈ X.erase p, 6 ≤ grad f (X.erase p) A q ∨ 6 ≤ grad f (X.erase p) B q := by
    intro q hq
    obtain ⟨qp, qX⟩ := mem_erase.mp hq
    have qx : q ≠ x := fun h => hx (h ▸ qX)
    by_contra no
    push Not at no
    have a := anz_ohne (f := f) X A q
    have b := anz_ohne (f := f) (insert x (X.erase p)) B q
    have c := grad_ohne (f := f) X A qp
    have d := grad_ohne (f := f) (insert x (X.erase p)) B qx
    rw [back] at d
    have a19 := M.1
    have b19 := M'.1
    refine nicht_beide R hn (X := (insert x X).erase q) ?_ (Ne.symm AB) (le_trans ?_
      (anz_mono (erase_subset_erase q (subset_insert x X)) A)) (le_trans ?_
      (anz_mono (erase_subset_erase q (insert_subset_insert x (erase_subset p X))) B))
    · rw [card_erase_of_mem (mem_insert_of_mem qX), card_insert_of_notMem hx, nine]
    · omega
    · omega
  have cover : X.erase p ⊆ ((X.erase p).filter fun q => 6 ≤ grad f (X.erase p) A q) ∪
      (X.erase p).filter fun q => 6 ≤ grad f (X.erase p) B q := by
    intro q hq
    rcases all q hq with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hq, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hq, h⟩)
  have le := (card_le_card cover).trans (card_union_le _ _)
  rw [eight] at le
  by_cases h : 2 < ((X.erase p).filter fun q => 6 ≤ grad f (X.erase p) A q).card
  · have := drei_grad h; omega
  · have := drei_grad (f := f) (E := X.erase p) (t := B) (by omega); omega

theorem mehr_alle (R : Regeln17 f) (hn : 17 ≤ n) {A : Fin 3} {Y : Finset (Fin n)}
    (hY : Y.card = 9) : ∀ (k : ℕ) (X : Finset (Fin n)), X.card = 9 → (X \ Y).card = k →
      Mehr f X A → Mehr f Y A := by
  intro k
  induction k with
  | zero =>
    intro X nine c M
    have := eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp c))
      (by rw [nine, hY])
    exact this ▸ M
  | succ k ih =>
    intro X nine c M
    obtain ⟨p, hp⟩ := card_pos.mp (by omega : 0 < (X \ Y).card)
    obtain ⟨x, hx⟩ := card_pos.mp (by
      rw [card_sdiff_comm (hY.trans nine.symm)]; omega : 0 < (Y \ X).card)
    obtain ⟨pX, pY⟩ := mem_sdiff.mp hp
    obtain ⟨xY, xX⟩ := mem_sdiff.mp hx
    have hx' : x ∉ X.erase p := fun h => xX (mem_of_mem_erase h)
    refine ih (insert x (X.erase p)) (by rw [card_insert_of_notMem hx', card_erase_of_mem pX, nine])
      ?_ (tausch_mehr R hn nine M pX xX)
    rw [insert_sdiff_of_mem _ xY, erase_sdiff_comm, card_erase_of_mem hp, c]; rfl

end Kern.Neuner

namespace Kern

/-- **Majority on nine points.**  Under the local rules on at least 17 points there is a colour
`A` with at least 19 pairs on every nine-set, and every other colour has at most 12 pairs there. -/
theorem mehrheit_neun {n : ℕ} {f : Finset (Fin n) → Option (Fin 3)} (R : Regeln17 f)
    (hn : 17 ≤ n) : ∃ A : Fin 3, ∀ X : Finset (Fin n), X.card = 9 →
      19 ≤ ((X.powersetCard 2).filter fun Q => f Q = some A).card ∧
      ∀ t, t ≠ A → ((X.powersetCard 2).filter fun Q => f Q = some t).card ≤ 12 := by
  obtain ⟨X, _, nine⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := 9)
    (by rw [card_univ, Fintype.card_fin]; omega)
  obtain ⟨A, M⟩ := Neuner.mehr R hn nine
  exact ⟨A, fun Y hY => Neuner.mehr_alle R hn hY _ X nine rfl M⟩

end Kern
