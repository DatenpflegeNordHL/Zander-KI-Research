/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Mehr9

open Finset
namespace Kern.Neuner
variable {n : ℕ} {f : Finset (Fin n) → Option (Fin 3)}

def innen5 : Finset (Fin 9) := {0,1,4,7,8}

theorem nicht_normal14 (R : Regeln17 f) (hn : 14 ≤ n) (e : Fin 9 ↪ Fin n) (τ : Equiv.Perm (Fin 3)) :
    ¬ Normal f e τ := by
  intro N
  have mem {x} : x ∈ (univ.map e)ᶜ ↔ ∀ i, e i ≠ x := by simp
  have a : 5 ≤ (univ.map e)ᶜ.card := by
    rw [card_compl, card_map, Fintype.card_fin, card_univ, Fintype.card_fin]; omega
  have dis : Disjoint (univ.map e)ᶜ (innen5.map e) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := mem_map.mp hy
    exact mem.mp hx i rfl
  obtain ⟨W, WX, ten⟩ := exists_subset_card_eq (s := (univ.map e)ᶜ ∪ innen5.map e) (n := 10) (by
    rw [card_union_of_disjoint dis,card_map,show innen5.card = 5 by decide]; omega)
  obtain ⟨Q, QW, two, col⟩ := zehn R ten (τ.symm 2)
  obtain ⟨x, y, ne, rfl⟩ := card_eq_two.mp two
  have hx := mem_union.mp (WX (QW (mem_insert_self x {y})))
  have hy := mem_union.mp (WX (QW (mem_insert_of_mem (mem_singleton_self y))))
  have no : f {x,y} ≠ some (τ.symm 1) := by
    intro h
    exact absurd (τ.symm.injective (Option.some.inj (h.symm.trans col))) (by decide)
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · have hx := mem.mp hx
    have hy := mem.mp hy
    have := nur_eins (x := y) R (ersatz_normal R N hx) (fun i => by
      by_cases q : i = 7
      · rw [q, ersatz_v]; exact ne
      · rw [ersatz_ne q]; exact hy i) 7
    rw [ersatz_v, pair_comm] at this
    exact no this
  · obtain ⟨i, _, rfl⟩ := mem_map.mp hy
    exact no (nur_eins R N (mem.mp hx) i)
  · obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    rw [pair_comm] at no
    exact no (nur_eins R N (mem.mp hy) i)
  · obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
    have ij : i ≠ j := fun r => ne (congrArg e r)
    have h : ∀ i ∈ innen5, ∀ j ∈ innen5, i ≠ j → norm (index i j) ≠ 2 := by decide +kernel
    have k : zieh f e τ {i,j} = some (norm (index i j)) := by
      have := paar_index i j ij
      rw [← this.2]; exact N _ this.1
    rw [zieh,map_insert,map_singleton,col,Option.map_some,τ.apply_symm_apply] at k
    exact h i hi j hj ij (Option.some.inj k.symm)

theorem nicht_beide14 (R : Regeln17 f) (hn : 14 ≤ n) {X : Finset (Fin n)} (nine : X.card = 9)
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
  exact nicht_normal14 R hn e' τ' N
theorem mehr14 (R : Regeln17 f) (hn : 14 ≤ n) {X : Finset (Fin n)} (nine : X.card = 9) :
    ∃ A, Mehr f X A := by
  have s := summe R nine
  have a : ¬ (13 ≤ anz f X 0 ∧ 13 ≤ anz f X 1) := fun h => nicht_beide14 R hn nine (by decide) h.1 h.2
  have b : ¬ (13 ≤ anz f X 0 ∧ 13 ≤ anz f X 2) := fun h => nicht_beide14 R hn nine (by decide) h.1 h.2
  have c : ¬ (13 ≤ anz f X 1 ∧ 13 ≤ anz f X 2) := fun h => nicht_beide14 R hn nine (by decide) h.1 h.2
  obtain ⟨t, ht⟩ := neun_schwach R nine
  change anz f X t ≤ 5 at ht
  have bau (A : Fin 3) (h : 19 ≤ anz f X A) : ∃ A, Mehr f X A := by
    refine ⟨A, h, fun t ne => ?_⟩
    by_contra q
    exact nicht_beide14 R hn nine ne (by omega) (by omega)
  have : 19 ≤ anz f X 0 ∨ 19 ≤ anz f X 1 ∨ 19 ≤ anz f X 2 := by
    match t with
    | 0 => omega
    | 1 => omega
    | 2 => omega
  rcases this with h | h | h
  · exact bau _ h
  · exact bau _ h
  · exact bau _ h
theorem tausch_mehr14 (R : Regeln17 f) (hn : 14 ≤ n) {X : Finset (Fin n)} (nine : X.card = 9)
    {A : Fin 3} (M : Mehr f X A) {p x : Fin n} (hp : p ∈ X) (hx : x ∉ X) :
    Mehr f (insert x (X.erase p)) A := by
  have hx' : x ∉ X.erase p := fun h => hx (mem_of_mem_erase h)
  have eight : (X.erase p).card = 8 := by rw [card_erase_of_mem hp, nine]
  obtain ⟨B, M'⟩ := mehr14 R hn (X := insert x (X.erase p)) (by rw [card_insert_of_notMem hx', eight])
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
    refine nicht_beide14 R hn (X := (insert x X).erase q) ?_ (Ne.symm AB) (le_trans ?_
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

theorem mehr_alle14 (R : Regeln17 f) (hn : 14 ≤ n) {A : Fin 3} {Y : Finset (Fin n)}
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
      ?_ (tausch_mehr14 R hn nine M pX xX)
    rw [insert_sdiff_of_mem _ xY, erase_sdiff_comm, card_erase_of_mem hp, c]; rfl

end Kern.Neuner
namespace Kern

theorem mehrheit_neun14 {n : ℕ} {f : Finset (Fin n) → Option (Fin 3)} (R : Regeln17 f)
    (hn : 14 ≤ n) : ∃ A : Fin 3, ∀ X : Finset (Fin n), X.card = 9 →
      19 ≤ ((X.powersetCard 2).filter fun Q => f Q = some A).card ∧
      ∀ t, t ≠ A → ((X.powersetCard 2).filter fun Q => f Q = some t).card ≤ 12 := by
  obtain ⟨X, _, nine⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := 9)
    (by rw [card_univ, Fintype.card_fin]; omega)
  obtain ⟨A, M⟩ := Neuner.mehr14 R hn nine
  exact ⟨A, fun Y hY => Neuner.mehr_alle14 R hn hY _ X nine rfl M⟩

end Kern
