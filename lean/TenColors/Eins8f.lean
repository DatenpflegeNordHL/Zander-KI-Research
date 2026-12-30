/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.Eins8e

open Finset
namespace Kern

section
variable {α : Type*} [DecidableEq α]

def eins8Cov (V : Finset α) (E : Finset (Finset α)) (i : ℕ) : Finset (Finset α) :=
  (V.powersetCard i).filter fun x => ∀ e ∈ E, ¬ Disjoint e x

theorem eins8_mem_cov {V : Finset α} {E : Finset (Finset α)} {i : ℕ} {x : Finset α} :
    x ∈ eins8Cov V E i ↔ (x ⊆ V ∧ x.card = i) ∧ ∀ e ∈ E, ¬ Disjoint e x := by
  rw [eins8Cov, mem_filter, mem_powersetCard]

theorem eins8_cov_binom (V : Finset α) (E : Finset (Finset α)) (i : ℕ) :
    (eins8Cov V E i).card ≤ binom V.card i := by
  rw [binom_eq, ← card_powersetCard]
  exact card_filter_le _ _

theorem eins8_cov_anti {V : Finset α} {E E' : Finset (Finset α)} (s : E' ⊆ E) (i : ℕ) :
    (eins8Cov V E i).card ≤ (eins8Cov V E' i).card := by
  refine card_le_card fun x hx => ?_
  obtain ⟨a, b⟩ := eins8_mem_cov.mp hx
  exact eins8_mem_cov.mpr ⟨a, fun e he => b e (s he)⟩

def eins8Grad (E : Finset (Finset α)) (z : α) : ℕ := (E.filter fun e => z ∈ e).card

def eins8Ohne (E : Finset (Finset α)) (z : α) : Finset (Finset α) := E.filter fun e => z ∉ e

def eins8Fern (E : Finset (Finset α)) (z : α) (N : Finset α) : Finset (Finset α) :=
  E.filter fun e => Disjoint e (insert z N)

def Eins8Graph (V : Finset α) (E : Finset (Finset α)) : Prop := ∀ e ∈ E, e.card = 2 ∧ e ⊆ V

theorem eins8_ohne_card (E : Finset (Finset α)) (z : α) :
    (eins8Ohne E z).card + eins8Grad E z = E.card := by
  have := card_filter_add_card_filter_not (s := E) (fun e => z ∈ e)
  unfold eins8Ohne eins8Grad
  omega

theorem Eins8Graph.ohne {V : Finset α} {E : Finset (Finset α)} (g : Eins8Graph V E) (z : α) :
    Eins8Graph (V.erase z) (eins8Ohne E z) := fun e he => by
  obtain ⟨eE, ze⟩ := mem_filter.mp he
  exact ⟨(g e eE).1, fun a ha => mem_erase.mpr ⟨fun r => ze (r ▸ ha), (g e eE).2 ha⟩⟩

theorem Eins8Graph.fern {V : Finset α} {E : Finset (Finset α)} (g : Eins8Graph V E) (z : α)
    (N : Finset α) : Eins8Graph (V.erase z \ N) (eins8Fern E z N) := fun e he => by
  obtain ⟨eE, ze⟩ := mem_filter.mp he
  have := fun a (ha : a ∈ e) => disjoint_left.mp ze ha
  refine ⟨(g e eE).1, fun a ha => mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun r => this a ha (by simp [r]),
    (g e eE).2 ha⟩, fun m => this a ha (mem_insert_of_mem m)⟩⟩

theorem eins8_grad_mono {E E' : Finset (Finset α)} (s : E' ⊆ E) (z : α) :
    eins8Grad E' z ≤ eins8Grad E z := card_le_card (filter_subset_filter _ s)

/-- Neighbours. -/
theorem Eins8Graph.nachbarn {V : Finset α} {E : Finset (Finset α)} (g : Eins8Graph V E) (z : α) :
    ∃ N ⊆ V.erase z, N.card = eins8Grad E z ∧ (∀ v ∈ N, {z, v} ∈ E) ∧
      ∀ e ∈ E, z ∈ e → ∃ v ∈ N, e = {z, v} := by
  have form (e) (eE : e ∈ E) (ze : z ∈ e) : ∃ v ∈ V.erase z, e = {z, v} := by
    obtain ⟨a, b, ab, rfl⟩ := card_eq_two.mp (g e eE).1
    have s := (g _ eE).2
    rcases mem_insert.mp ze with rfl | m
    · exact ⟨b, mem_erase.mpr ⟨ab.symm, s (by simp)⟩, rfl⟩
    · obtain rfl := mem_singleton.mp m
      exact ⟨a, mem_erase.mpr ⟨ab, s (by simp)⟩, pair_comm _ _⟩
  refine ⟨(V.erase z).filter fun v => {z, v} ∈ E, filter_subset _ _, ?_,
    fun v hv => (mem_filter.mp hv).2, fun e eE ze => ?_⟩
  · refine card_bij (fun v _ => {z, v}) (fun v hv => ?_) (fun v hv w hw r => ?_) fun e he => ?_
    · exact mem_filter.mpr ⟨(mem_filter.mp hv).2, by simp⟩
    · have vz := (mem_erase.mp (mem_filter.mp hv).1).1
      have : v ∈ ({z, w} : Finset α) := by rw [← r]; simp
      simpa [vz] using this
    · obtain ⟨eE, ze⟩ := mem_filter.mp he
      obtain ⟨v, hv, r⟩ := form e eE ze
      exact ⟨v, mem_filter.mpr ⟨hv, r ▸ eE⟩, r.symm⟩
  · obtain ⟨v, hv, r⟩ := form e eE ze
    exact ⟨v, mem_filter.mpr ⟨hv, r ▸ eE⟩, r⟩

theorem eins8_fern_card {E : Finset (Finset α)} {z : α} {N : Finset α}
    (all : ∀ e ∈ E, z ∈ e → ∃ v ∈ N, e = {z, v}) :
    E.card ≤ (eins8Fern E z N).card + ∑ v ∈ N, eins8Grad E v := by
  have sub : E ⊆ eins8Fern E z N ∪ N.biUnion fun v => E.filter fun e => v ∈ e := by
    intro e eE
    by_cases d : Disjoint e (insert z N)
    · exact mem_union_left _ (mem_filter.mpr ⟨eE, d⟩)
    · refine mem_union_right _ (mem_biUnion.mpr ?_)
      obtain ⟨a, ae, aN⟩ := not_disjoint_iff.mp d
      rcases mem_insert.mp aN with rfl | aN
      · obtain ⟨v, hv, r⟩ := all e eE ae
        exact ⟨v, hv, mem_filter.mpr ⟨eE, by rw [r]; simp⟩⟩
      · exact ⟨a, aN, mem_filter.mpr ⟨eE, ae⟩⟩
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  exact card_biUnion_le

theorem eins8_zweig {V : Finset α} {E : Finset (Finset α)} {z : α} {N : Finset α}
    (hN : ∀ v ∈ N, {z, v} ∈ E) (i : ℕ) :
    (eins8Cov V E i).card ≤
      (if 1 ≤ i then (eins8Cov (V.erase z) (eins8Ohne E z) (i-1)).card else 0) +
      (if N.card ≤ i then (eins8Cov (V.erase z \ N) (eins8Fern E z N) (i-N.card)).card else 0) := by
  rw [← card_filter_add_card_filter_not (s := eins8Cov V E i) (fun x => z ∈ x)]
  refine Nat.add_le_add ?_ ?_
  · split <;> rename_i h
    · refine card_le_card_of_injOn (fun x => x.erase z) (fun x hx => ?_) fun x hx y hy r => ?_
      · obtain ⟨hx, zx⟩ := mem_filter.mp (mem_coe.mp hx)
        obtain ⟨⟨a, b⟩, d⟩ := eins8_mem_cov.mp hx
        refine mem_coe.mpr (eins8_mem_cov.mpr ⟨⟨erase_subset_erase _ a, by
          rw [card_erase_of_mem zx, b]⟩, fun e he dis => ?_⟩)
        obtain ⟨eE, ze⟩ := mem_filter.mp he
        refine d e eE (disjoint_left.mpr fun a ae ax => ?_)
        exact disjoint_left.mp dis ae (mem_erase.mpr ⟨fun r => ze (r ▸ ae), ax⟩)
      · rw [← insert_erase (mem_filter.mp (mem_coe.mp hx)).2,
          ← insert_erase (mem_filter.mp (mem_coe.mp hy)).2]
        exact congrArg (insert z) r
    · rw [nonpos_iff_eq_zero, card_eq_zero]
      refine filter_eq_empty_iff.mpr fun x hx zx => h ?_
      rw [← (eins8_mem_cov.mp hx).1.2]
      exact card_pos.mpr ⟨z, zx⟩
  · have Nx {x} (hx : x ∈ (eins8Cov V E i).filter fun x => ¬ z ∈ x) : N ⊆ x := fun v hv => by
      obtain ⟨hx, zx⟩ := mem_filter.mp hx
      have := (eins8_mem_cov.mp hx).2 _ (hN v hv)
      by_contra vx
      exact this (by simp [zx, vx])
    split <;> rename_i h
    · refine card_le_card_of_injOn (fun x => x \ N) (fun x hx => ?_) fun x hx y hy r => ?_
      · have sub := Nx (mem_coe.mp hx)
        obtain ⟨hx, zx⟩ := mem_filter.mp (mem_coe.mp hx)
        obtain ⟨⟨a, b⟩, d⟩ := eins8_mem_cov.mp hx
        refine mem_coe.mpr (eins8_mem_cov.mpr ⟨⟨fun q hq => ?_, by
          rw [card_sdiff_of_subset sub, b]⟩, fun e he dis => ?_⟩)
        · obtain ⟨qx, qN⟩ := mem_sdiff.mp hq
          exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun r => zx (r ▸ qx), a qx⟩, qN⟩
        · obtain ⟨eE, ze⟩ := mem_filter.mp he
          refine d e eE (disjoint_left.mpr fun a ae ax => ?_)
          exact disjoint_left.mp dis ae (mem_sdiff.mpr ⟨ax, fun m =>
            disjoint_left.mp ze ae (mem_insert_of_mem m)⟩)
      · rw [← union_sdiff_of_subset (Nx (mem_coe.mp hx)),
          ← union_sdiff_of_subset (Nx (mem_coe.mp hy))]
        exact congrArg (N ∪ ·) r
    · rw [nonpos_iff_eq_zero, card_eq_zero]
      refine eq_empty_of_forall_notMem fun x hx => h ?_
      have := card_le_card (Nx hx)
      rwa [(eins8_mem_cov.mp (mem_filter.mp hx).1).1.2] at this

theorem eins8_rest_card {V N : Finset α} {z : α} (zV : z ∈ V) (NV : N ⊆ V.erase z) :
    (V.erase z \ N).card = V.card - 1 - N.card := by
  rw [card_sdiff_of_subset NV, card_erase_of_mem zV]

def eins8F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, n, _, _, i => binom n i
  | f+1, n, e, D, i => if e = 0 then binom n i else
      groesstes (List.range (min D e + 1)) fun d => if d = 0 then 0 else
        (if 1 ≤ i then eins8F f (n-1) (e-d) d (i-1) else 0) +
        (if d ≤ i then eins8F f (n-1-d) (e-d*d) d (i-d) else 0)

theorem eins8_F : ∀ (f : ℕ) {V : Finset α} {E : Finset (Finset α)} {e D : ℕ} (i : ℕ),
    Eins8Graph V E → e ≤ E.card → (∀ z, eins8Grad E z ≤ D) →
    (eins8Cov V E i).card ≤ eins8F f V.card e D i := by
  intro f
  induction f with
  | zero => exact fun i _ _ _ => eins8_cov_binom _ _ _
  | succ f ih =>
  intro V E e D i g eE deg
  by_cases e0 : e = 0
  · simp only [eins8F, e0, ite_true]; exact eins8_cov_binom _ _ _
  obtain ⟨E₀, sub, E₀e⟩ := exists_subset_card_eq eE
  refine (eins8_cov_anti sub i).trans ?_
  have g₀ : Eins8Graph V E₀ := fun x hx => g x (sub hx)
  obtain ⟨x₀, hx₀⟩ := card_pos.mp (show 0 < E₀.card by omega)
  obtain ⟨y₀, hy₀⟩ := card_pos.mp (show 0 < x₀.card by rw [(g₀ x₀ hx₀).1]; omega)
  obtain ⟨z, zV, max⟩ := exists_max_image V (eins8Grad E₀) ⟨y₀, (g₀ x₀ hx₀).2 hy₀⟩
  have all (v) : eins8Grad E₀ v ≤ eins8Grad E₀ z := by
    by_cases vV : v ∈ V
    · exact max v vV
    · unfold eins8Grad
      rw [filter_eq_empty_iff.mpr fun x hx vx => vV ((g₀ x hx).2 vx)]
      simp
  obtain ⟨N, NV, Nd, hN, hall⟩ := g₀.nachbarn z
  set d := eins8Grad E₀ z with hd
  have d0 : d ≠ 0 := by
    have := all y₀
    have : 0 < eins8Grad E₀ y₀ := card_pos.mpr ⟨x₀, mem_filter.mpr ⟨hx₀, hy₀⟩⟩
    omega
  have dD : d ≤ D := (eins8_grad_mono sub z).trans (deg z)
  have ohne := eins8_ohne_card E₀ z
  have fern := eins8_fern_card hall
  have sum : ∑ v ∈ N, eins8Grad E₀ v ≤ d * d := by
    refine (sum_le_card_nsmul N _ d fun v _ => all v).trans ?_
    rw [Nd, nsmul_eq_mul, Nat.cast_id]
  simp only [eins8F, e0, ite_false]
  have key := le_groesstes (l := List.range (min D e + 1)) (i := d) (f := fun d => if d = 0 then 0
    else (if 1 ≤ i then eins8F f (V.card-1) (e-d) d (i-1) else 0) +
        (if d ≤ i then eins8F f (V.card-1-d) (e-d*d) d (i-d) else 0))
    (List.mem_range.mpr (by omega))
  refine le_trans ?_ key
  simp only [d0, ite_false]
  refine (eins8_zweig hN i).trans ?_
  rw [Nd]
  refine Nat.add_le_add ?_ ?_
  · split
    · have := ih (V := V.erase z) (E := eins8Ohne E₀ z) (e := e-d) (D := d) (i-1) (g₀.ohne z)
        (by omega) fun v => (eins8_grad_mono (filter_subset _ _) v).trans (all v)
      rwa [card_erase_of_mem zV] at this
    · exact le_rfl
  · split
    · have := ih (V := V.erase z \ N) (E := eins8Fern E₀ z N) (e := e-d*d) (D := d) (i-d)
        (g₀.fern z N) (by omega) fun v => (eins8_grad_mono (filter_subset _ _) v).trans (all v)
      rwa [eins8_rest_card zV NV, Nd] at this
    · exact le_rfl

end
end Kern
