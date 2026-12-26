/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.DrittFuenf
import SevenColors.DrittRegel
import SevenColors.Paarvier

/-! # At most eight independent points

`KeinElf` is the result of the search on eleven points, proved in DrittBaum.lean.  It says: if `S`
is a nine-set without `C`-pairs and `x y` a `C`-pair outside, then one of `x, y` has a single
`C`-neighbour `s` in `S`, and `s` is one of at most four special points.  So eleven of the outer
points would contain no `C`-pair. -/

open Finset
namespace Kern.Dritt
open Neuner (anz anz_mono)
open Elfer (Elf)

variable {n : ℕ} {f : Finset (Fin n) → Option (Fin 3)} {t A B C : Fin 3}

/-- The search result. -/
def KeinElf : Prop := ∀ g : Finset (Fin 11) → Option (Fin 3), ¬ Elf g

/-- `s` has two `B`-neighbours in `S`, one of them, `l`, with no other. -/
def Blatt (f : Finset (Fin n) → Option (Fin 3)) (A B : Fin 3) (S : Finset (Fin n)) (s l : Fin n) :
    Prop := l ∈ S ∧ l ≠ s ∧ f {l, s} = some B ∧ (∀ i ∈ S, i ≠ l → i ≠ s → f {i, l} = some A) ∧
  ∃ k ∈ S, k ≠ l ∧ k ≠ s ∧ f {k, s} = some B

theorem Welt.nachbar (w : Welt f A B C) {S : Finset (Fin n)} (nine : S.card = 9)
    (ind : Unab f C S) {x : Fin n} (hx : x ∉ S) : ∃ i ∈ S, Adj f C x i := by
  by_contra no
  push Not at no
  have := w.hoch C _ _ Subset.rfl (ind.dazu no)
  rw [card_insert_of_notMem hx] at this
  omega

/-- The search result in the colouring. -/
theorem Welt.ausnahme (w : Welt f A B C) (hn : 24 ≤ n) (kein : KeinElf) {S : Finset (Fin n)}
    (nine : S.card = 9) (ind : Unab f C S) {x y : Fin n} (hx : x ∉ S) (hy : y ∉ S)
    (xy : Adj f C x y) : ∃ u v, (u = x ∧ v = y ∨ u = y ∧ v = x) ∧ ∃ s ∈ S, ∃ l, ∃ z ∈ S,
      Blatt f A B S s l ∧ f {s, u} = some C ∧ (∀ i ∈ S, i ≠ s → f {i, u} ≠ some C) ∧
      (z = s ∧ f {s, v} ≠ some C ∨ z ≠ s ∧ f {z, v} = some C) := by
  by_contra no
  obtain ⟨σ, sA, sB, sC⟩ : ∃ σ : Equiv.Perm (Fin 3), σ A = 0 ∧ σ B = 1 ∧ σ C = 2 := by
    have a := w.ab; have b := w.ac; have c := w.bc
    clear * - a b c; revert A B C; decide +kernel
  -- the points as an embedding
  let e0 : Fin 9 ↪ Fin n := (S.orderEmbOfFin nine).toEmbedding
  have e0S (i) : e0 i ∈ S := S.orderEmbOfFin_mem nine i
  have e0sur (p) (hp : p ∈ S) : ∃ i, e0 i = p := by
    have : univ.map e0 = S := eq_of_subset_of_card_le (fun x hx => by
      obtain ⟨i, _, rfl⟩ := mem_map.mp hx; exact e0S i) (by rw [card_map, nine]; simp)
    rw [← this] at hp
    obtain ⟨i, _, h⟩ := mem_map.mp hp
    exact ⟨i, h⟩
  let h : Fin 11 → Fin n := fun i => if c : i.val < 9 then e0 ⟨i, c⟩ else if i.val = 9 then x else y
  have h1 (i : Fin 11) (c : i.val < 9) : h i = e0 ⟨i, c⟩ := by simp [h, c]
  have h9 : h 9 = x := by simp [h]
  have h10 : h 10 = y := by simp [h]
  have hS (i : Fin 11) (c : i.val < 9) : h i ∈ S := by rw [h1 i c]; exact e0S _
  have hO (i : Fin 11) (c : 9 ≤ i.val) : h i = x ∧ i = 9 ∨ h i = y ∧ i = 10 := by
    have : i = 9 ∨ i = 10 := by omega
    rcases this with rfl | rfl
    · exact .inl ⟨h9, rfl⟩
    · exact .inr ⟨h10, rfl⟩
  have nS (i : Fin 11) (c : 9 ≤ i.val) : h i ∉ S := by
    rcases hO i c with ⟨k, -⟩ | ⟨k, -⟩ <;> rw [k] <;> assumption
  have inj : Function.Injective h := by
    intro i j k
    by_cases ci : i.val < 9 <;> by_cases cj : j.val < 9
    · rw [h1 i ci, h1 j cj] at k
      exact Fin.ext (Fin.mk.inj (e0.injective k))
    · exact absurd (k ▸ hS i ci) (nS j (by omega))
    · exact absurd (k ▸ hS j cj) (nS i (by omega))
    · rcases hO i (by omega) with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
        rcases hO j (by omega) with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · rfl
      · exact absurd (a.symm.trans (k.trans b)) xy.ne
      · exact absurd (b.symm.trans (k.symm.trans a)) xy.ne
      · rfl
  let e : Fin 11 ↪ Fin n := ⟨h, inj⟩
  let g : Finset (Fin 11) → Option (Fin 3) := fun X => (f (X.map e)).map σ
  have key (X t) : g X = some (σ t) ↔ f (X.map e) = some t := by
    change (f (X.map e)).map σ = some (σ t) ↔ _
    rw [Option.map_eq_some_iff]
    exact ⟨fun ⟨a, h, k⟩ => by rw [h, σ.injective k], fun h => ⟨_, h, rfl⟩⟩
  have pa (i j : Fin 11) : ({i, j} : Finset (Fin 11)).map e = {h i, h j} := by
    rw [map_insert, map_singleton]; rfl
  have k2 (i j : Fin 11) : g {i, j} = some 2 ↔ f {h i, h j} = some C := by rw [← sC, key, pa]
  have k1 (i j : Fin 11) : g {i, j} = some 1 ↔ f {h i, h j} = some B := by rw [← sB, key, pa]
  have k0 (i j : Fin 11) : g {i, j} = some 0 ↔ f {h i, h j} = some A := by rw [← sA, key, pa]
  have hR : Regeln17 g := w.R.umbenannt e σ
  have zahl (X : Finset (Fin 11)) (t : Fin 3) : anz g X (σ t) ≤ anz f (X.map e) t := by
    refine card_le_card_of_injOn (·.map e) (fun Q hQ => ?_) fun _ _ _ _ k => map_injective e k
    obtain ⟨a, b⟩ := mem_filter.mp hQ
    obtain ⟨a, c⟩ := mem_powersetCard.mp a
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨map_subset_map.mpr a, by rwa [card_map]⟩,
      (key _ _).mp b⟩
  have k3 (t : Fin 3) (t0 : t ≠ 0) : t = σ B ∨ t = σ C := by rw [sB, sC]; omega
  refine kein g ⟨hR, fun X c a b => ?_, fun t t0 X c => ?_, fun s t s0 t0 st X c six => ?_,
    fun X c hX => ?_, ?_, fun u hu => ?_, ?_⟩
  · -- colour `A` is blocked on every nine-set
    have big := (w.mehr (X.map e) (by rwa [card_map])).1
    have sum := (w.summe (X.map e))
    rw [card_map, c, show Nat.choose 9 2 = 36 from rfl] at sum
    have a0 : 6 ≤ anz g X 0 := by
      have p : 36 ≤ anz g X 0 + anz g X 1 + anz g X 2 := Neuner.summe hR c
      have q1 := zahl X B
      have q2 := zahl X C
      rw [sB] at q1
      rw [sC] at q2
      omega
    obtain ⟨t, ht⟩ := hR.neuner X c
    match t with
    | 0 => exact ht (gesperrt_paare Subset.rfl (by omega) a0)
    | 1 => exact ht a
    | 2 => exact ht b
  · rcases k3 t t0 with rfl | rfl
    · exact (zahl X B).trans (w.fuenf hn (by rw [card_map, c]))
    · exact (zahl X C).trans (w.symm.fuenf hn (by rw [card_map, c]))
  · have c' : (X.map e).card = 6 := by rwa [card_map]
    rcases k3 s s0 with rfl | rfl <;> rcases k3 t t0 with rfl | rfl
    · exact absurd rfl st
    · exact (zahl X C).trans (w.sechs_drei hn c' (six.trans (zahl X B)))
    · exact (zahl X B).trans (w.symm.sechs_drei hn c' (six.trans (zahl X C)))
    · exact absurd rfl st
  · obtain ⟨i, j, ij, rfl⟩ := card_eq_two.mp c
    rw [Ne, k2]
    exact fun k => ind _ (hS i (hX i (by simp))) _ (hS j (hX j (by simp)))
      ⟨fun e' => ij (inj e'), k⟩
  · rw [k2, h9, h10]; exact xy.2
  · obtain ⟨p, hp, a⟩ := w.nachbar nine ind (nS u hu)
    obtain ⟨i, rfl⟩ := e0sur p hp
    refine ⟨⟨i, by omega⟩, i.2, ?_⟩
    rw [k2, h1 _ i.2, pair_comm]
    exact a.2
  · intro u v s z l k hu hv uv hs hz hl hk kl ls ks c1 c2 c3 c4 c5 c6
    have ruck (p) (hp : p ∈ S) : ∃ i : Fin 11, i.val < 9 ∧ h i = p := by
      obtain ⟨i, rfl⟩ := e0sur p hp
      exact ⟨⟨i, by omega⟩, i.2, h1 _ i.2⟩
    refine no ⟨h u, h v, ?_, h s, hS s hs, h l, h z, hS z hz, ⟨hS l hl, fun e' => ls (inj e'),
      (k1 _ _).mp c3,
      fun p hp n1 n2 => ?_, h k, hS k hk, fun e' => kl (inj e'),
      fun e' => ks (inj e'), (k1 _ _).mp c5⟩, (k2 _ _).mp c1,
      fun p hp n1 => ?_, c6.imp (fun ⟨a, b⟩ => ⟨by rw [a], fun q => b ((k2 _ _).mpr q)⟩)
        fun ⟨a, b⟩ => ⟨fun q => a (inj q), (k2 _ _).mp b⟩⟩
    · rcases hO u hu with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases hO v hv with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · exact absurd rfl uv
      · exact .inl ⟨a, b⟩
      · exact .inr ⟨a, b⟩
      · exact absurd rfl uv
    · obtain ⟨i, hi, rfl⟩ := ruck p hp
      exact (k0 _ _).mp (c4 i hi (fun e' => n1 (by rw [e'])) fun e' => n2 (by rw [e']))
    · obtain ⟨i, hi, rfl⟩ := ruck p hp
      exact fun q => c2 i hi (fun e' => n1 (by rw [e'])) ((k2 _ _).mpr q)

/-- At most four special points. -/
theorem Welt.vier (w : Welt f A B C) {S M : Finset (Fin n)} (nine : S.card = 9) (MS : M ⊆ S)
    (h : ∀ s ∈ M, ∃ l, Blatt f A B S s l) : M.card ≤ 4 := by
  classical
  choose! l hl using h
  -- `l s` sees only `s`
  have nur (s) (hs : s ∈ M) (i) (hi : i ∈ S) (il : i ≠ l s) (b : f {i, l s} = some B) : i = s := by
    by_contra q
    have := (hl s hs).2.2.2.1 i hi il q
    rw [b] at this
    exact w.ab (Option.some.inj this).symm
  have sub : M.image l ⊆ S \ M := fun x hx => by
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hx
    refine mem_sdiff.mpr ⟨(hl s hs).1, fun hm => ?_⟩
    obtain ⟨k, hk, kl, ks, c⟩ := (hl _ hm).2.2.2.2
    exact kl ((nur s hs k hk ks c).trans
      (nur s hs (l (l s)) (hl _ hm).1 (hl _ hm).2.1 (hl _ hm).2.2.1).symm)
  have inj : Set.InjOn l M := fun s hs s' hs' e => by
    refine nur s' hs' s (MS hs) (fun e' => (hl s hs).2.1 (e.trans e'.symm)) ?_
    rw [pair_comm, ← e]; exact (hl s hs).2.2.1
  have c := card_le_card sub
  rw [card_image_of_injOn inj, card_sdiff_of_subset MS, nine] at c
  omega

/-- **Eight.**  At most eight points are pairwise not joined in colour `C`. -/
theorem Welt.acht (w : Welt f A B C) (hn : 24 ≤ n) (kein : KeinElf) (W : Finset (Fin n)) :
    Hoch f C W 8 := by
  classical
  intro S' _ ind'
  by_contra q
  obtain ⟨S, SS, nine⟩ := exists_subset_card_eq (show 9 ≤ S'.card by omega)
  have ind : Unab f C S := fun x hx y hy => ind' x (SS hx) y (SS hy)
  let M := S.filter fun s => ∃ l, Blatt f A B S s l
  have M4 : M.card ≤ 4 := w.vier nine (filter_subset _ _) fun s hs => (mem_filter.mp hs).2
  let D := (univ \ S).filter fun u => ∃ s ∈ M, f {s, u} = some C ∧
    ∀ i ∈ S, i ≠ s → f {i, u} ≠ some C
  have D4 : D.card ≤ 4 := by
    have h (u) (hu : u ∈ D) := (mem_filter.mp hu).2
    choose! s sM a b using h
    refine (card_le_card_of_injOn s sM fun u hu v hv e => ?_).trans M4
    by_contra uv
    have uS := draussen.mp (mem_filter.mp hu).1
    have vS := draussen.mp (mem_filter.mp hv).1
    by_cases ad : Adj f C u v
    · -- the exception is not met
      have kern {u v} (hu : u ∈ D) (hv : v ∈ D) (e : s u = s v) {s0 z} (hz : z ∈ S)
          (h0 : s0 ∈ S) (h1 : f {s0, u} = some C)
          (h2 : z = s0 ∧ f {s0, v} ≠ some C ∨ z ≠ s0 ∧ f {z, v} = some C) : False := by
        have e0 : s0 = s u := by
          by_contra q; exact b u hu s0 h0 q h1
        subst e0
        rcases h2 with ⟨-, h⟩ | ⟨ne, h⟩
        · rw [e] at h; exact h (a v hv)
        · exact b v hv z hz (e ▸ ne) h
      obtain ⟨u', v', k, s0, h0, l, z, hz, -, h1, -, h2⟩ := w.ausnahme hn kein nine ind uS vS ad
      rcases k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact kern hu hv e hz h0 h1 h2
      · exact kern hv hu e.symm hz h0 h1 h2
    · -- a nine-set with a tenth point
      have sS := (mem_filter.mp (sM u hu)).1
      have i1 : Unab f C (S.erase (s u)) := fun x hx y hy =>
        ind x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)
      have fr {v} (hv : v ∈ D) (e : s u = s v) (x) (hx : x ∈ S.erase (s u)) : ¬ Adj f C v x :=
        fun h => b v hv x (mem_of_mem_erase hx) (e ▸ (mem_erase.mp hx).1) h.symm.2
      have i2 := (i1.dazu (fr hv e)).dazu (v := u) fun x hx => by
        rcases mem_insert.mp hx with rfl | hx
        · exact ad
        · exact fr hu rfl x hx
      have := w.hoch C _ _ Subset.rfl i2
      rw [card_insert_of_notMem, card_insert_of_notMem fun h => vS (mem_of_mem_erase h),
        card_erase_of_mem sS, nine] at this
      · omega
      · intro h
        rcases mem_insert.mp h with h | h
        · exact uv h
        · exact uS (mem_of_mem_erase h)
  -- the other outer points contain no `C`-pair
  have frei : Unab f C ((univ \ S) \ D) := by
    intro x hx y hy ad
    obtain ⟨xO, xD⟩ := mem_sdiff.mp hx
    obtain ⟨yO, yD⟩ := mem_sdiff.mp hy
    obtain ⟨u, v, k, s, hs, l, z, -, bl, h1, h2, -⟩ :=
      w.ausnahme hn kein nine ind (draussen.mp xO) (draussen.mp yO) ad
    have sM : s ∈ M := mem_filter.mpr ⟨hs, l, bl⟩
    rcases k with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact xD (mem_filter.mpr ⟨xO, s, sM, h1, h2⟩)
    · exact yD (mem_filter.mpr ⟨yO, s, sM, h1, h2⟩)
  have := w.hoch C _ _ Subset.rfl frei
  have c := card_le_card_sdiff_add_card (t := D) (s := univ \ S)
  rw [card_univ_sdiff, nine] at c
  omega

end Kern.Dritt
