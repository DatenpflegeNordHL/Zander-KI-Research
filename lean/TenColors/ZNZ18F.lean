/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNZ18A

open Finset
namespace Kern.ZN.Z18
variable {k : ℕ} {c : Finset (Fin 18) → Fin k} {P L H : Finset (Fin k)} {f : Fin k}

noncomputable def Data.block (h : Data c P L H f) (s t : S) : Orders 18 :=
  (h.side s).filter fun p => h.flip.key (rev p) = t

theorem rev_hit (c : Finset (Fin 18) → Fin k) (p : O) {i : ℕ} (u : i ≤ 18) :
    cut (rev p) (18-i) ∈ treffer (dual c) f ↔ cut p i ∈ treffer c f := by
  rw [cut_rev _ _ (by omega),show 18-(18-i) = i by omega,mem_treffer,mem_treffer]
  have e : Offen (cut p i)ᶜ ↔ Offen (cut p i) :=
    ⟨fun a => by simpa using a.compl,fun a => a.compl⟩
  simp only [e,dual,compl_compl]

theorem Data.begin (h : Data c P L H f) {i} {p : O} (u : i ≤ 18)
    (a : cut p i ∈ treffer c f) : 3 ≤ i := by
  obtain ⟨o,b⟩ := mem_treffer.mp a
  by_contra! small
  exact h.avoid (mem_union_left _ (b ▸ h.old _ o (by rw [cut_size p _ u];omega)))

theorem Data.last (h : Data c P L H f) {p : O} {s : S} {j : ℕ}
    (e : h.key p = s) (u : j ≤ 18) (a : cut p j ∈ treffer c f)
    (top : ∀ i ≤ 18, cut p i ∈ treffer c f → i ≤ j) :
    j ≤ r s ∧ j ∈ endsF s := by
  have v := h.begin u a
  have w := h.flip.begin (by omega) ((rev_hit c p u).mpr a)
  have imp (b : r s ≤ j) : j = r s ∧ mode s = 2 := by
    have d := h.info e j b (by omega)
    rw [typ,ite_eq_left (mem_treffer.mp a).2] at d
    split at d <;> grind
  have g : j ≤ r s := by by_contra! b; have := (imp b.le).1;omega
  refine ⟨g,?_⟩
  by_cases m : mode s = 2
  · have := r_bounds s
    have d := h.info e _ le_rfl this.2
    rw [ite_eq_left rfl,m] at d
    have atR : cut p (r s) ∈ treffer c f := by
      refine mem_treffer.mpr ⟨offen_iff.mpr (by rw [cut_size _ _ (by omega)];omega),?_⟩
      unfold typ at d
      split_ifs at d <;> first | assumption | contradiction
    simp [endsF,m,le_antisymm g (top _ (by omega) atR)]
  · have lt : j < r s := lt_of_not_ge (fun b => m (imp b).2)
    exact (by decide +kernel : ∀ z : S, ∀ i : Fin 19, mode z ≠ 2 → 3 ≤ i.val → i.val < r z →
      i.val ∈ endsF z) s ⟨j,by omega⟩ m v lt

theorem Data.free (h : Data c P L H f) (s t : S) (w : W) :
    pay (h.block s t) (treffer c f) w 19 ≤
        hoechst 1 w (bot t) (endsF s) * (h.block s t).card := by
  let G := h.block s t
  let M := treffer c f
  let n := 18
  have nd : n ≤ 18 := le_rfl
  have hc := h.st.schmal f
  refine by_groups (ends M n) ?_
  rintro ⟨i,j⟩
  let D := G.filter (fun p => ends M n p = (i,j))
  change pay D _ _ _ ≤ _ * D.card
  by_cases any : ∃ p ∈ D, ∃ l ≤ n, cut p l ∈ M
  · obtain ⟨p,hp,l,ln,hr⟩ := any
    obtain ⟨pG,pe⟩ := mem_filter.mp hp
    have hn : (marks M n p).Nonempty := ⟨l,mem_filter.mpr ⟨mem_range.mpr (by omega),hr⟩⟩
    rw [ends, dite_eq_left hn, Prod.mk.injEq] at pe
    have il : i ≤ n := by
      rw [← pe.1]; exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (min'_mem _ hn)).1)
    have jl : j ≤ n := by
      rw [← pe.2]; exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (max'_mem _ hn)).1)
    have info (u) (hu : u ∈ D) := (ends_iff il jl).mp (mem_filter.mp hu).2
    obtain ⟨a,b,cov⟩ := info p hp
    have ij := (cov i il a).2
    obtain ⟨d1,d2⟩ := mem_filter.mp pG
    obtain ⟨jr,inB⟩ := h.last (mem_filter.mp d1).2 jl b (fun l lm z => (cov l lm z).2)
    have first (l) (lm : l ≤ 18) (z : cut (rev p) l ∈ treffer (dual c) f) : l ≤ 18-i := by
      have l' : 18-l ≤ 18 := by omega
      rw [← show 18-(18-l) = l by omega,rev_hit c p l'] at z
      have := (cov _ l' z).1
      omega
    obtain ⟨ir,inA⟩ := h.flip.last d2 (by omega) ((rev_hit c p il).mpr a) first
    have botA : i ∈ bot t := List.mem_map.mpr ⟨_,inA,by omega⟩
    have stable : Stable D i j := by
      intro u hu v eq
      obtain ⟨a,b,g⟩ := info u hu
      refine mem_filter.mpr ⟨?_,(ends_iff il jl).mpr
        ⟨by rwa [← eq i (.inl le_rfl)], by rwa [← eq j (.inr le_rfl)], ?_⟩⟩
      · obtain ⟨x,y⟩ := mem_filter.mp (mem_filter.mp hu).1
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h.locality
          (mem_filter.mp x).2 (fun z hz _ => eq z (by omega))⟩,h.flip.locality y ?_⟩
        intro z hz lo
        rw [cut_rev _ _ (by omega),cut_rev _ _ (by omega),eq _ (by omega)]
      · intro k kn km
        by_cases good : i ≤ k ∧ k ≤ j
        · exact good
        · apply g k kn
          rwa [eq k (by omega)]
    have sub : (range (j-i+1)).image (i + ·) ⊆ range (n+1) := by
      intro k hk
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hk
      have := mem_range.mp hl
      exact mem_range.mpr (by omega)
    unfold pay
    rw [← sum_subset sub, sum_image (fun _ _ _ _ he => Nat.add_left_cancel he)]
    · refine le_trans ?_ (Nat.mul_le_mul_right _ (preis_le botA inB ij))
      unfold preis
      rw [list_sum, sum_mul]
      refine sum_le_sum fun l hl => ?_
      have := mem_range.mp hl
      have b := rate hc (jl.trans nd) (Nat.le_add_right i l) (by omega) stable
        (fun u hu => .inl (info u hu).1) (fun u hu => .inl (info u hu).2.1) (w (i+l))
      rwa [Nat.add_sub_cancel_left] at b
    · intro k hk notin
      have zero : freq D M k = 0 := by
        refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun u hu hit => notin ?_)
        have := (info u hu).2.2 k (Nat.le_of_lt_succ (mem_range.mp hk)) hit
        exact mem_image.mpr ⟨k-i, mem_range.mpr (by omega), by omega⟩
      rw [zero,mul_zero]
  · have zero (r) (hr : r ∈ range (n+1)) : freq D M r = 0 := by
      refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun p hp h => ?_)
      exact any ⟨p,hp,r,Nat.le_of_lt_succ (mem_range.mp hr),h⟩
    exact (sum_eq_zero (fun r hr => by rw [zero r hr, mul_zero])).le.trans (Nat.zero_le _)

end Kern.ZN.Z18
