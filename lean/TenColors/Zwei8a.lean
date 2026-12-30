/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Neun

open Finset
namespace Kern

def Zwei8m {α : Type*} [DecidableEq α] (f : Finset α → Bool) (x y : α) (a : Bool) (S : Finset α) :
    Finset (Finset α) := (Zwei f a S).filter fun T => ¬ (x ∈ T ∧ y ∈ T)

/-- Leaf: the true colour is hit six times, the false one too if the set contains 0 and 1. -/
def zwei8_pruefe : ℕ → ℕ → Baum → Bool
  | R, B, .b m => (liste 9 m).length == 6 && Nat.ble 6 (zahl 9 R B (liste 9 m)) &&
      (!((liste 9 m).contains 0 && (liste 9 m).contains 1) || Nat.ble 6 (zahl 9 B R (liste 9 m)))
      && !R.testBit 1 && !B.testBit 1
  | R, B, .a e l r => zwei8_pruefe (R ||| 2^e) B l && zwei8_pruefe R (B ||| 2^e) r

theorem zwei8_ohne {M : ℕ} (M1 : M.testBit 1 = false) {T : List ℕ} (st : T.Pairwise (· < ·))
    (e : enthalten 9 M T = true) : ¬ (0 ∈ T ∧ 1 ∈ T) := by
  rintro ⟨h0, h1⟩
  have := maske_bit 9 st h0 h1 (by omega)
  rw [← beq_iff_eq.mp e, Nat.testBit_and, Bool.and_eq_true] at this
  simp [M1] at this

theorem zwei8_zahl {g : Finset ℕ → Bool} {a : Bool} {R B : ℕ} (hR : Passt 9 g a R)
    (hB : Passt 9 g (!a) B) (R1 : R.testBit 1 = false) (B1 : B.testBit 1 = false)
    {l : List ℕ} (st : l.Pairwise (· < ·)) (lt : ∀ i ∈ l, i < 9) :
    zahl 9 R B l ≤ (Zwei8m g 0 1 a l.toFinset).card := by
  have nd : l.Nodup := st.imp fun h => h.ne
  have one (k M : ℕ) : ((((l.sublistsLen k).filter (enthalten 9 M)).map List.toFinset).toFinset).card
      = (l.sublistsLen k).countP (enthalten 9 M) := by
    rw [List.toFinset_card_of_nodup, List.length_map, List.countP_eq_length_filter]
    refine List.Nodup.map_on ?_ ((List.nodup_sublistsLen k nd).filter _)
    intro A hA C hC e
    have sA := st.sublist (List.mem_sublistsLen.mp (List.mem_filter.mp hA).1).1
    have sC := st.sublist (List.mem_sublistsLen.mp (List.mem_filter.mp hC).1).1
    exact List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h h' => by omega) sA sC
      ((List.toFinset_eq_iff_perm_dedup.mp e).trans (by
        rw [List.Nodup.dedup (sC.imp fun h => h.ne)]) |> fun p => by
        rwa [List.Nodup.dedup (sA.imp fun h => h.ne)] at p)
  have inf (k M : ℕ) (M1 : M.testBit 1 = false) (T : Finset ℕ)
      (hT : T ∈ (((l.sublistsLen k).filter (enthalten 9 M)).map List.toFinset).toFinset) :
      T ⊆ l.toFinset ∧ T.card = k ∧ ¬ (0 ∈ T ∧ 1 ∈ T) ∧
        ∀ (c : Bool), Passt 9 g c M → ∀ P ⊆ T, P.card = 2 → g P = c := by
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hT)
    obtain ⟨hA, e⟩ := List.mem_filter.mp hA
    obtain ⟨sub, len⟩ := List.mem_sublistsLen.mp hA
    have sA := st.sublist sub
    exact ⟨fun x hx => List.mem_toFinset.mpr (sub.subset (List.mem_toFinset.mp hx)),
      by rw [List.toFinset_card_of_nodup (sA.imp fun h => h.ne), len],
      by simpa using zwei8_ohne M1 sA e,
      fun c p P PT P2 => p.paar sA (fun i hi => lt i (sub.subset hi)) e PT P2⟩
  unfold zahl
  rw [← one 2 R, ← one 4 B, ← card_union_of_disjoint (disjoint_left.mpr fun T h h' => by
    have := (inf _ _ R1 T h).2.1; have := (inf _ _ B1 T h').2.1; omega)]
  refine card_le_card fun T hT => ?_
  rcases mem_union.mp hT with h | h
  · obtain ⟨s, c, n, p⟩ := inf _ _ R1 T h
    exact mem_filter.mpr ⟨mem_zwei.mpr ⟨s, .inl ⟨c, p a hR T (Subset.refl _) c⟩⟩, n⟩
  · obtain ⟨s, c, n, p⟩ := inf _ _ B1 T h
    exact mem_filter.mpr ⟨mem_zwei.mpr ⟨s, .inr ⟨c, p _ hB⟩⟩, n⟩

theorem zwei8_wahr {g : Finset ℕ → Bool} (t : Baum) :
    ∀ R B, Passt 9 g true R → Passt 9 g false B → zwei8_pruefe R B t = true →
      ∃ S ⊆ range 9, S.card = 6 ∧ 6 ≤ (Zwei8m g 0 1 true S).card ∧
        (0 ∈ S → 1 ∈ S → 6 ≤ (Zwei8m g 0 1 false S).card) := by
  induction t with
  | b m =>
    intro R B hR hB h
    have st : (liste 9 m).Pairwise (· < ·) := List.pairwise_lt_range.filter _
    have lt : ∀ i ∈ liste 9 m, i < 9 := fun i hi => List.mem_range.mp (List.mem_filter.mp hi).1
    simp only [zwei8_pruefe, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
      Nat.ble_eq] at h
    obtain ⟨⟨⟨⟨len, h1⟩, h2⟩, R1⟩, B1⟩ := h
    refine ⟨(liste 9 m).toFinset, fun i hi => mem_range.mpr (lt i (List.mem_toFinset.mp hi)),
      by rw [List.toFinset_card_of_nodup (st.imp fun h => h.ne), len],
      h1.trans (zwei8_zahl hR hB R1 B1 st lt), fun a b => ?_⟩
    refine (h2.resolve_left ?_).trans (zwei8_zahl hB hR B1 R1 st lt)
    simp [List.mem_toFinset.mp a, List.mem_toFinset.mp b]
  | a e l r il ir =>
    intro R B hR hB h
    simp only [zwei8_pruefe, Bool.and_eq_true] at h
    cases c : g {e / 9, e % 9} with
    | true => exact il _ _ (hR.zu c) hB h.1
    | false => exact ir _ _ hR (hB.zu c) h.2

/-- Transport to nine distinct points `x, y, ...`. -/
theorem zwei8_liste {α : Type*} [DecidableEq α] (f : Finset α → Bool) {R B : ℕ} {t : Baum}
    (h : zwei8_pruefe R B t = true) (x y : α) (r : List α) (len : r.length = 7)
    (nd : (x :: y :: r).Nodup)
    (hR : Passt 9 (fun T => f (T.image fun i => (x :: y :: r).getD i x)) true R)
    (hB : Passt 9 (fun T => f (T.image fun i => (x :: y :: r).getD i x)) false B) :
    ∃ S ⊆ (x :: y :: r).toFinset, S.card = 6 ∧ 6 ≤ (Zwei8m f x y true S).card ∧
      (x ∈ S → y ∈ S → 6 ≤ (Zwei8m f x y false S).card) := by
  obtain ⟨S, S9, S6, h1, h2⟩ := zwei8_wahr t R B hR hB h
  set L := x :: y :: r with hL
  have L9 : L.length = 9 := by simp [hL, len]
  have inj : ∀ i < 9, ∀ j < 9, L.getD i x = L.getD j x → i = j := by
    intro i hi j hj e
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at e
    exact (nd.getElem_inj_iff).mp e
  have injS {T : Finset ℕ} (TS : T ⊆ S) : Set.InjOn (fun i => L.getD i x) T := fun i hi j hj e =>
    inj i (mem_range.mp (S9 (TS (mem_coe.mp hi)))) j (mem_range.mp (S9 (TS (mem_coe.mp hj)))) e
  have p0 {T : Finset ℕ} (TS : T ⊆ S) (m : x ∈ T.image fun i => L.getD i x) : 0 ∈ T := by
    obtain ⟨i, hi, e⟩ := mem_image.mp m
    rwa [← inj i (mem_range.mp (S9 (TS hi))) 0 (by omega) (e.trans (by simp [hL]))]
  have p1 {T : Finset ℕ} (TS : T ⊆ S) (m : y ∈ T.image fun i => L.getD i x) : 1 ∈ T := by
    obtain ⟨i, hi, e⟩ := mem_image.mp m
    rwa [← inj i (mem_range.mp (S9 (TS hi))) 1 (by omega) (e.trans (by simp [hL]))]
  have mono (a : Bool) : (Zwei8m (fun T => f (T.image fun i => L.getD i x)) 0 1 a S).card ≤
      (Zwei8m f x y a (S.image fun i => L.getD i x)).card := by
    refine card_le_card_of_injOn (fun T => T.image fun i => L.getD i x) ?_ ?_
    · intro T hT
      obtain ⟨hT, n⟩ := mem_filter.mp (mem_coe.mp hT)
      obtain ⟨sub, h⟩ := mem_zwei.mp hT
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_zwei.mpr ⟨image_subset_image sub, ?_⟩,
        fun ⟨a, b⟩ => n ⟨p0 sub a, p1 sub b⟩⟩)
      rw [card_image_of_injOn (injS sub)]
      refine h.imp id fun ⟨h4, h⟩ => ⟨h4, fun P PT P2 => ?_⟩
      obtain ⟨Q, QT, rfl⟩ := subset_image_iff.mp PT
      exact h Q (by exact_mod_cast QT) (by
        rwa [card_image_of_injOn (injS (Subset.trans (by exact_mod_cast QT) sub))] at P2)
    · intro A hA C hC e
      have a1 := (mem_zwei.mp (mem_filter.mp (mem_coe.mp hA)).1).1
      have c1 := (mem_zwei.mp (mem_filter.mp (mem_coe.mp hC)).1).1
      have half (A C : Finset ℕ) (hA : A ⊆ S) (hC : C ⊆ S)
          (e : (A.image fun i => L.getD i x) = C.image fun i => L.getD i x) : A ⊆ C := by
        intro z hz
        have : L.getD z x ∈ C.image fun i => L.getD i x := e ▸ mem_image_of_mem _ hz
        obtain ⟨w, hw, eq⟩ := mem_image.mp this
        rwa [← injS (Subset.refl _) (hC hw) (hA hz) eq]
      exact Subset.antisymm (half A C a1 c1 e) (half C A c1 a1 e.symm)
  refine ⟨S.image fun i => L.getD i x, fun z hz => ?_, by rw [card_image_of_injOn (injS
    (Subset.refl _)), S6], h1.trans (mono true), fun a b =>
      (h2 (p0 (Subset.refl _) a) (p1 (Subset.refl _) b)).trans (mono false)⟩
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
  have := mem_range.mp (S9 hi)
  simp only [List.getD_eq_getElem _ _ (show i < L.length by omega)]
  exact List.mem_toFinset.mpr (List.getElem_mem _)

section
open Baum
set_option maxRecDepth 100000

/-- Eight points, the edges 01, 02, 03 are true. -/
def zwei8_baum3 : Baum :=
  a 10 (a 11 (a 19 (b 63) (a 4 (b 63) (a 12 (b 63) (a 5 (b 63) (a 13 (b 63) (a 6 (b 95) (a 14 (b
  95) (a 7 (b 159) (a 15 (b 159) (a 22 (b 95) (a 30 (b 95) (a 20 (b 63) (a 28 (b 63) (a 21 (b 63)
  (a 29 (b 63) (a 23 (b 159) (a 31 (b 159) (a 37 (b 63) (b 63))))))))))))))))))) (a 19 (a 4 (b 63)
  (a 20 (b 63) (a 5 (b 63) (a 21 (b 63) (a 6 (b 95) (a 22 (b 95) (a 7 (b 159) (a 23 (b 159) (a 14
  (b 95) (a 30 (b 95) (a 12 (b 63) (a 28 (b 63) (a 13 (b 63) (a 29 (b 63) (a 15 (b 159) (a 31 (b
  159) (a 37 (b 63) (b 63)))))))))))))))))) (a 4 (a 12 (b 63) (a 20 (b 63) (a 28 (b 63) (a 5 (b
  63) (a 6 (b 95) (a 7 (b 159) (a 13 (b 63) (a 21 (b 63) (a 29 (b 63) (a 37 (b 63) (b
  63))))))))))) (a 5 (a 13 (b 63) (a 21 (b 63) (a 29 (b 63) (a 6 (b 111) (a 7 (b 175) (a 12 (b 63)
  (a 20 (b 63) (a 28 (b 63) (a 37 (b 63) (b 63)))))))))) (a 6 (a 14 (b 95) (a 22 (b 95) (a 30 (b
  95) (a 7 (b 207) (a 12 (b 95) (a 20 (b 95) (a 28 (b 95) (a 38 (b 95) (b 95))))))))) (a 7 (a 15
  (b 159) (a 23 (b 159) (a 31 (b 159) (a 12 (b 159) (a 20 (b 159) (a 28 (b 159) (a 39 (b 159) (b
  159)))))))) (a 12 (a 20 (b 63) (a 28 (b 63) (a 13 (b 63) (a 14 (b 95) (a 15 (b 159) (a 21 (b 63)
  (a 22 (b 95) (a 23 (b 159) (a 29 (b 63) (a 37 (b 63) (b 63))))))))))) (a 20 (a 28 (b 63) (a 21
  (b 63) (a 22 (b 95) (a 23 (b 159) (a 13 (b 63) (a 14 (b 95) (a 15 (b 159) (a 29 (b 63) (a 37 (b
  63) (b 63)))))))))) (a 13 (a 21 (b 63) (a 29 (b 63) (a 14 (b 111) (a 15 (b 175) (a 22 (b 111) (a
  23 (b 175) (a 28 (b 63) (a 37 (b 63) (b 63))))))))) (a 21 (a 29 (b 63) (a 22 (b 111) (a 23 (b
  175) (a 14 (b 111) (a 15 (b 175) (a 28 (b 63) (a 37 (b 63) (b 63)))))))) (a 14 (a 22 (b 95) (a
  30 (b 95) (a 15 (b 207) (a 23 (b 207) (a 28 (b 95) (a 38 (b 95) (b 95))))))) (a 22 (a 30 (b 95)
  (a 23 (b 207) (a 15 (b 207) (a 28 (b 95) (a 38 (b 95) (b 95)))))) (a 15 (a 23 (b 159) (a 31 (b
  159) (a 28 (b 159) (a 39 (b 159) (b 159))))) (a 23 (a 31 (b 159) (a 28 (b 159) (a 39 (b 159) (b
  159)))) (a 28 (a 29 (b 63) (a 30 (b 95) (a 31 (b 159) (a 46 (a 47 (a 55 (b 231) (b 207)) (b
  175)) (b 111))))) (a 29 (a 30 (b 111) (a 31 (b 175) (a 38 (a 39 (a 55 (b 215) (b 207)) (b 159))
  (b 95)))) (a 37 (a 30 (a 31 (b 207) (a 39 (a 47 (b 183) (b 175)) (b 159))) (a 38 (a 46 (b 119)
  (b 111)) (b 95))) (b 63)))))))))))))))))) (a 11 (a 19 (a 4 (b 63) (a 28 (b 63) (a 5 (b 63) (a 29
  (b 63) (a 6 (b 95) (a 30 (b 95) (a 7 (b 159) (a 31 (b 159) (a 14 (b 95) (a 22 (b 95) (a 12 (b
  63) (a 20 (b 63) (a 13 (b 63) (a 21 (b 63) (a 15 (b 159) (a 23 (b 159) (a 37 (b 63) (b
  63)))))))))))))))))) (a 4 (a 12 (b 63) (a 28 (b 63) (a 20 (b 63) (a 5 (b 63) (a 6 (b 95) (a 7 (b
  159) (a 13 (b 63) (a 29 (b 63) (a 21 (b 63) (a 37 (b 63) (b 63))))))))))) (a 5 (a 13 (b 63) (a
  29 (b 63) (a 21 (b 63) (a 6 (b 111) (a 7 (b 175) (a 12 (b 63) (a 28 (b 63) (a 20 (b 63) (a 37 (b
  63) (b 63)))))))))) (a 6 (a 14 (b 95) (a 30 (b 95) (a 22 (b 95) (a 7 (b 207) (a 12 (b 95) (a 28
  (b 95) (a 20 (b 95) (a 38 (b 95) (b 95))))))))) (a 7 (a 15 (b 159) (a 31 (b 159) (a 23 (b 159)
  (a 12 (b 159) (a 28 (b 159) (a 20 (b 159) (a 39 (b 159) (b 159)))))))) (a 12 (a 28 (b 63) (a 20
  (b 63) (a 13 (b 63) (a 14 (b 95) (a 15 (b 159) (a 29 (b 63) (a 30 (b 95) (a 31 (b 159) (a 21 (b
  63) (a 37 (b 63) (b 63))))))))))) (a 28 (a 20 (b 63) (a 29 (b 63) (a 30 (b 95) (a 31 (b 159) (a
  13 (b 63) (a 14 (b 95) (a 15 (b 159) (a 21 (b 63) (a 37 (b 63) (b 63)))))))))) (a 13 (a 29 (b
  63) (a 21 (b 63) (a 14 (b 111) (a 15 (b 175) (a 30 (b 111) (a 31 (b 175) (a 20 (b 63) (a 37 (b
  63) (b 63))))))))) (a 29 (a 21 (b 63) (a 30 (b 111) (a 31 (b 175) (a 14 (b 111) (a 15 (b 175) (a
  20 (b 63) (a 37 (b 63) (b 63)))))))) (a 14 (a 30 (b 95) (a 22 (b 95) (a 15 (b 207) (a 31 (b 207)
  (a 20 (b 95) (a 38 (b 95) (b 95))))))) (a 30 (a 22 (b 95) (a 31 (b 207) (a 15 (b 207) (a 20 (b
  95) (a 38 (b 95) (b 95)))))) (a 15 (a 31 (b 159) (a 23 (b 159) (a 20 (b 159) (a 39 (b 159) (b
  159))))) (a 31 (a 23 (b 159) (a 20 (b 159) (a 39 (b 159) (b 159)))) (a 20 (a 21 (b 63) (a 22 (b
  95) (a 23 (b 159) (a 46 (a 47 (a 55 (b 235) (b 207)) (b 175)) (b 111))))) (a 21 (a 22 (b 111) (a
  23 (b 175) (a 38 (a 39 (a 55 (b 219) (b 207)) (b 159)) (b 95)))) (a 37 (a 22 (a 23 (b 207) (a 39
  (a 47 (b 187) (b 175)) (b 159))) (a 38 (a 46 (b 123) (b 111)) (b 95))) (b 63))))))))))))))))) (a
  19 (a 4 (a 20 (b 63) (a 28 (b 63) (a 12 (b 63) (a 5 (b 63) (a 6 (b 95) (a 7 (b 159) (a 21 (b 63)
  (a 29 (b 63) (a 13 (b 63) (a 37 (b 63) (b 63))))))))))) (a 5 (a 21 (b 63) (a 29 (b 63) (a 13 (b
  63) (a 6 (b 111) (a 7 (b 175) (a 20 (b 63) (a 28 (b 63) (a 12 (b 63) (a 37 (b 63) (b
  63)))))))))) (a 6 (a 22 (b 95) (a 30 (b 95) (a 14 (b 95) (a 7 (b 207) (a 20 (b 95) (a 28 (b 95)
  (a 12 (b 95) (a 38 (b 95) (b 95))))))))) (a 7 (a 23 (b 159) (a 31 (b 159) (a 15 (b 159) (a 20 (b
  159) (a 28 (b 159) (a 12 (b 159) (a 39 (b 159) (b 159)))))))) (a 20 (a 28 (b 63) (a 12 (b 63) (a
  21 (b 63) (a 22 (b 95) (a 23 (b 159) (a 29 (b 63) (a 30 (b 95) (a 31 (b 159) (a 13 (b 63) (a 37
  (b 63) (b 63))))))))))) (a 28 (a 12 (b 63) (a 29 (b 63) (a 30 (b 95) (a 31 (b 159) (a 21 (b 63)
  (a 22 (b 95) (a 23 (b 159) (a 13 (b 63) (a 37 (b 63) (b 63)))))))))) (a 21 (a 29 (b 63) (a 13 (b
  63) (a 22 (b 111) (a 23 (b 175) (a 30 (b 111) (a 31 (b 175) (a 12 (b 63) (a 37 (b 63) (b
  63))))))))) (a 29 (a 13 (b 63) (a 30 (b 111) (a 31 (b 175) (a 22 (b 111) (a 23 (b 175) (a 12 (b
  63) (a 37 (b 63) (b 63)))))))) (a 22 (a 30 (b 95) (a 14 (b 95) (a 23 (b 207) (a 31 (b 207) (a 12
  (b 95) (a 38 (b 95) (b 95))))))) (a 30 (a 14 (b 95) (a 31 (b 207) (a 23 (b 207) (a 12 (b 95) (a
  38 (b 95) (b 95)))))) (a 23 (a 31 (b 159) (a 15 (b 159) (a 12 (b 159) (a 39 (b 159) (b 159)))))
  (a 31 (a 15 (b 159) (a 12 (b 159) (a 39 (b 159) (b 159)))) (a 12 (a 13 (b 63) (a 14 (b 95) (a 15
  (b 159) (a 46 (a 47 (a 55 (b 237) (b 207)) (b 175)) (b 111))))) (a 13 (a 14 (b 111) (a 15 (b
  175) (a 38 (a 39 (a 55 (b 221) (b 207)) (b 159)) (b 95)))) (a 37 (a 14 (a 15 (b 207) (a 39 (a 47
  (b 189) (b 175)) (b 159))) (a 38 (a 46 (b 125) (b 111)) (b 95))) (b 63)))))))))))))))) (a 4 (a
  12 (a 20 (b 63) (a 28 (b 63) (a 5 (b 63) (a 6 (b 95) (a 7 (b 159) (a 13 (b 63) (a 37 (b 63) (a
  21 (b 63) (a 29 (b 63) (b 63)))))))))) (a 20 (a 28 (b 63) (a 5 (b 63) (a 6 (b 95) (a 7 (b 159)
  (a 21 (b 63) (a 37 (b 63) (a 13 (b 63) (a 29 (b 63) (b 63))))))))) (a 28 (a 5 (b 63) (a 6 (b 95)
  (a 7 (b 159) (a 29 (b 63) (a 37 (b 63) (a 13 (b 63) (a 21 (b 63) (b 63)))))))) (a 5 (b 63) (a 6
  (b 95) (a 7 (b 159) (a 13 (b 63) (a 21 (b 63) (a 29 (b 63) (b 63)))))))))) (a 5 (a 13 (a 21 (b
  63) (a 29 (b 63) (a 6 (b 111) (a 7 (b 175) (a 12 (b 63) (a 37 (b 63) (a 20 (b 63) (a 28 (b 63)
  (b 63))))))))) (a 21 (a 29 (b 63) (a 6 (b 111) (a 7 (b 175) (a 20 (b 63) (a 37 (b 63) (a 12 (b
  63) (a 28 (b 63) (b 63)))))))) (a 29 (a 6 (b 111) (a 7 (b 175) (a 28 (b 63) (a 37 (b 63) (a 12
  (b 63) (a 20 (b 63) (b 63))))))) (a 6 (b 111) (a 7 (b 175) (a 12 (b 63) (a 20 (b 63) (a 28 (b
  63) (b 63))))))))) (a 6 (a 14 (a 22 (b 95) (a 30 (b 95) (a 7 (b 207) (a 12 (b 95) (a 38 (b 95)
  (a 20 (b 95) (a 28 (b 95) (b 95)))))))) (a 22 (a 30 (b 95) (a 7 (b 207) (a 20 (b 95) (a 38 (b
  95) (a 12 (b 95) (a 28 (b 95) (b 95))))))) (a 30 (a 7 (b 207) (a 28 (b 95) (a 38 (b 95) (a 12 (b
  95) (a 20 (b 95) (b 95)))))) (a 7 (b 207) (a 12 (b 95) (a 20 (b 95) (a 28 (b 95) (b 95))))))))
  (a 7 (a 15 (a 23 (b 159) (a 31 (b 159) (a 12 (b 159) (a 39 (b 159) (a 20 (b 159) (a 28 (b 159)
  (b 159))))))) (a 23 (a 31 (b 159) (a 20 (b 159) (a 39 (b 159) (a 12 (b 159) (a 28 (b 159) (b
  159)))))) (a 31 (a 28 (b 159) (a 39 (b 159) (a 12 (b 159) (a 20 (b 159) (b 159))))) (a 12 (b
  159) (a 20 (b 159) (a 28 (b 159) (b 159))))))) (a 12 (a 20 (a 28 (b 63) (a 37 (b 63) (a 13 (b
  63) (a 21 (b 63) (a 29 (b 63) (b 63)))))) (a 28 (a 37 (b 63) (a 13 (b 63) (a 29 (b 63) (a 21 (b
  63) (b 63))))) (a 13 (a 21 (b 63) (a 29 (b 63) (a 37 (b 63) (b 63)))) (a 14 (a 22 (b 95) (a 30
  (b 95) (a 38 (b 95) (b 95)))) (a 15 (a 23 (b 159) (a 31 (b 159) (a 39 (b 159) (b 159)))) (a 21
  (a 29 (b 63) (a 37 (b 63) (a 22 (a 46 (b 111) (a 30 (b 95) (b 111))) (a 30 (a 46 (b 111) (a 38
  (b 95) (a 23 (a 31 (b 159) (a 47 (b 175) (b 175))) (a 31 (a 55 (b 207) (b 207)) (a 39 (b 159) (b
  159)))))) (a 46 (b 111) (b 111)))))) (a 29 (a 37 (b 63) (a 30 (a 46 (b 111) (a 22 (b 95) (b
  111))) (a 22 (a 46 (b 111) (a 38 (b 95) (a 23 (a 31 (b 159) (a 55 (b 207) (b 207))) (a 31 (a 47
  (b 175) (b 175)) (a 39 (b 159) (b 159)))))) (a 46 (b 111) (b 111))))) (a 37 (b 63) (b
  63))))))))) (a 20 (a 28 (a 37 (b 63) (a 21 (b 63) (a 29 (b 63) (a 13 (b 63) (b 63))))) (a 21 (a
  13 (b 63) (a 29 (b 63) (a 37 (b 63) (b 63)))) (a 22 (a 14 (b 95) (a 30 (b 95) (a 38 (b 95) (b
  95)))) (a 23 (a 15 (b 159) (a 31 (b 159) (a 39 (b 159) (b 159)))) (a 13 (a 29 (b 63) (a 37 (b
  63) (a 14 (a 46 (b 111) (a 30 (b 95) (b 111))) (a 30 (a 46 (b 111) (a 38 (b 95) (a 15 (a 31 (b
  159) (a 47 (b 175) (b 175))) (a 31 (a 55 (b 207) (b 207)) (a 39 (b 159) (b 159)))))) (a 46 (b
  111) (b 111)))))) (a 29 (a 37 (b 63) (a 30 (a 46 (b 111) (a 14 (b 95) (b 111))) (a 14 (a 46 (b
  111) (a 38 (b 95) (a 15 (a 31 (b 159) (a 55 (b 207) (b 207))) (a 31 (a 47 (b 175) (b 175)) (a 39
  (b 159) (b 159)))))) (a 46 (b 111) (b 111))))) (a 37 (b 63) (b 63)))))))) (a 28 (a 29 (a 13 (b
  63) (a 21 (b 63) (a 37 (b 63) (b 63)))) (a 30 (a 14 (b 95) (a 22 (b 95) (a 38 (b 95) (b 95))))
  (a 31 (a 15 (b 159) (a 23 (b 159) (a 39 (b 159) (b 159)))) (a 13 (a 21 (b 63) (a 37 (b 63) (a 14
  (a 46 (b 111) (a 22 (b 95) (b 111))) (a 22 (a 46 (b 111) (a 38 (b 95) (a 15 (a 23 (b 159) (a 47
  (b 175) (b 175))) (a 23 (a 55 (b 207) (b 207)) (a 39 (b 159) (b 159)))))) (a 46 (b 111) (b
  111)))))) (a 21 (a 37 (b 63) (a 22 (a 46 (b 111) (a 14 (b 95) (b 111))) (a 14 (a 46 (b 111) (a
  38 (b 95) (a 15 (a 23 (b 159) (a 55 (b 207) (b 207))) (a 23 (a 47 (b 175) (b 175)) (a 39 (b 159)
  (b 159)))))) (a 46 (b 111) (b 111))))) (a 37 (b 63) (b 63))))))) (a 13 (a 21 (b 63) (a 29 (b 63)
  (a 37 (b 63) (b 63)))) (a 21 (a 29 (b 63) (a 37 (b 63) (b 63))) (a 29 (a 37 (b 63) (b 63)) (a 37
  (b 63) (b 63))))))))))))))

theorem zwei8_baum3_ok : pruefe 8 (fun _ a => a) (0 ||| 2^1 ||| 2^2 ||| 2^3) 0 zwei8_baum3 = true :=
  by decide +kernel

/-- Neighbours of 0 and 1: both 2, 3. -/
def zwei8_baum22 : Baum :=
  a 21 (a 22 (a 31 (a 23 (b 125) (a 32 (b 125) (b 63))) (a 23 (a 32 (b 125) (b 63)) (b 63))) (a 31
  (a 32 (a 23 (b 125) (b 63)) (b 63)) (a 23 (b 63) (a 32 (b 63) (a 24 (b 95) (a 33 (b 95) (a 25 (b
  159) (a 34 (b 159) (a 26 (b 287) (a 35 (b 287) (a 41 (b 63) (a 42 (b 95) (a 51 (b 111) (b
  125)))))))))))))) (a 22 (a 31 (a 23 (a 32 (b 125) (b 63)) (b 63)) (a 23 (b 63) (a 24 (b 95) (a
  25 (b 159) (a 26 (b 287) (a 32 (b 63) (a 33 (b 95) (a 34 (b 159) (a 35 (b 287) (a 41 (b 63) (a
  42 (b 95) (a 51 (a 43 (b 159) (a 52 (a 61 (a 53 (a 62 (b 485) (a 71 (b 485) (b 492))) (a 44 (b
  287) (b 317))) (b 221)) (b 189))) (b 125))))))))))))) (a 31 (a 32 (b 63) (a 33 (b 95) (a 34 (b
  159) (a 35 (b 287) (a 23 (b 63) (a 24 (b 95) (a 25 (b 159) (a 26 (b 287) (a 41 (b 63) (a 42 (b
  95) (a 51 (a 43 (b 159) (a 52 (a 61 (a 53 (a 62 (b 485) (a 71 (b 485) (b 492))) (a 44 (b 287) (b
  317))) (b 221)) (b 189))) (b 125)))))))))))) (a 23 (a 32 (b 63) (a 24 (b 111) (a 25 (b 175) (a
  26 (b 303) (a 33 (b 111) (a 34 (b 175) (a 35 (b 303) (a 41 (b 63) (a 51 (b 111) (a 42 (a 52 (b
  175) (a 43 (a 61 (a 44 (a 62 (b 469) (a 71 (b 469) (b 476))) (a 53 (b 303) (b 317))) (b 237)) (b
  189))) (b 125))))))))))) (a 32 (a 33 (b 111) (a 34 (b 175) (a 35 (b 303) (a 24 (b 111) (a 25 (b
  175) (a 26 (b 303) (a 41 (b 63) (a 51 (b 111) (a 42 (a 52 (b 175) (a 43 (a 61 (a 44 (a 62 (b
  469) (a 71 (b 469) (b 476))) (a 53 (b 303) (b 317))) (b 237)) (b 189))) (b 125)))))))))) (a 24
  (a 33 (b 95) (a 25 (b 207) (a 26 (b 335) (a 34 (b 207) (a 35 (b 335) (a 42 (b 95) (a 51 (b 111)
  (a 41 (a 61 (b 207) (a 43 (a 52 (a 44 (a 53 (b 437) (a 71 (b 437) (b 444))) (a 62 (b 335) (b
  349))) (b 237)) (b 221))) (b 125))))))))) (a 33 (a 34 (b 207) (a 35 (b 335) (a 25 (b 207) (a 26
  (b 335) (a 42 (b 95) (a 51 (b 111) (a 41 (a 61 (b 207) (a 43 (a 52 (a 44 (a 53 (b 437) (a 71 (b
  437) (b 444))) (a 62 (b 335) (b 349))) (b 237)) (b 221))) (b 125)))))))) (a 25 (a 34 (b 159) (a
  26 (b 399) (a 35 (b 399) (a 43 (b 159) (a 52 (b 175) (a 41 (a 61 (b 207) (a 42 (a 51 (a 44 (a 53
  (b 373) (a 62 (b 373) (b 380))) (a 71 (b 399) (b 413))) (b 237)) (b 221))) (b 189))))))) (a 34
  (a 35 (b 399) (a 26 (b 399) (a 43 (b 159) (a 52 (b 175) (a 41 (a 61 (b 207) (a 42 (a 51 (a 44 (a
  53 (b 373) (a 62 (b 373) (b 380))) (a 71 (b 399) (b 413))) (b 237)) (b 221))) (b 189)))))) (a 26
  (a 35 (b 287) (a 44 (b 287) (a 53 (b 303) (a 41 (a 62 (b 335) (a 42 (a 51 (a 43 (a 52 (b 245) (a
  61 (b 245) (b 252))) (a 71 (b 399) (b 413))) (b 365)) (b 349))) (b 317))))) (a 35 (a 44 (b 287)
  (a 53 (b 303) (a 41 (a 62 (b 335) (a 42 (a 51 (a 43 (a 52 (b 245) (a 61 (b 245) (b 252))) (a 71
  (b 399) (b 413))) (b 365)) (b 349))) (b 317)))) (a 41 (a 42 (a 51 (a 43 (a 52 (b 245) (a 61 (b
  245) (b 252))) (a 44 (a 53 (b 373) (a 62 (b 373) (b 380))) (a 71 (a 52 (a 61 (b 245) (b 252)) (a
  53 (b 444) (b 444))) (b 413)))) (a 52 (a 53 (a 43 (a 44 (b 437) (a 61 (b 245) (b 252))) (a 44 (a
  62 (b 373) (b 380)) (a 71 (b 444) (b 413)))) (a 62 (a 44 (b 380) (b 380)) (b 365))) (a 61 (a 53
  (a 43 (b 252) (b 252)) (a 62 (a 71 (b 492) (b 429)) (b 365))) (b 237)))) (a 43 (a 44 (a 71 (a 52
  (b 437) (a 53 (b 437) (b 444))) (a 52 (a 53 (b 437) (b 444)) (a 53 (b 444) (b 429)))) (a 62 (a
  52 (a 51 (a 61 (b 245) (b 252)) (a 53 (b 380) (b 380))) (a 51 (a 53 (b 380) (b 380)) (a 61 (b
  252) (b 237)))) (b 349))) (a 61 (a 44 (a 53 (a 51 (a 62 (b 373) (b 380)) (a 52 (b 252) (b 252)))
  (a 51 (a 52 (b 252) (b 252)) (a 62 (b 380) (b 365)))) (a 62 (a 71 (b 476) (b 413)) (b 349))) (b
  221)))) (a 42 (a 43 (a 44 (a 71 (a 61 (b 469) (a 62 (b 469) (b 476))) (a 61 (a 62 (b 469) (b
  476)) (a 62 (b 476) (b 461)))) (a 53 (a 61 (a 51 (a 52 (b 245) (b 252)) (a 52 (b 252) (b 252)))
  (a 51 (a 62 (b 380) (b 380)) (a 52 (b 252) (b 237)))) (b 317))) (a 52 (a 44 (a 62 (a 51 (a 53 (b
  373) (b 380)) (a 53 (b 380) (b 380))) (a 51 (a 61 (b 252) (b 252)) (a 53 (b 380) (b 365)))) (a
  53 (a 71 (b 444) (b 413)) (b 317))) (b 189))) (a 51 (a 43 (a 44 (a 71 (a 52 (a 53 (b 437) (b
  444)) (a 53 (b 444) (b 444))) (a 52 (a 61 (b 252) (b 252)) (a 53 (b 444) (b 429)))) (a 53 (a 62
  (b 380) (b 349)) (b 317))) (a 52 (a 61 (b 252) (b 221)) (b 189))) (b 125))))))))))))))

/-- Neighbours of 0: 2, 3; of 1: 2, 4. -/
def zwei8_baum23 : Baum :=
  a 21 (a 22 (a 31 (a 23 (b 125) (a 32 (b 125) (b 63))) (a 23 (a 32 (b 125) (b 63)) (b 63))) (a 31
  (a 32 (a 23 (b 125) (b 63)) (b 63)) (a 23 (b 63) (a 24 (b 95) (a 25 (b 159) (a 26 (b 287) (a 32
  (b 63) (a 33 (b 95) (a 34 (b 159) (a 35 (b 287) (a 41 (b 63) (a 42 (b 95) (a 51 (a 43 (b 159) (a
  52 (a 61 (b 237) (b 221)) (b 189))) (b 125)))))))))))))) (a 22 (a 31 (a 41 (a 23 (b 125) (b 63))
  (b 63)) (a 23 (b 63) (a 24 (b 95) (a 25 (b 159) (a 26 (b 287) (a 41 (b 63) (a 42 (b 95) (a 43 (b
  159) (a 44 (b 287) (a 32 (b 63) (a 33 (b 95) (a 51 (a 34 (b 159) (a 52 (a 61 (b 246) (b 221)) (b
  189))) (b 125))))))))))))) (a 31 (a 32 (b 63) (a 41 (b 63) (a 23 (b 63) (a 33 (b 95) (a 42 (b
  95) (a 24 (b 95) (a 51 (a 34 (b 159) (a 43 (b 159) (a 25 (b 159) (a 52 (a 61 (a 35 (b 287) (a 44
  (b 287) (a 53 (a 62 (b 485) (a 71 (b 485) (b 490))) (a 26 (b 287) (b 317))))) (b 221)) (b
  189))))) (b 125)))))))) (a 23 (a 32 (b 63) (a 41 (b 63) (a 24 (a 51 (b 111) (a 33 (b 95) (b
  111))) (a 25 (a 52 (b 175) (a 34 (b 159) (b 175))) (a 26 (a 53 (b 303) (a 35 (b 287) (b 303)))
  (a 51 (a 33 (b 111) (a 42 (b 119) (a 52 (a 61 (b 231) (a 34 (b 175) (b 237))) (a 34 (a 43 (b
  159) (a 61 (b 237) (b 221))) (a 43 (a 61 (b 246) (b 222)) (b 189)))))) (a 33 (a 42 (b 95) (a 34
  (a 61 (b 207) (a 43 (b 159) (b 221))) (a 43 (a 52 (b 183) (a 61 (a 35 (a 62 (b 335) (a 44 (b
  287) (b 349))) (a 71 (a 44 (b 407) (a 62 (b 461) (b 349))) (a 53 (b 430) (b 427)))) (a 53 (a 44
  (b 311) (a 62 (b 365) (b 373))) (a 62 (a 35 (b 335) (a 71 (b 490) (b 427))) (a 71 (a 44 (b 407)
  (b 371)) (b 483)))))) (a 52 (a 61 (b 237) (b 221)) (b 189))))) (a 42 (a 43 (a 61 (b 215) (a 34
  (b 159) (b 222))) (a 34 (a 52 (b 175) (a 61 (a 35 (a 71 (b 399) (a 44 (b 287) (b 413))) (a 62 (a
  44 (b 343) (a 71 (b 461) (b 413))) (a 53 (b 366) (b 363)))) (a 53 (a 35 (b 303) (a 62 (b 374) (b
  366))) (a 62 (a 44 (b 343) (a 71 (b 497) (b 435))) (a 71 (a 35 (b 399) (b 363)) (b 483)))))) (a
  52 (a 61 (b 246) (b 222)) (b 189)))) (b 125))))))))) (a 24 (a 33 (b 95) (a 42 (b 95) (a 25 (a 61
  (b 207) (a 34 (b 159) (b 207))) (a 26 (a 62 (b 335) (a 35 (b 287) (b 335))) (a 51 (a 32 (b 111)
  (a 41 (b 119) (a 61 (a 52 (b 231) (a 34 (b 207) (b 237))) (a 34 (a 43 (b 159) (a 52 (b 237) (b
  189))) (a 43 (a 52 (b 246) (b 190)) (b 221)))))) (a 32 (a 41 (b 63) (a 34 (a 52 (b 175) (a 43 (b
  159) (b 189))) (a 43 (a 61 (b 215) (a 52 (a 35 (a 53 (b 303) (a 44 (b 287) (b 317))) (a 71 (a 44
  (b 407) (a 53 (b 429) (b 317))) (a 62 (b 462) (b 459)))) (a 62 (a 44 (b 343) (a 53 (b 365) (b
  373))) (a 53 (a 35 (b 303) (a 71 (b 490) (b 459))) (a 71 (a 44 (b 407) (b 371)) (b 483)))))) (a
  61 (a 52 (b 237) (b 189)) (b 221))))) (a 41 (a 43 (a 52 (b 183) (a 34 (b 159) (b 190))) (a 34 (a
  61 (b 207) (a 52 (a 35 (a 71 (b 399) (a 44 (b 287) (b 413))) (a 53 (a 44 (b 311) (a 71 (b 429)
  (b 413))) (a 62 (b 366) (b 363)))) (a 62 (a 35 (b 335) (a 53 (b 374) (b 366))) (a 53 (a 44 (b
  311) (a 71 (b 497) (b 467))) (a 71 (a 35 (b 399) (b 363)) (b 483)))))) (a 61 (a 52 (b 246) (b
  190)) (b 221)))) (b 125)))))))) (a 25 (a 34 (b 159) (a 43 (b 159) (a 26 (a 71 (b 399) (a 35 (b
  287) (b 399))) (a 52 (a 32 (b 175) (a 41 (b 183) (a 61 (a 51 (b 231) (a 33 (b 207) (b 237))) (a
  33 (a 42 (b 95) (a 51 (b 237) (b 125))) (a 42 (a 51 (b 246) (b 126)) (b 221)))))) (a 32 (a 41 (b
  63) (a 33 (a 51 (b 111) (a 42 (b 95) (b 125))) (a 42 (a 61 (b 215) (a 51 (a 35 (a 53 (b 303) (a
  44 (b 287) (b 317))) (a 62 (a 44 (b 343) (a 53 (b 365) (b 317))) (a 71 (b 462) (b 459)))) (a 71
  (a 44 (b 407) (a 53 (b 429) (b 437))) (a 53 (a 35 (b 303) (a 62 (b 490) (b 459))) (a 62 (a 44 (b
  343) (b 435)) (b 483)))))) (a 61 (a 51 (b 237) (b 125)) (b 221))))) (a 41 (a 42 (a 51 (b 119) (a
  33 (b 95) (b 126))) (a 33 (a 61 (b 207) (a 51 (a 35 (a 62 (b 335) (a 44 (b 287) (b 349))) (a 53
  (a 44 (b 311) (a 62 (b 365) (b 349))) (a 71 (b 430) (b 427)))) (a 71 (a 35 (b 399) (a 53 (b 438)
  (b 430))) (a 53 (a 44 (b 311) (a 62 (b 497) (b 467))) (a 62 (a 35 (b 335) (b 427)) (b 483))))))
  (a 61 (a 51 (b 246) (b 126)) (b 221)))) (b 189))))))) (a 26 (a 35 (b 287) (a 44 (b 287) (a 53 (a
  32 (b 303) (a 41 (b 311) (a 62 (a 51 (b 359) (a 33 (b 335) (b 365))) (a 33 (a 42 (b 95) (a 51 (b
  365) (b 125))) (a 42 (a 51 (b 374) (b 126)) (b 349)))))) (a 32 (a 41 (b 63) (a 33 (a 51 (b 111)
  (a 42 (b 95) (b 125))) (a 42 (a 62 (b 343) (a 51 (a 34 (a 52 (b 175) (a 43 (b 159) (b 189))) (a
  61 (a 43 (b 215) (a 52 (b 237) (b 189))) (a 71 (b 462) (b 459)))) (a 71 (a 34 (b 399) (a 61 (b
  470) (b 462))) (a 52 (a 34 (b 175) (a 61 (b 490) (b 459))) (a 61 (a 43 (b 215) (b 435)) (b
  483)))))) (a 62 (a 51 (b 365) (b 125)) (b 349))))) (a 41 (a 42 (a 51 (b 119) (a 33 (b 95) (b
  126))) (a 33 (a 62 (b 335) (a 51 (a 34 (a 61 (b 207) (a 43 (b 159) (b 221))) (a 52 (a 43 (b 183)
  (a 61 (b 237) (b 221))) (a 71 (b 430) (b 427)))) (a 71 (a 34 (b 399) (a 52 (b 438) (b 430))) (a
  52 (a 43 (b 183) (a 61 (b 497) (b 467))) (a 61 (a 34 (b 207) (b 427)) (b 483)))))) (a 62 (a 51
  (b 374) (b 126)) (b 349)))) (b 317)))))) (a 35 (a 44 (b 287) (a 32 (a 53 (b 303) (a 41 (b 63) (b
  317))) (a 41 (a 53 (a 33 (a 62 (b 335) (a 42 (b 95) (b 349))) (a 51 (a 42 (b 119) (a 62 (b 365)
  (b 349))) (a 42 (b 126) (b 126)))) (a 33 (a 42 (b 95) (a 62 (b 335) (b 349))) (a 42 (a 51 (b
  119) (b 126)) (a 51 (a 62 (a 34 (a 71 (b 399) (a 43 (b 159) (b 413))) (a 61 (a 52 (b 246) (a 71
  (b 461) (b 429))) (a 43 (b 222) (b 221)))) (b 349)) (b 126))))) (a 53 (a 33 (a 62 (b 335) (a 42
  (b 95) (b 349))) (a 51 (a 62 (b 365) (a 42 (a 34 (a 71 (b 399) (a 43 (b 159) (b 413))) (a 52 (a
  61 (b 246) (a 71 (b 429) (b 461))) (a 43 (b 190) (b 189)))) (b 349))) (a 42 (b 126) (b 125))))
  (b 317))))) (a 44 (a 41 (a 53 (b 311) (a 32 (b 63) (b 318))) (a 32 (a 53 (a 33 (a 51 (b 111) (a
  42 (b 95) (b 125))) (a 62 (a 42 (b 343) (a 51 (b 365) (b 125))) (a 42 (b 350) (b 350)))) (a 33
  (a 42 (b 95) (a 51 (b 111) (b 125))) (a 42 (a 62 (b 343) (b 350)) (a 51 (a 62 (a 34 (a 52 (b
  175) (a 43 (b 159) (b 189))) (a 61 (a 71 (b 470) (a 52 (b 237) (b 429))) (a 43 (b 222) (b
  221)))) (b 350)) (b 125))))) (a 53 (a 43 (a 71 (b 407) (a 34 (b 159) (b 414))) (a 52 (a 71 (b
  438) (a 34 (a 33 (a 61 (b 207) (a 42 (b 95) (b 221))) (a 51 (a 62 (b 374) (a 61 (b 237) (b
  461))) (a 42 (b 126) (b 125)))) (b 414))) (a 34 (b 189) (b 189)))) (b 318)))) (a 32 (a 41 (b 63)
  (a 53 (a 33 (a 51 (b 111) (a 42 (b 95) (b 125))) (a 62 (a 51 (b 365) (a 42 (a 34 (a 52 (b 175)
  (a 43 (b 159) (b 189))) (a 71 (a 61 (b 470) (a 52 (b 429) (b 237))) (a 43 (b 414) (b 413)))) (b
  125))) (a 42 (b 350) (b 349)))) (b 317))) (a 53 (a 41 (a 42 (a 51 (b 119) (a 33 (b 95) (b 126)))
  (a 62 (a 51 (b 374) (a 33 (a 34 (a 61 (b 207) (a 43 (b 159) (b 221))) (a 71 (a 52 (b 438) (a 61
  (b 461) (b 237))) (a 43 (b 414) (b 413)))) (b 126))) (a 33 (b 349) (b 349)))) (a 33 (a 42 (b 95)
  (a 51 (a 62 (b 365) (b 349)) (b 125))) (a 42 (a 51 (a 62 (b 374) (b 350)) (b 126)) (a 51 (a 62
  (b 380) (b 349)) (b 125))))) (a 41 (b 318) (b 317))))))))))))

/-- Neighbours of 0: 2, 3; of 1: 4, 5. -/
def zwei8_baum24 : Baum :=
  a 21 (a 22 (a 31 (a 23 (b 125) (a 32 (b 125) (b 63))) (a 23 (a 41 (b 125) (b 63)) (b 63))) (a 31
  (a 32 (a 41 (b 125) (b 63)) (b 63)) (a 23 (b 63) (a 32 (b 63) (a 41 (b 63) (a 24 (a 33 (b 95) (a
  42 (b 95) (a 51 (b 111) (b 125)))) (a 33 (a 42 (b 95) (a 51 (b 111) (b 125))) (a 25 (a 34 (b
  159) (a 43 (b 159) (a 52 (b 175) (b 189)))) (a 34 (a 43 (b 159) (a 52 (b 175) (b 189))) (a 26 (a
  35 (b 287) (a 44 (b 287) (a 53 (b 303) (b 317)))) (a 35 (a 44 (b 287) (a 53 (b 303) (b 317))) (a
  61 (a 42 (a 43 (b 221) (a 52 (a 51 (b 237) (a 62 (b 498) (a 53 (b 498) (b 365)))) (b 189))) (a
  51 (a 52 (b 237) (a 43 (a 62 (b 498) (a 44 (b 498) (b 349))) (b 189))) (b 125))) (a 62 (a 71 (a
  42 (a 44 (b 349) (a 53 (b 498) (b 317))) (a 43 (a 51 (b 498) (b 125)) (b 221))) (b 462)) (a 71
  (b 462) (b 455))))))))))))))) (a 22 (a 31 (a 41 (a 23 (b 125) (b 63)) (b 63)) (a 23 (b 63) (a 41
  (b 63) (a 32 (b 63) (a 24 (a 42 (b 95) (a 51 (b 119) (b 119))) (a 42 (a 33 (b 95) (b 95)) (a 33
  (a 51 (a 25 (a 43 (b 159) (a 52 (b 183) (b 183))) (a 34 (a 61 (b 221) (a 43 (b 159) (b 221))) (a
  52 (a 61 (b 235) (b 238)) (a 43 (b 159) (b 189))))) (a 43 (a 25 (b 159) (a 34 (b 159) (b 159)))
  (a 52 (a 25 (b 183) (a 34 (a 61 (b 221) (b 221)) (a 61 (a 26 (a 44 (b 287) (a 53 (b 311) (b
  311))) (a 35 (a 62 (b 349) (a 53 (b 489) (b 365))) (a 71 (a 53 (b 430) (b 430)) (b 399)))) (a 26
  (a 44 (b 287) (a 62 (b 349) (b 349))) (a 71 (a 44 (b 438) (a 53 (b 438) (a 62 (b 497) (b 371))))
  (a 35 (a 62 (b 349) (b 455)) (b 399))))))) (a 61 (a 34 (b 221) (b 249)) (b 243))))) (a 51 (a 25
  (a 43 (b 159) (a 52 (b 183) (b 183))) (a 34 (a 43 (b 159) (a 52 (a 61 (b 235) (b 238)) (a 61 (a
  26 (a 44 (b 287) (a 53 (b 311) (b 311))) (a 35 (a 71 (b 413) (a 53 (b 489) (b 429))) (a 62 (a 53
  (b 366) (b 366)) (b 335)))) (a 26 (a 44 (b 287) (a 71 (b 413) (b 413))) (a 62 (a 44 (b 374) (a
  53 (b 374) (a 71 (b 497) (b 435)))) (a 35 (a 71 (b 413) (b 455)) (b 335))))))) (a 61 (a 52 (b
  238) (b 238)) (b 207)))) (b 125))))))))) (a 23 (a 32 (b 63) (a 41 (b 63) (a 31 (b 63) (a 24 (a
  51 (b 111) (a 42 (b 119) (b 119))) (a 51 (a 33 (b 111) (b 111)) (a 33 (a 42 (a 25 (a 52 (b 175)
  (a 43 (b 183) (b 183))) (a 34 (a 61 (b 219) (a 52 (b 175) (b 237))) (a 43 (a 61 (b 219) (b 222))
  (a 52 (b 175) (b 189))))) (a 52 (a 25 (b 175) (a 34 (b 175) (b 175))) (a 43 (a 25 (b 183) (a 34
  (a 61 (b 219) (b 237)) (a 61 (a 26 (a 53 (b 303) (a 44 (b 311) (b 311))) (a 35 (a 62 (b 365) (a
  44 (b 473) (b 349))) (a 71 (a 44 (b 414) (b 414)) (b 399)))) (a 26 (a 53 (b 303) (a 62 (b 365)
  (b 365))) (a 71 (a 53 (b 438) (a 44 (b 438) (a 62 (b 497) (b 371)))) (a 35 (a 62 (b 365) (b
  455)) (b 399))))))) (a 61 (a 34 (b 237) (b 249)) (b 243))))) (a 42 (a 25 (a 52 (b 175) (a 43 (b
  183) (b 183))) (a 34 (a 52 (b 175) (a 43 (a 61 (b 219) (b 222)) (a 61 (a 26 (a 53 (b 303) (a 44
  (b 311) (b 311))) (a 35 (a 71 (b 429) (a 44 (b 473) (b 413))) (a 62 (a 44 (b 350) (b 350)) (b
  335)))) (a 26 (a 53 (b 303) (a 71 (b 429) (b 429))) (a 62 (a 53 (b 374) (a 44 (b 374) (a 71 (b
  497) (b 435)))) (a 35 (a 71 (b 429) (b 455)) (b 335))))))) (a 61 (a 43 (b 222) (b 222)) (b
  207)))) (b 125)))))))) (a 31 (a 32 (b 63) (a 41 (b 63) (a 33 (a 42 (b 95) (a 51 (b 123) (b
  123))) (a 42 (a 24 (b 95) (b 95)) (a 24 (a 51 (a 34 (a 43 (b 159) (a 52 (b 187) (b 187))) (a 25
  (a 61 (b 221) (a 43 (b 159) (b 221))) (a 52 (a 61 (b 231) (b 238)) (a 43 (b 159) (b 189))))) (a
  43 (a 34 (b 159) (a 25 (b 159) (b 159))) (a 52 (a 34 (b 187) (a 25 (a 61 (b 221) (b 221)) (a 61
  (a 35 (a 44 (b 287) (a 53 (b 315) (b 315))) (a 26 (a 62 (b 349) (a 53 (b 485) (b 365))) (a 71 (a
  53 (b 430) (b 430)) (b 399)))) (a 35 (a 44 (b 287) (a 62 (b 349) (b 349))) (a 71 (a 44 (b 442)
  (a 53 (b 442) (a 62 (b 497) (b 371)))) (a 26 (a 62 (b 349) (b 459)) (b 399))))))) (a 61 (a 25 (b
  221) (b 245)) (b 243))))) (a 51 (a 34 (a 43 (b 159) (a 52 (b 187) (b 187))) (a 25 (a 43 (b 159)
  (a 52 (a 61 (b 231) (b 238)) (a 61 (a 35 (a 44 (b 287) (a 53 (b 315) (b 315))) (a 26 (a 71 (b
  413) (a 53 (b 485) (b 429))) (a 62 (a 53 (b 366) (b 366)) (b 335)))) (a 35 (a 44 (b 287) (a 71
  (b 413) (b 413))) (a 62 (a 44 (b 378) (a 53 (b 378) (a 71 (b 497) (b 435)))) (a 26 (a 71 (b 413)
  (b 459)) (b 335))))))) (a 61 (a 52 (b 238) (b 238)) (b 207)))) (b 125))))))) (a 32 (a 41 (b 63)
  (a 33 (a 51 (b 111) (a 42 (b 123) (b 123))) (a 51 (a 24 (b 111) (b 111)) (a 24 (a 42 (a 34 (a 52
  (b 175) (a 43 (b 187) (b 187))) (a 25 (a 61 (b 215) (a 52 (b 175) (b 237))) (a 43 (a 61 (b 215)
  (b 222)) (a 52 (b 175) (b 189))))) (a 52 (a 34 (b 175) (a 25 (b 175) (b 175))) (a 43 (a 34 (b
  187) (a 25 (a 61 (b 215) (b 237)) (a 61 (a 35 (a 53 (b 303) (a 44 (b 315) (b 315))) (a 26 (a 62
  (b 365) (a 44 (b 469) (b 349))) (a 71 (a 44 (b 414) (b 414)) (b 399)))) (a 35 (a 53 (b 303) (a
  62 (b 365) (b 365))) (a 71 (a 53 (b 442) (a 44 (b 442) (a 62 (b 497) (b 371)))) (a 26 (a 62 (b
  365) (b 459)) (b 399))))))) (a 61 (a 25 (b 237) (b 245)) (b 243))))) (a 42 (a 34 (a 52 (b 175)
  (a 43 (b 187) (b 187))) (a 25 (a 52 (b 175) (a 43 (a 61 (b 215) (b 222)) (a 61 (a 35 (a 53 (b
  303) (a 44 (b 315) (b 315))) (a 26 (a 71 (b 429) (a 44 (b 469) (b 413))) (a 62 (a 44 (b 350) (b
  350)) (b 335)))) (a 35 (a 53 (b 303) (a 71 (b 429) (b 429))) (a 62 (a 53 (b 378) (a 44 (b 378)
  (a 71 (b 497) (b 435)))) (a 26 (a 71 (b 429) (b 459)) (b 335))))))) (a 61 (a 43 (b 222) (b 222))
  (b 207)))) (b 125)))))) (a 41 (a 42 (a 51 (b 119) (a 24 (b 119) (a 33 (b 123) (b 126)))) (a 51
  (a 24 (b 119) (a 33 (b 123) (b 126))) (a 43 (a 52 (b 183) (a 25 (b 183) (a 34 (b 187) (b 190))))
  (a 52 (a 25 (b 183) (a 34 (b 187) (b 190))) (a 44 (a 53 (b 311) (a 26 (b 311) (a 35 (b 315) (b
  318)))) (a 53 (a 26 (b 311) (a 35 (b 315) (b 318))) (a 61 (a 24 (a 25 (b 246) (a 34 (a 33 (b
  207) (a 62 (b 461) (a 35 (b 461) (b 377)))) (b 190))) (a 33 (a 34 (b 250) (a 25 (a 62 (b 461) (a
  26 (b 461) (b 373))) (b 190))) (b 126))) (a 62 (a 71 (a 24 (a 26 (b 374) (a 35 (b 461) (b 318)))
  (a 25 (a 33 (b 461) (b 126)) (b 245))) (b 497)) (a 71 (b 497) (b 467)))))))))) (a 24 (a 33 (a 42
  (b 95) (a 51 (b 111) (b 125))) (a 42 (a 51 (b 119) (a 25 (a 61 (b 215) (a 43 (b 215) (a 52 (b
  246) (b 245)))) (a 43 (a 61 (b 215) (a 34 (b 221) (b 222))) (a 34 (a 52 (a 61 (b 221) (a 26 (a
  62 (b 343) (a 35 (b 349) (a 53 (b 374) (b 365)))) (a 35 (a 71 (b 427) (a 44 (b 349) (b 413))) (a
  44 (a 62 (b 343) (b 350)) (a 53 (b 318) (b 317)))))) (b 189)) (a 52 (b 190) (b 189)))))) (a 51
  (a 25 (a 61 (b 231) (a 52 (b 231) (a 43 (b 246) (b 245)))) (a 52 (a 61 (b 231) (a 34 (b 237) (b
  238))) (a 34 (a 43 (a 61 (b 221) (a 26 (a 62 (b 359) (a 35 (b 365) (a 44 (b 374) (b 349)))) (a
  35 (a 71 (b 411) (a 53 (b 365) (b 429))) (a 44 (a 71 (b 411) (b 414)) (a 53 (b 318) (b 317))))))
  (b 189)) (a 43 (b 190) (b 189))))) (b 125)))) (a 33 (a 42 (a 51 (b 123) (a 34 (a 61 (b 219) (a
  43 (b 219) (a 52 (b 250) (b 249)))) (a 43 (a 61 (b 219) (a 25 (b 221) (b 222))) (a 25 (a 52 (a
  61 (b 221) (a 26 (a 71 (b 423) (a 35 (b 349) (a 44 (b 349) (b 413)))) (a 35 (a 62 (b 347) (a 53
  (b 378) (b 365))) (a 44 (a 62 (b 347) (b 350)) (a 53 (b 318) (b 317)))))) (b 189)) (a 52 (b 190)
  (b 189)))))) (a 51 (a 34 (a 61 (b 235) (a 52 (b 235) (a 43 (b 250) (b 249)))) (a 52 (a 61 (b
  235) (a 25 (b 237) (b 238))) (a 25 (a 43 (a 61 (b 221) (a 26 (a 71 (b 407) (a 35 (b 365) (a 53
  (b 365) (b 429)))) (a 35 (a 62 (b 363) (a 44 (b 378) (b 349))) (a 44 (a 71 (b 407) (b 414)) (a
  53 (b 318) (b 317)))))) (b 189)) (a 43 (b 190) (b 189))))) (b 125))) (a 42 (a 51 (b 126) (b
  126)) (a 51 (b 126) (b 125))))))))))

theorem zwei8_baum22_ok : zwei8_pruefe (0 ||| 2^2 ||| 2^3 ||| 2^11 ||| 2^12)
    (0 ||| 2^4 ||| 2^5 ||| 2^6 ||| 2^7 ||| 2^8 ||| 2^13 ||| 2^14 ||| 2^15 ||| 2^16 ||| 2^17)
    zwei8_baum22 = true := by decide +kernel
theorem zwei8_baum23_ok : zwei8_pruefe (0 ||| 2^2 ||| 2^3 ||| 2^11 ||| 2^13)
    (0 ||| 2^4 ||| 2^5 ||| 2^6 ||| 2^7 ||| 2^8 ||| 2^12 ||| 2^14 ||| 2^15 ||| 2^16 ||| 2^17)
    zwei8_baum23 = true := by decide +kernel
theorem zwei8_baum24_ok : zwei8_pruefe (0 ||| 2^2 ||| 2^3 ||| 2^13 ||| 2^14)
    (0 ||| 2^4 ||| 2^5 ||| 2^6 ||| 2^7 ||| 2^8 ||| 2^11 ||| 2^12 ||| 2^15 ||| 2^16 ||| 2^17)
    zwei8_baum24 = true := by decide +kernel

end

end Kern
