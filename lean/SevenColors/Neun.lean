/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.System
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Sublists

/-! Two colours on nine points.

`Zwei f a S` are the pairs of colour `a` in `S` and the four-sets in `S` all of whose pairs have
the other colour.  Theorem `neun`: among nine points there are six on which both colours have at
least six such hits.

The proof shows that the majority is constant by exchanging points and then studies the graph of
the rare colour.  Three substeps are decided by search trees that the kernel checks
(`decide +kernel`): `baum7` the exchange step on seven points, `baum9` the exclusion of degree
three or more, `baum6` the statement about two isolated points.  A node `a e l r` branches on the
colour of the edge `e = n*i+j`, a leaf `b m` names the six-set with bit pattern `m` that is
violated there.  The trees are data; their origin plays no role in the proof. -/

open Finset
namespace Kern

section
variable {α : Type*} [DecidableEq α]

/-- Pairs of colour `a` and four-sets whose pairs all have the other colour. -/
def Zwei (f : Finset α → Bool) (a : Bool) (S : Finset α) : Finset (Finset α) :=
  S.powerset.filter fun T =>
    (T.card = 2 ∧ f T = a) ∨ (T.card = 4 ∧ ∀ P ⊆ T, P.card = 2 → f P = !a)

omit [DecidableEq α] in
theorem mem_zwei {f : Finset α → Bool} {a : Bool} {S T : Finset α} :
    T ∈ Zwei f a S ↔ T ⊆ S ∧
      ((T.card = 2 ∧ f T = a) ∨ (T.card = 4 ∧ ∀ P ⊆ T, P.card = 2 → f P = !a)) := by
  simp [Zwei]

omit [DecidableEq α] in
theorem zwei_nicht (f : Finset α → Bool) (a : Bool) (S : Finset α) :
    Zwei (fun T => !f T) a S = Zwei f (!a) S := by
  ext T; simp only [mem_zwei]; cases a <;> simp

/-- Transport along an enumeration of the points. -/
theorem zwei_bild (f : Finset α → Bool) (a : Bool) {y : ℕ → α} {S : Finset ℕ}
    (inj : Set.InjOn y S) :
    (Zwei (fun T => f (T.image y)) a S).card ≤ (Zwei f a (S.image y)).card := by
  have ca (T : Finset ℕ) (h : T ⊆ S) : (T.image y).card = T.card :=
    card_image_of_injOn (inj.mono (by exact_mod_cast h))
  refine card_le_card_of_injOn (fun T => T.image y) ?_ ?_
  · intro T hT
    obtain ⟨sub, h⟩ := mem_zwei.mp (mem_coe.mp hT)
    refine mem_coe.mpr (mem_zwei.mpr ⟨image_subset_image sub, ?_⟩)
    rw [ca T sub]
    refine h.imp id fun ⟨h4, h⟩ => ⟨h4, fun P PT P2 => ?_⟩
    obtain ⟨Q, QT, rfl⟩ := subset_image_iff.mp PT
    exact h Q QT (by rwa [ca Q (QT.trans sub)] at P2)
  · have half (A B : Finset ℕ) (hA : A ⊆ S) (hB : B ⊆ S) (e : A.image y = B.image y) : A ⊆ B := by
      intro x hx
      have : y x ∈ B.image y := e ▸ mem_image_of_mem y hx
      obtain ⟨z, hz, eq⟩ := mem_image.mp this
      rwa [← inj (hB hz) (hA hx) eq]
    intro A hA B hB e
    have a1 := (mem_zwei.mp (mem_coe.mp hA)).1
    have b1 := (mem_zwei.mp (mem_coe.mp hB)).1
    exact Subset.antisymm (half A B a1 b1 e) (half B A b1 a1 e.symm)

end

/-! ### The checker -/

inductive Baum
  | b (m : ℕ)
  | a (e : ℕ) (l r : Baum)

/-- Edge mask of a list of points. -/
def maske (n : ℕ) : List ℕ → ℕ
  | [] => 0
  | i :: T => T.foldr (fun j m => m ||| 2^(n*i+j)) (maske n T)

def enthalten (n M : ℕ) (T : List ℕ) : Bool := M &&& maske n T == maske n T

/-- Hits of the true colour, given the masks `R` and `B` of true and false edges. -/
def zahl (n R B : ℕ) (l : List ℕ) : ℕ :=
  (l.sublistsLen 2).countP (enthalten n R) + (l.sublistsLen 4).countP (enthalten n B)

def liste (n m : ℕ) : List ℕ := (List.range n).filter fun i => m.testBit i

def pruefe (n : ℕ) (seite : ℕ → Bool → Bool) : ℕ → ℕ → Baum → Bool
  | R, B, .b m => (liste n m).length == 6 && (!seite m true || Nat.ble 6 (zahl n R B (liste n m)))
      && (!seite m false || Nat.ble 6 (zahl n B R (liste n m)))
  | R, B, .a e l r => pruefe n seite (R ||| 2^e) B l && pruefe n seite R (B ||| 2^e) r

/-- All edges of the mask have colour `a`. -/
def Passt (n : ℕ) (g : Finset ℕ → Bool) (a : Bool) (M : ℕ) : Prop :=
  ∀ i j, i < j → j < n → M.testBit (n*i+j) = true → g {i, j} = a

theorem Passt.null {n : ℕ} {g : Finset ℕ → Bool} {a : Bool} : Passt n g a 0 := by
  intro i j _ _ h; simp at h

theorem Passt.zu {n : ℕ} {g : Finset ℕ → Bool} {a : Bool} {M e : ℕ} (h : Passt n g a M)
    (he : g {e / n, e % n} = a) : Passt n g a (M ||| 2^e) := by
  intro i j ij jn t
  rw [Nat.testBit_or, Bool.or_eq_true] at t
  rcases t with t | t
  · exact h i j ij jn t
  · rw [Nat.testBit_two_pow, decide_eq_true_eq] at t
    subst t
    have e1 : (n*i+j) / n = i := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt jn, add_zero]
    have e2 : (n*i+j) % n = j := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt jn]
    rwa [e1, e2] at he

theorem maske_bit (n : ℕ) {T : List ℕ} (st : T.Pairwise (· < ·)) {i j : ℕ} (hi : i ∈ T)
    (hj : j ∈ T) (ij : i < j) : (maske n T).testBit (n*i+j) = true := by
  have alt (i : ℕ) (T : List ℕ) (M q : ℕ) (h : M.testBit q = true) :
      (T.foldr (fun j m => m ||| 2^(n*i+j)) M).testBit q = true := by
    induction T with
    | nil => exact h
    | cons a T ih => simp [Nat.testBit_or, ih]
  have neu (i : ℕ) (T : List ℕ) (M j : ℕ) (h : j ∈ T) :
      (T.foldr (fun j m => m ||| 2^(n*i+j)) M).testBit (n*i+j) = true := by
    induction T with
    | nil => simp at h
    | cons a T ih =>
      rcases List.mem_cons.mp h with rfl | h
      · simp [Nat.testBit_or]
      · simp [Nat.testBit_or, ih h]
  induction T with
  | nil => simp at hi
  | cons a T ih =>
    obtain ⟨le, st'⟩ := List.pairwise_cons.mp st
    rcases List.mem_cons.mp hj with rfl | jT
    · rcases List.mem_cons.mp hi with rfl | hi
      · omega
      · have := le i hi; omega
    · rcases List.mem_cons.mp hi with rfl | hi
      · exact neu _ _ _ _ jT
      · exact alt _ _ _ _ (ih st' hi jT)

theorem Passt.paar {n : ℕ} {g : Finset ℕ → Bool} {a : Bool} {M : ℕ} (h : Passt n g a M)
    {T : List ℕ} (st : T.Pairwise (· < ·)) (lt : ∀ i ∈ T, i < n) (e : enthalten n M T = true)
    {P : Finset ℕ} (PT : P ⊆ T.toFinset) (P2 : P.card = 2) : g P = a := by
  have key (i j) (hi : i ∈ T) (hj : j ∈ T) (ij : i < j) : g {i, j} = a := by
    refine h i j ij (lt j hj) ?_
    have := maske_bit n st hi hj ij
    rw [← beq_iff_eq.mp e, Nat.testBit_and, Bool.and_eq_true] at this
    exact this.1
  obtain ⟨i, j, ne, rfl⟩ := card_eq_two.mp P2
  have hi : i ∈ T := List.mem_toFinset.mp (PT (by simp))
  have hj : j ∈ T := List.mem_toFinset.mp (PT (by simp))
  rcases lt_or_gt_of_ne ne with l | l
  · exact key i j hi hj l
  · rw [pair_comm]; exact key j i hj hi l

theorem zahl_le {n : ℕ} {g : Finset ℕ → Bool} {a : Bool} {R B : ℕ} (hR : Passt n g a R)
    (hB : Passt n g (!a) B) {l : List ℕ} (st : l.Pairwise (· < ·)) (lt : ∀ i ∈ l, i < n) :
    zahl n R B l ≤ (Zwei g a l.toFinset).card := by
  have nd : l.Nodup := st.imp fun h => h.ne
  have one (k M : ℕ) : ((((l.sublistsLen k).filter (enthalten n M)).map List.toFinset).toFinset).card
      = (l.sublistsLen k).countP (enthalten n M) := by
    rw [List.toFinset_card_of_nodup, List.length_map, List.countP_eq_length_filter]
    refine List.Nodup.map_on ?_ ((List.nodup_sublistsLen k nd).filter _)
    intro A hA C hC e
    have sA := st.sublist (List.mem_sublistsLen.mp (List.mem_filter.mp hA).1).1
    have sC := st.sublist (List.mem_sublistsLen.mp (List.mem_filter.mp hC).1).1
    exact List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h h' => by omega) sA sC
      ((List.toFinset_eq_iff_perm_dedup.mp e).trans (by
        rw [List.Nodup.dedup (sC.imp fun h => h.ne)]) |> fun p => by
        rwa [List.Nodup.dedup (sA.imp fun h => h.ne)] at p)
  have inf (k M : ℕ) (T : Finset ℕ)
      (hT : T ∈ (((l.sublistsLen k).filter (enthalten n M)).map List.toFinset).toFinset) :
      T ⊆ l.toFinset ∧ T.card = k ∧ ∀ (c : Bool), Passt n g c M → ∀ P ⊆ T, P.card = 2 → g P = c := by
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hT)
    obtain ⟨hA, e⟩ := List.mem_filter.mp hA
    obtain ⟨sub, len⟩ := List.mem_sublistsLen.mp hA
    have sA := st.sublist sub
    exact ⟨fun x hx => List.mem_toFinset.mpr (sub.subset (List.mem_toFinset.mp hx)),
      by rw [List.toFinset_card_of_nodup (sA.imp fun h => h.ne), len],
      fun c p P PT P2 => p.paar sA (fun i hi => lt i (sub.subset hi)) e PT P2⟩
  unfold zahl
  rw [← one 2 R, ← one 4 B, ← card_union_of_disjoint (disjoint_left.mpr fun T h h' => by
    have := (inf _ _ T h).2.1; have := (inf _ _ T h').2.1; omega)]
  refine card_le_card fun T hT => mem_zwei.mpr ?_
  rcases mem_union.mp hT with h | h
  · obtain ⟨s, c, p⟩ := inf _ _ T h
    exact ⟨s, .inl ⟨c, p a hR T (Subset.refl _) c⟩⟩
  · obtain ⟨s, c, p⟩ := inf _ _ T h
    exact ⟨s, .inr ⟨c, p _ hB⟩⟩

/-- **Soundness.**  Every colouring compatible with the masks reaches a leaf. -/
theorem pruefe_wahr {n : ℕ} {seite : ℕ → Bool → Bool} {g : Finset ℕ → Bool} (t : Baum) :
    ∀ R B, Passt n g true R → Passt n g false B → pruefe n seite R B t = true →
      ∃ m, (liste n m).toFinset.card = 6 ∧
        ∀ a, seite m a = true → 6 ≤ (Zwei g a (liste n m).toFinset).card := by
  induction t with
  | b m =>
    intro R B hR hB h
    have st : (liste n m).Pairwise (· < ·) := List.pairwise_lt_range.filter _
    have lt : ∀ i ∈ liste n m, i < n := fun i hi => List.mem_range.mp (List.mem_filter.mp hi).1
    simp only [pruefe, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
      Nat.ble_eq] at h
    obtain ⟨⟨len, h1⟩, h2⟩ := h
    refine ⟨m, by rw [List.toFinset_card_of_nodup (st.imp fun h => h.ne), len], fun a ha => ?_⟩
    cases a with
    | true => exact (h1.resolve_left (by simp [ha])).trans (zahl_le hR hB st lt)
    | false => exact (h2.resolve_left (by simp [ha])).trans (zahl_le hB hR st lt)
  | a e l r il ir =>
    intro R B hR hB h
    simp only [pruefe, Bool.and_eq_true] at h
    cases c : g {e / n, e % n} with
    | true => exact il _ _ (hR.zu c) hB h.1
    | false => exact ir _ _ hR (hB.zu c) h.2

/-- Soundness for a list of distinct points; `y` is their numbering. -/
theorem pruefe_liste {α : Type*} [DecidableEq α] (f : Finset α → Bool) {n : ℕ}
    {seite : ℕ → Bool → Bool} {R B : ℕ} {t : Baum} (h : pruefe n seite R B t = true)
    (L : List α) (len : L.length = n) (nd : L.Nodup) (x : α)
    (hR : Passt n (fun T => f (T.image fun i => L.getD i x)) true R)
    (hB : Passt n (fun T => f (T.image fun i => L.getD i x)) false B) :
    ∃ m, ((liste n m).toFinset.image fun i => L.getD i x).card = 6 ∧
      ((liste n m).toFinset.image fun i => L.getD i x) ⊆ L.toFinset ∧
      ∀ a, seite m a = true →
        6 ≤ (Zwei f a ((liste n m).toFinset.image fun i => L.getD i x)).card := by
  obtain ⟨m, c, hm⟩ := pruefe_wahr t R B hR hB h
  have lt : ∀ i ∈ (liste n m).toFinset, i < L.length := fun i hi => by
    rw [len]; exact List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hi)).1
  have inj : Set.InjOn (fun i => L.getD i x) (liste n m).toFinset := by
    intro i hi j hj e
    have hi := lt i hi
    have hj := lt j hj
    simp only [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at e
    exact (nd.getElem_inj_iff).mp e
  refine ⟨m, by rw [card_image_of_injOn inj, c], ?_, fun a ha => (hm a ha).trans (zwei_bild f a inj)⟩
  intro z hz
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
  simp only [List.getD_eq_getElem _ _ (lt i hi)]
  exact List.mem_toFinset.mpr (List.getElem_mem _)

/-! ### Three search trees -/

/-- Required sides: on `125 = {0,2,...,6}` the true colour, on `126 = {1,...,6}` the false one,
on the other six-sets both. -/
def seite7 (m : ℕ) (a : Bool) : Bool := !(m == 125 && !a) && !(m == 126 && a)

section
open Baum
set_option maxRecDepth 100000

/-- Seven points, 2046 leaves. -/
def baum7 : Baum :=
  a 17 (a 18 (a 25 (a 19 (a 26 (a 33 (b 125) (a 20 (b 125) (a 27 (b 125) (a 34 (b 125) (a 41 (b
  125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 4 (b 125) (a 13 (a 10 (b 95) (b 126)) (b 126)))) (b
  126)))))))) (a 33 (a 20 (b 125) (a 27 (b 125) (a 34 (b 125) (a 41 (b 125) (a 2 (b 125) (a 9 (a 3
  (b 125) (a 4 (b 125) (a 13 (a 10 (b 95) (b 126)) (b 126)))) (b 126))))))) (a 20 (a 27 (b 125) (a
  34 (b 125) (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 11 (b 126) (b 126)) (b 126)))
  (b 126)))))) (a 27 (a 34 (b 125) (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 11 (b
  126) (b 126)) (b 126))) (b 126))))) (a 34 (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a
  11 (b 126) (b 126)) (b 126))) (b 126)))) (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 11 (b
  126) (b 126)) (b 126))) (b 126))) (b 126))))))) (a 26 (a 33 (a 20 (b 125) (a 27 (b 125) (a 34 (b
  125) (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 4 (b 125) (a 13 (a 10 (b 95) (b 126)) (b
  126)))) (b 126))))))) (a 20 (a 27 (b 125) (a 34 (b 125) (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b
  125) (a 10 (a 11 (b 126) (b 126)) (b 126))) (b 126)))))) (a 27 (a 34 (b 125) (a 41 (b 125) (a 2
  (b 125) (a 9 (a 3 (b 125) (a 10 (a 11 (b 126) (b 126)) (b 126))) (b 126))))) (a 34 (a 41 (b 125)
  (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 11 (b 126) (b 126)) (b 126))) (b 126)))) (a 41 (a 2 (b
  125) (a 9 (a 3 (b 125) (a 10 (a 11 (b 126) (b 126)) (b 126))) (b 126))) (b 126)))))) (a 33 (a 20
  (a 27 (b 125) (a 34 (b 125) (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 11 (b 126) (b
  126)) (b 126))) (b 126)))))) (a 27 (a 34 (b 125) (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a
  10 (a 11 (b 126) (b 126)) (b 126))) (b 126))))) (a 34 (a 41 (b 125) (a 2 (b 125) (a 9 (a 10 (a
  11 (b 126) (b 126)) (b 126)) (b 126)))) (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 11 (b 126)
  (b 126)) (b 126))) (b 126))) (b 126))))) (a 20 (a 27 (a 34 (b 125) (a 41 (b 125) (a 2 (b 125) (a
  9 (a 3 (b 125) (a 4 (b 125) (a 12 (a 10 (b 63) (b 126)) (b 126)))) (b 126))))) (a 34 (a 41 (b
  125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 4 (b 125) (a 12 (a 10 (b 63) (b 126)) (b 126)))) (b
  126)))) (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 11 (b 126) (b 126)) (b 126))) (b 126))) (b
  126)))) (a 27 (a 34 (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 4 (b 125) (a 12 (a 10 (b 63)
  (b 126)) (b 126)))) (b 126)))) (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 11 (b 126) (b 126))
  (b 126))) (b 126))) (b 126))) (a 34 (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 11 (b 126) (b
  126)) (b 126))) (b 126))) (b 126)) (b 126))))))) (a 19 (a 26 (a 33 (a 20 (b 125) (a 27 (b 125)
  (a 34 (b 125) (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 5 (b 125) (a 13 (a 10 (b 111) (b
  126)) (b 126)))) (b 126))))))) (a 20 (a 27 (b 125) (a 34 (b 125) (a 41 (b 125) (a 2 (b 125) (a 9
  (a 3 (b 125) (a 10 (a 12 (b 126) (b 126)) (b 126))) (b 126)))))) (a 27 (a 34 (b 125) (a 41 (b
  125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 12 (b 126) (b 126)) (b 126))) (b 126))))) (a 34 (a
  41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 12 (b 126) (b 126)) (b 126))) (b 126)))) (a
  41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 12 (b 126) (b 126)) (b 126))) (b 126))) (b 126))))))
  (a 33 (a 20 (a 27 (b 125) (a 34 (b 125) (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 13
  (a 4 (b 125) (b 95)) (b 126)) (b 126))) (b 126)))))) (a 27 (a 34 (b 125) (a 41 (b 125) (a 2 (b
  125) (a 9 (a 3 (b 125) (a 10 (a 4 (b 125) (a 1 (b 95) (b 63))) (b 126))) (b 126))))) (a 34 (a 41
  (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 4 (b 125) (a 1 (b 95) (b 63))) (b 126))) (b
  126)))) (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 5 (b 125) (a 1 (b 111) (b 63))) (b 126)))
  (b 126))) (b 126))))) (a 20 (a 27 (a 34 (b 125) (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a
  10 (a 13 (b 126) (b 126)) (b 126))) (b 126))))) (a 34 (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b
  125) (a 10 (a 12 (a 4 (b 125) (b 63)) (b 126)) (b 126))) (b 126)))) (a 41 (a 2 (b 125) (a 9 (a 3
  (b 125) (a 10 (a 11 (a 4 (b 125) (b 63)) (b 126)) (b 126))) (b 126))) (b 126)))) (a 27 (a 34 (a
  41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 4 (b 125) (a 1 (b 63) (b 95))) (b 126))) (b
  126)))) (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 4 (b 125) (a 11 (b 63) (b 126))) (b 126)))
  (b 126))) (b 126))) (a 34 (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 4 (b 125) (a 11 (b 63)
  (b 126))) (b 126))) (b 126))) (b 126)) (b 126)))))) (a 26 (a 33 (a 20 (a 27 (b 125) (a 34 (b
  125) (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 4 (b 125) (a 1 (b 95) (b 63))) (b
  126))) (b 126)))))) (a 27 (a 34 (b 125) (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 4
  (b 125) (a 1 (b 95) (b 63))) (b 126))) (b 126))))) (a 34 (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b
  125) (a 10 (a 4 (b 125) (a 1 (b 95) (b 63))) (b 126))) (b 126)))) (a 41 (a 2 (b 125) (a 9 (a 3
  (b 125) (a 10 (a 5 (b 125) (a 1 (b 111) (b 63))) (b 126))) (b 126))) (b 126))))) (a 20 (a 27 (a
  34 (b 125) (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 13 (b 126) (b 126)) (b 126)))
  (b 126))))) (a 34 (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 4 (b 125) (a 1 (b 63) (b
  95))) (b 126))) (b 126)))) (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 4 (b 125) (a 11 (b 63)
  (b 126))) (b 126))) (b 126))) (b 126)))) (a 27 (a 34 (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b
  125) (a 10 (a 4 (b 125) (a 1 (b 63) (b 95))) (b 126))) (b 126)))) (a 41 (a 2 (b 125) (a 9 (a 3
  (b 125) (a 10 (a 4 (b 125) (a 11 (b 63) (b 126))) (b 126))) (b 126))) (b 126))) (a 34 (a 41 (a 2
  (b 125) (a 9 (a 3 (b 125) (a 10 (a 4 (b 125) (a 11 (b 63) (b 126))) (b 126))) (b 126))) (b 126))
  (b 126))))) (a 33 (a 20 (a 27 (a 34 (b 125) (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10
  (a 13 (b 126) (b 126)) (b 126))) (b 126))))) (a 34 (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125)
  (a 10 (a 4 (b 125) (a 1 (b 63) (b 95))) (b 126))) (b 126)))) (a 41 (a 2 (b 125) (a 9 (a 3 (b
  125) (a 10 (a 4 (b 125) (a 11 (b 63) (b 126))) (b 126))) (b 126))) (b 126)))) (a 27 (a 34 (a 41
  (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 4 (b 125) (a 1 (b 63) (b 95))) (b 126))) (b
  126)))) (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 4 (b 125) (a 11 (b 63) (b 126))) (b 126)))
  (b 126))) (b 126))) (a 34 (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 4 (b 125) (a 11 (b 63)
  (b 126))) (b 126))) (b 126))) (b 126)) (b 126)))) (a 20 (a 27 (a 34 (a 41 (b 125) (a 2 (b 125)
  (a 9 (a 3 (b 125) (a 12 (a 6 (b 125) (a 10 (b 111) (b 126))) (b 126))) (b 126)))) (a 41 (a 2 (b
  125) (a 9 (a 3 (b 125) (a 10 (a 13 (b 126) (b 126)) (b 126))) (b 126))) (b 126))) (a 34 (a 41 (a
  2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 12 (a 1 (b 63) (b 111)) (b 126)) (b 126))) (b 126))) (b
  126)) (b 126))) (a 27 (a 34 (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 12 (a 1 (b 63) (b
  111)) (b 126)) (b 126))) (b 126))) (b 126)) (b 126)) (b 126))))))) (a 25 (a 19 (a 26 (a 33 (a 20
  (b 125) (a 27 (b 125) (a 34 (b 125) (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 5 (b 125) (a
  13 (a 10 (b 111) (b 126)) (b 126)))) (b 126))))))) (a 20 (a 27 (b 125) (a 34 (b 125) (a 41 (b
  125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 12 (b 126) (b 126)) (b 126))) (b 126)))))) (a 27 (a
  34 (b 125) (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 12 (b 126) (b 126)) (b 126)))
  (b 126))))) (a 34 (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 12 (b 126) (b 126)) (b
  126))) (b 126)))) (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 12 (b 126) (b 126)) (b 126))) (b
  126))) (b 126)))))) (a 33 (a 20 (a 27 (b 125) (a 34 (b 125) (a 41 (b 125) (a 2 (b 125) (a 9 (a 3
  (b 125) (a 10 (a 4 (b 125) (a 1 (b 95) (b 63))) (b 126))) (b 126)))))) (a 27 (a 34 (b 125) (a 41
  (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 4 (b 125) (a 1 (b 95) (b 63))) (b 126))) (b
  126))))) (a 34 (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 4 (b 125) (a 1 (b 95) (b
  63))) (b 126))) (b 126)))) (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 5 (b 125) (a 1 (b 111)
  (b 63))) (b 126))) (b 126))) (b 126))))) (a 20 (a 27 (a 34 (b 125) (a 41 (b 125) (a 2 (b 125) (a
  9 (a 3 (b 125) (a 10 (a 13 (b 126) (b 126)) (b 126))) (b 126))))) (a 34 (a 41 (b 125) (a 2 (b
  125) (a 9 (a 3 (b 125) (a 10 (a 4 (b 125) (a 1 (b 63) (b 95))) (b 126))) (b 126)))) (a 41 (a 2
  (b 125) (a 9 (a 3 (b 125) (a 10 (a 4 (b 125) (a 11 (b 63) (b 126))) (b 126))) (b 126))) (b
  126)))) (a 27 (a 34 (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 4 (b 125) (a 1 (b 63)
  (b 95))) (b 126))) (b 126)))) (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 4 (b 125) (a 11 (b
  63) (b 126))) (b 126))) (b 126))) (b 126))) (a 34 (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a
  4 (b 125) (a 11 (b 63) (b 126))) (b 126))) (b 126))) (b 126)) (b 126)))))) (a 26 (a 33 (a 20 (a
  27 (b 125) (a 34 (b 125) (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 4 (b 125) (a 1 (b
  95) (b 63))) (b 126))) (b 126)))))) (a 27 (a 34 (b 125) (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b
  125) (a 10 (a 13 (a 4 (b 125) (b 95)) (b 126)) (b 126))) (b 126))))) (a 34 (a 41 (b 125) (a 2 (b
  125) (a 9 (a 3 (b 125) (a 10 (a 4 (b 125) (a 1 (b 95) (b 63))) (b 126))) (b 126)))) (a 41 (a 2
  (b 125) (a 9 (a 3 (b 125) (a 10 (a 5 (b 125) (a 1 (b 111) (b 63))) (b 126))) (b 126))) (b
  126))))) (a 20 (a 27 (a 34 (b 125) (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 13 (b
  126) (b 126)) (b 126))) (b 126))))) (a 34 (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a
  4 (b 125) (a 1 (b 63) (b 95))) (b 126))) (b 126)))) (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 10
  (a 4 (b 125) (a 11 (b 63) (b 126))) (b 126))) (b 126))) (b 126)))) (a 27 (a 34 (a 41 (b 125) (a
  2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 12 (a 4 (b 125) (b 63)) (b 126)) (b 126))) (b 126)))) (a 41
  (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 11 (a 4 (b 125) (b 63)) (b 126)) (b 126))) (b 126))) (b
  126))) (a 34 (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 4 (b 125) (a 11 (b 63) (b 126))) (b
  126))) (b 126))) (b 126)) (b 126))))) (a 33 (a 20 (a 27 (a 34 (b 125) (a 41 (b 125) (a 2 (b 125)
  (a 9 (a 3 (b 125) (a 10 (a 13 (b 126) (b 126)) (b 126))) (b 126))))) (a 34 (a 41 (b 125) (a 2 (b
  125) (a 9 (a 3 (b 125) (a 10 (a 4 (b 125) (a 1 (b 63) (b 95))) (b 126))) (b 126)))) (a 41 (a 2
  (b 125) (a 9 (a 3 (b 125) (a 10 (a 4 (b 125) (a 11 (b 63) (b 126))) (b 126))) (b 126))) (b
  126)))) (a 27 (a 34 (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 4 (b 125) (a 1 (b 63)
  (b 95))) (b 126))) (b 126)))) (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 4 (b 125) (a 11 (b
  63) (b 126))) (b 126))) (b 126))) (b 126))) (a 34 (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a
  4 (b 125) (a 11 (b 63) (b 126))) (b 126))) (b 126))) (b 126)) (b 126)))) (a 20 (a 27 (a 34 (a 41
  (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 12 (a 6 (b 125) (a 10 (b 111) (b 126))) (b 126))) (b
  126)))) (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 13 (b 126) (b 126)) (b 126))) (b 126))) (b
  126))) (a 34 (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 12 (a 1 (b 63) (b 111)) (b 126)) (b
  126))) (b 126))) (b 126)) (b 126))) (a 27 (a 34 (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 12
  (a 1 (b 63) (b 111)) (b 126)) (b 126))) (b 126))) (b 126)) (b 126)) (b 126)))))) (a 19 (a 26 (a
  33 (a 20 (a 27 (b 125) (a 34 (b 125) (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 12 (b
  126) (b 126)) (b 126))) (b 126)))))) (a 27 (a 34 (b 125) (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b
  125) (a 10 (a 12 (b 126) (b 126)) (b 126))) (b 126))))) (a 34 (a 41 (b 125) (a 2 (b 125) (a 9 (a
  3 (b 125) (a 10 (a 12 (b 126) (b 126)) (b 126))) (b 126)))) (a 41 (a 2 (b 125) (a 9 (a 10 (a 12
  (b 126) (b 126)) (b 126)) (b 126))) (b 126))))) (a 20 (a 27 (a 34 (b 125) (a 41 (b 125) (a 2 (b
  125) (a 9 (a 3 (b 125) (a 4 (b 125) (a 11 (a 10 (b 63) (b 126)) (b 126)))) (b 126))))) (a 34 (a
  41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 12 (b 126) (b 126)) (b 126))) (b 126)))) (a
  41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 11 (a 5 (b 125) (a 10 (b 63) (b 126))) (b 126))) (b 126)))
  (b 126)))) (a 27 (a 34 (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 12 (b 126) (b 126))
  (b 126))) (b 126)))) (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 11 (a 5 (b 125) (a 10 (b 63) (b
  126))) (b 126))) (b 126))) (b 126))) (a 34 (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 12 (b
  126) (b 126)) (b 126))) (b 126))) (b 126)) (b 126))))) (a 33 (a 20 (a 27 (a 34 (b 125) (a 41 (b
  125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 13 (b 126) (b 126)) (b 126))) (b 126))))) (a 34 (a
  41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 4 (b 125) (a 11 (b 63) (b 126))) (b 126))) (b
  126)))) (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 11 (a 1 (b 95) (b 63)) (b 126)) (b 126)))
  (b 126))) (b 126)))) (a 27 (a 34 (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 4 (b 125)
  (a 11 (b 63) (b 126))) (b 126))) (b 126)))) (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 11 (a
  1 (b 95) (b 63)) (b 126)) (b 126))) (b 126))) (b 126))) (a 34 (a 41 (a 2 (b 125) (a 9 (a 3 (b
  125) (a 10 (a 11 (a 1 (b 95) (b 63)) (b 126)) (b 126))) (b 126))) (b 126)) (b 126)))) (a 20 (a
  27 (a 34 (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 13 (b 126) (b 126)) (b 126))) (b
  126)))) (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 11 (a 6 (b 125) (a 10 (b 95) (b 126))) (b 126)))
  (b 126))) (b 126))) (a 34 (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 11 (a 1 (b 63) (b 95))
  (b 126)) (b 126))) (b 126))) (b 126)) (b 126))) (a 27 (a 34 (a 41 (a 2 (b 125) (a 9 (a 3 (b 125)
  (a 10 (a 11 (a 1 (b 63) (b 95)) (b 126)) (b 126))) (b 126))) (b 126)) (b 126)) (b 126))))) (a 26
  (a 33 (a 20 (a 27 (a 34 (b 125) (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 13 (b 126)
  (b 126)) (b 126))) (b 126))))) (a 34 (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 4 (b
  125) (a 11 (b 63) (b 126))) (b 126))) (b 126)))) (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a
  11 (a 1 (b 95) (b 63)) (b 126)) (b 126))) (b 126))) (b 126)))) (a 27 (a 34 (a 41 (b 125) (a 2 (b
  125) (a 9 (a 3 (b 125) (a 10 (a 4 (b 125) (a 11 (b 63) (b 126))) (b 126))) (b 126)))) (a 41 (a 2
  (b 125) (a 9 (a 3 (b 125) (a 10 (a 11 (a 1 (b 95) (b 63)) (b 126)) (b 126))) (b 126))) (b 126)))
  (a 34 (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 11 (a 1 (b 95) (b 63)) (b 126)) (b 126))) (b
  126))) (b 126)) (b 126)))) (a 20 (a 27 (a 34 (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10
  (a 13 (b 126) (b 126)) (b 126))) (b 126)))) (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 11 (a 6 (b
  125) (a 10 (b 95) (b 126))) (b 126))) (b 126))) (b 126))) (a 34 (a 41 (a 2 (b 125) (a 9 (a 3 (b
  125) (a 10 (a 11 (a 1 (b 63) (b 95)) (b 126)) (b 126))) (b 126))) (b 126)) (b 126))) (a 27 (a 34
  (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 11 (a 1 (b 63) (b 95)) (b 126)) (b 126))) (b
  126))) (b 126)) (b 126)) (b 126)))) (a 33 (a 20 (a 27 (a 34 (a 41 (b 125) (a 2 (b 125) (a 9 (a 3
  (b 125) (a 10 (a 13 (b 126) (b 126)) (b 126))) (b 126)))) (a 41 (a 2 (b 125) (a 9 (a 3 (b 125)
  (a 10 (a 13 (b 126) (b 126)) (b 126))) (b 126))) (b 126))) (a 34 (a 41 (a 2 (b 125) (a 9 (a 3 (b
  125) (a 10 (a 11 (a 1 (b 63) (b 95)) (b 126)) (b 126))) (b 126))) (b 126)) (b 126))) (a 27 (a 34
  (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 11 (a 1 (b 63) (b 95)) (b 126)) (b 126))) (b
  126))) (b 126)) (b 126)) (b 126))) (a 20 (a 27 (a 34 (a 41 (a 2 (b 125) (a 9 (a 10 (a 13 (b 126)
  (b 126)) (b 126)) (b 126))) (b 126)) (b 126)) (b 126)) (b 126))))))) (a 18 (a 25 (a 19 (a 26 (a
  33 (a 20 (b 125) (a 27 (b 125) (a 34 (b 125) (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 6
  (b 125) (b 125))) (b 126))))))) (a 20 (a 27 (b 125) (a 34 (b 125) (a 41 (b 125) (a 2 (b 125) (a
  9 (a 3 (b 125) (a 10 (a 4 (b 125) (a 1 (b 95) (b 63))) (b 126))) (b 126)))))) (a 27 (a 34 (b
  125) (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 4 (b 125) (a 1 (b 95) (b 63))) (b
  126))) (b 126))))) (a 34 (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 6 (b 125) (b 125))) (b
  126)))) (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 6 (b 125) (b 125))) (b 126))) (b 126)))))) (a 33
  (a 20 (a 27 (b 125) (a 34 (b 125) (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 4 (b
  125) (a 1 (b 95) (b 63))) (b 126))) (b 126)))))) (a 27 (a 34 (b 125) (a 41 (b 125) (a 2 (b 125)
  (a 9 (a 3 (b 125) (a 10 (a 4 (b 125) (a 1 (b 95) (b 63))) (b 126))) (b 126))))) (a 34 (a 41 (b
  125) (a 2 (b 125) (a 9 (a 10 (a 4 (b 125) (a 13 (a 3 (b 125) (b 95)) (b 126))) (b 126)) (b
  126)))) (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 6 (b 125) (b 125))) (b 126))) (b 126))))) (a 20
  (a 27 (a 34 (b 125) (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 4 (b 125) (a 1 (b 63)
  (b 95))) (b 126))) (b 126))))) (a 34 (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 4 (b
  125) (a 1 (b 63) (b 95))) (b 126))) (b 126)))) (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 4
  (b 125) (a 11 (b 63) (b 126))) (b 126))) (b 126))) (b 126)))) (a 27 (a 34 (a 41 (b 125) (a 2 (b
  125) (a 9 (a 3 (b 125) (a 10 (a 4 (b 125) (a 1 (b 63) (b 95))) (b 126))) (b 126)))) (a 41 (a 2
  (b 125) (a 9 (a 3 (b 125) (a 10 (a 4 (b 125) (a 11 (b 63) (b 126))) (b 126))) (b 126))) (b
  126))) (a 34 (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 6 (b 125) (b 125))) (b 126))) (b 126)) (b
  126)))))) (a 26 (a 33 (a 20 (a 27 (b 125) (a 34 (b 125) (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b
  125) (a 10 (a 4 (b 125) (a 1 (b 95) (b 63))) (b 126))) (b 126)))))) (a 27 (a 34 (b 125) (a 41 (b
  125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 4 (b 125) (a 1 (b 95) (b 63))) (b 126))) (b
  126))))) (a 34 (a 41 (b 125) (a 2 (b 125) (a 9 (a 10 (a 4 (b 125) (a 13 (a 3 (b 125) (b 95)) (b
  126))) (b 126)) (b 126)))) (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 6 (b 125) (b 125))) (b 126)))
  (b 126))))) (a 20 (a 27 (a 34 (b 125) (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 4 (b
  125) (a 1 (b 63) (b 95))) (b 126))) (b 126))))) (a 34 (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b
  125) (a 10 (a 4 (b 125) (a 1 (b 63) (b 95))) (b 126))) (b 126)))) (a 41 (a 2 (b 125) (a 9 (a 3
  (b 125) (a 10 (a 4 (b 125) (a 11 (b 63) (b 126))) (b 126))) (b 126))) (b 126)))) (a 27 (a 34 (a
  41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 4 (b 125) (a 1 (b 63) (b 95))) (b 126))) (b
  126)))) (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 4 (b 125) (a 11 (b 63) (b 126))) (b 126)))
  (b 126))) (b 126))) (a 34 (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 6 (b 125) (b 125))) (b 126)))
  (b 126)) (b 126))))) (a 33 (a 20 (a 27 (a 34 (b 125) (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b
  125) (a 5 (b 125) (b 125))) (b 126))))) (a 34 (a 41 (b 125) (a 2 (b 125) (a 9 (a 10 (a 4 (b 125)
  (a 12 (a 3 (b 125) (b 63)) (b 126))) (b 126)) (b 126)))) (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a
  5 (b 125) (b 125))) (b 126))) (b 126)))) (a 27 (a 34 (a 41 (b 125) (a 2 (b 125) (a 9 (a 10 (a 4
  (b 125) (a 12 (a 3 (b 125) (b 63)) (b 126))) (b 126)) (b 126)))) (a 41 (a 2 (b 125) (a 9 (a 3 (b
  125) (a 5 (b 125) (b 125))) (b 126))) (b 126))) (a 34 (a 41 (a 2 (b 125) (a 9 (a 10 (a 4 (b 125)
  (a 11 (a 3 (b 125) (b 63)) (b 126))) (b 126)) (b 126))) (b 126)) (b 126)))) (a 20 (a 27 (a 34 (a
  41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 5 (b 125) (b 125))) (b 126)))) (a 41 (a 2 (b 125)
  (a 9 (a 3 (b 125) (a 5 (b 125) (b 125))) (b 126))) (b 126))) (a 34 (a 41 (a 2 (b 125) (a 9 (a 3
  (b 125) (a 5 (b 125) (b 125))) (b 126))) (b 126)) (b 126))) (a 27 (a 34 (a 41 (a 2 (b 125) (a 9
  (a 3 (b 125) (a 5 (b 125) (b 125))) (b 126))) (b 126)) (b 126)) (b 126)))))) (a 19 (a 26 (a 33
  (a 20 (a 27 (b 125) (a 34 (b 125) (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 5 (b
  125) (a 1 (b 111) (b 63))) (b 126))) (b 126)))))) (a 27 (a 34 (b 125) (a 41 (b 125) (a 2 (b 125)
  (a 9 (a 3 (b 125) (a 10 (a 5 (b 125) (a 1 (b 111) (b 63))) (b 126))) (b 126))))) (a 34 (a 41 (b
  125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 6 (b 125) (b 125))) (b 126)))) (a 41 (a 2 (b 125) (a 9 (a
  10 (a 5 (b 125) (a 13 (a 3 (b 125) (b 111)) (b 126))) (b 126)) (b 126))) (b 126))))) (a 20 (a 27
  (a 34 (b 125) (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 4 (b 125) (a 11 (b 63) (b
  126))) (b 126))) (b 126))))) (a 34 (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 4 (b
  125) (a 11 (b 63) (b 126))) (b 126))) (b 126)))) (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a
  11 (a 1 (b 95) (b 63)) (b 126)) (b 126))) (b 126))) (b 126)))) (a 27 (a 34 (a 41 (b 125) (a 2 (b
  125) (a 9 (a 3 (b 125) (a 10 (a 4 (b 125) (a 11 (b 63) (b 126))) (b 126))) (b 126)))) (a 41 (a 2
  (b 125) (a 9 (a 3 (b 125) (a 10 (a 11 (a 1 (b 95) (b 63)) (b 126)) (b 126))) (b 126))) (b 126)))
  (a 34 (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 6 (b 125) (b 125))) (b 126))) (b 126)) (b 126)))))
  (a 33 (a 20 (a 27 (a 34 (b 125) (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 4 (b 125)
  (a 11 (b 63) (b 126))) (b 126))) (b 126))))) (a 34 (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125)
  (a 10 (a 4 (b 125) (a 11 (b 63) (b 126))) (b 126))) (b 126)))) (a 41 (a 2 (b 125) (a 9 (a 3 (b
  125) (a 10 (a 5 (b 125) (a 11 (b 63) (b 126))) (b 126))) (b 126))) (b 126)))) (a 27 (a 34 (a 41
  (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 4 (b 125) (a 11 (b 63) (b 126))) (b 126))) (b
  126)))) (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 11 (a 1 (b 95) (b 63)) (b 126)) (b 126)))
  (b 126))) (b 126))) (a 34 (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 6 (b 125) (b 125))) (b 126)))
  (b 126)) (b 126)))) (a 20 (a 27 (a 34 (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 12
  (a 1 (b 63) (b 111)) (b 126)) (b 126))) (b 126)))) (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a
  11 (a 1 (b 63) (b 95)) (b 126)) (b 126))) (b 126))) (b 126))) (a 34 (a 41 (a 2 (b 125) (a 9 (a 3
  (b 125) (a 10 (a 6 (b 125) (a 11 (b 95) (b 126))) (b 126))) (b 126))) (b 126)) (b 126))) (a 27
  (a 34 (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 11 (a 1 (b 63) (b 95)) (b 126)) (b 126))) (b
  126))) (b 126)) (b 126)) (b 126))))) (a 26 (a 33 (a 20 (a 27 (a 34 (b 125) (a 41 (b 125) (a 2 (b
  125) (a 9 (a 3 (b 125) (a 10 (a 4 (b 125) (a 11 (b 63) (b 126))) (b 126))) (b 126))))) (a 34 (a
  41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 4 (b 125) (a 11 (b 63) (b 126))) (b 126))) (b
  126)))) (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 11 (a 1 (b 95) (b 63)) (b 126)) (b 126)))
  (b 126))) (b 126)))) (a 27 (a 34 (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 4 (b 125)
  (a 11 (b 63) (b 126))) (b 126))) (b 126)))) (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 11 (a
  1 (b 95) (b 63)) (b 126)) (b 126))) (b 126))) (b 126))) (a 34 (a 41 (a 2 (b 125) (a 9 (a 3 (b
  125) (a 6 (b 125) (b 125))) (b 126))) (b 126)) (b 126)))) (a 20 (a 27 (a 34 (a 41 (b 125) (a 2
  (b 125) (a 9 (a 3 (b 125) (a 10 (a 12 (a 1 (b 63) (b 111)) (b 126)) (b 126))) (b 126)))) (a 41
  (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 11 (a 1 (b 63) (b 95)) (b 126)) (b 126))) (b 126))) (b
  126))) (a 34 (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 11 (a 1 (b 63) (b 95)) (b 126)) (b
  126))) (b 126))) (b 126)) (b 126))) (a 27 (a 34 (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 11
  (a 1 (b 63) (b 95)) (b 126)) (b 126))) (b 126))) (b 126)) (b 126)) (b 126)))) (a 33 (a 20 (a 27
  (a 34 (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 5 (b 125) (b 125))) (b 126)))) (a 41 (a 2
  (b 125) (a 9 (a 3 (b 125) (a 5 (b 125) (b 125))) (b 126))) (b 126))) (a 34 (a 41 (a 2 (b 125) (a
  9 (a 3 (b 125) (a 5 (b 125) (b 125))) (b 126))) (b 126)) (b 126))) (a 27 (a 34 (a 41 (a 2 (b
  125) (a 9 (a 3 (b 125) (a 5 (b 125) (b 125))) (b 126))) (b 126)) (b 126)) (b 126))) (a 20 (a 27
  (a 34 (a 41 (a 2 (b 125) (a 9 (a 10 (a 12 (a 6 (b 125) (a 3 (b 125) (b 111))) (b 126)) (b 126))
  (b 126))) (b 126)) (b 126)) (b 126)) (b 126)))))) (a 25 (a 19 (a 26 (a 33 (a 20 (a 27 (b 125) (a
  34 (b 125) (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 5 (b 125) (a 1 (b 111) (b 63)))
  (b 126))) (b 126)))))) (a 27 (a 34 (b 125) (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a
  5 (b 125) (a 1 (b 111) (b 63))) (b 126))) (b 126))))) (a 34 (a 41 (b 125) (a 2 (b 125) (a 9 (a 3
  (b 125) (a 6 (b 125) (b 125))) (b 126)))) (a 41 (a 2 (b 125) (a 9 (a 10 (a 5 (b 125) (a 13 (a 3
  (b 125) (b 111)) (b 126))) (b 126)) (b 126))) (b 126))))) (a 20 (a 27 (a 34 (b 125) (a 41 (b
  125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 4 (b 125) (a 11 (b 63) (b 126))) (b 126))) (b
  126))))) (a 34 (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 4 (b 125) (a 11 (b 63) (b
  126))) (b 126))) (b 126)))) (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 11 (a 1 (b 95) (b 63))
  (b 126)) (b 126))) (b 126))) (b 126)))) (a 27 (a 34 (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125)
  (a 10 (a 4 (b 125) (a 11 (b 63) (b 126))) (b 126))) (b 126)))) (a 41 (a 2 (b 125) (a 9 (a 3 (b
  125) (a 10 (a 11 (a 1 (b 95) (b 63)) (b 126)) (b 126))) (b 126))) (b 126))) (a 34 (a 41 (a 2 (b
  125) (a 9 (a 3 (b 125) (a 6 (b 125) (b 125))) (b 126))) (b 126)) (b 126))))) (a 33 (a 20 (a 27
  (a 34 (b 125) (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 4 (b 125) (a 11 (b 63) (b
  126))) (b 126))) (b 126))))) (a 34 (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 4 (b
  125) (a 11 (b 63) (b 126))) (b 126))) (b 126)))) (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a
  11 (a 1 (b 95) (b 63)) (b 126)) (b 126))) (b 126))) (b 126)))) (a 27 (a 34 (a 41 (b 125) (a 2 (b
  125) (a 9 (a 3 (b 125) (a 10 (a 4 (b 125) (a 11 (b 63) (b 126))) (b 126))) (b 126)))) (a 41 (a 2
  (b 125) (a 9 (a 3 (b 125) (a 10 (a 11 (a 1 (b 95) (b 63)) (b 126)) (b 126))) (b 126))) (b 126)))
  (a 34 (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 6 (b 125) (b 125))) (b 126))) (b 126)) (b 126))))
  (a 20 (a 27 (a 34 (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 12 (a 1 (b 63) (b 111))
  (b 126)) (b 126))) (b 126)))) (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 11 (a 1 (b 63) (b
  95)) (b 126)) (b 126))) (b 126))) (b 126))) (a 34 (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a
  11 (a 1 (b 63) (b 95)) (b 126)) (b 126))) (b 126))) (b 126)) (b 126))) (a 27 (a 34 (a 41 (a 2 (b
  125) (a 9 (a 3 (b 125) (a 10 (a 11 (a 1 (b 63) (b 95)) (b 126)) (b 126))) (b 126))) (b 126)) (b
  126)) (b 126))))) (a 26 (a 33 (a 20 (a 27 (a 34 (b 125) (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b
  125) (a 10 (a 4 (b 125) (a 11 (b 63) (b 126))) (b 126))) (b 126))))) (a 34 (a 41 (b 125) (a 2 (b
  125) (a 9 (a 3 (b 125) (a 10 (a 4 (b 125) (a 11 (b 63) (b 126))) (b 126))) (b 126)))) (a 41 (a 2
  (b 125) (a 9 (a 3 (b 125) (a 10 (a 11 (a 1 (b 95) (b 63)) (b 126)) (b 126))) (b 126))) (b
  126)))) (a 27 (a 34 (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 4 (b 125) (a 11 (b 63)
  (b 126))) (b 126))) (b 126)))) (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 5 (b 125) (a 11 (b
  63) (b 126))) (b 126))) (b 126))) (b 126))) (a 34 (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 6 (b
  125) (b 125))) (b 126))) (b 126)) (b 126)))) (a 20 (a 27 (a 34 (a 41 (b 125) (a 2 (b 125) (a 9
  (a 3 (b 125) (a 10 (a 12 (a 1 (b 63) (b 111)) (b 126)) (b 126))) (b 126)))) (a 41 (a 2 (b 125)
  (a 9 (a 3 (b 125) (a 10 (a 11 (a 1 (b 63) (b 95)) (b 126)) (b 126))) (b 126))) (b 126))) (a 34
  (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 11 (a 1 (b 63) (b 95)) (b 126)) (b 126))) (b
  126))) (b 126)) (b 126))) (a 27 (a 34 (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 10 (a 6 (b 125) (a
  11 (b 95) (b 126))) (b 126))) (b 126))) (b 126)) (b 126)) (b 126)))) (a 33 (a 20 (a 27 (a 34 (a
  41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 5 (b 125) (b 125))) (b 126)))) (a 41 (a 2 (b 125)
  (a 9 (a 3 (b 125) (a 5 (b 125) (b 125))) (b 126))) (b 126))) (a 34 (a 41 (a 2 (b 125) (a 9 (a 3
  (b 125) (a 5 (b 125) (b 125))) (b 126))) (b 126)) (b 126))) (a 27 (a 34 (a 41 (a 2 (b 125) (a 9
  (a 3 (b 125) (a 5 (b 125) (b 125))) (b 126))) (b 126)) (b 126)) (b 126))) (a 20 (a 27 (a 34 (a
  41 (a 2 (b 125) (a 9 (a 10 (a 12 (a 6 (b 125) (a 3 (b 125) (b 111))) (b 126)) (b 126)) (b 126)))
  (b 126)) (b 126)) (b 126)) (b 126))))) (a 19 (a 26 (a 33 (a 20 (a 27 (a 34 (b 125) (a 41 (b 125)
  (a 2 (b 125) (a 9 (a 3 (b 125) (a 4 (b 125) (b 125))) (b 126))))) (a 34 (a 41 (b 125) (a 2 (b
  125) (a 9 (a 3 (b 125) (a 4 (b 125) (b 125))) (b 126)))) (a 41 (a 2 (b 125) (a 9 (a 10 (a 11 (a
  5 (b 125) (a 3 (b 125) (b 63))) (b 126)) (b 126)) (b 126))) (b 126)))) (a 27 (a 34 (a 41 (b 125)
  (a 2 (b 125) (a 9 (a 3 (b 125) (a 4 (b 125) (b 125))) (b 126)))) (a 41 (a 2 (b 125) (a 9 (a 10
  (a 11 (a 5 (b 125) (a 3 (b 125) (b 63))) (b 126)) (b 126)) (b 126))) (b 126))) (a 34 (a 41 (a 2
  (b 125) (a 9 (a 10 (a 11 (a 5 (b 125) (a 3 (b 125) (b 63))) (b 126)) (b 126)) (b 126))) (b 126))
  (b 126)))) (a 20 (a 27 (a 34 (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 4 (b 125) (b 125)))
  (b 126)))) (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 4 (b 125) (b 125))) (b 126))) (b 126))) (a 34
  (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 4 (b 125) (b 125))) (b 126))) (b 126)) (b 126))) (a 27
  (a 34 (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 4 (b 125) (b 125))) (b 126))) (b 126)) (b 126)) (b
  126)))) (a 33 (a 20 (a 27 (a 34 (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 4 (b 125) (b
  125))) (b 126)))) (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 4 (b 125) (b 125))) (b 126))) (b
  126))) (a 34 (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 4 (b 125) (b 125))) (b 126))) (b 126)) (b
  126))) (a 27 (a 34 (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 4 (b 125) (b 125))) (b 126))) (b
  126)) (b 126)) (b 126))) (a 20 (a 27 (a 34 (a 41 (a 2 (b 125) (a 9 (a 10 (a 11 (a 6 (b 125) (a 3
  (b 125) (b 95))) (b 126)) (b 126)) (b 126))) (b 126)) (b 126)) (b 126)) (b 126)))) (a 26 (a 33
  (a 20 (a 27 (a 34 (a 41 (b 125) (a 2 (b 125) (a 9 (a 3 (b 125) (a 4 (b 125) (b 125))) (b 126))))
  (a 41 (a 2 (b 125) (a 9 (a 3 (b 125) (a 4 (b 125) (b 125))) (b 126))) (b 126))) (a 34 (a 41 (a 2
  (b 125) (a 9 (a 3 (b 125) (a 4 (b 125) (b 125))) (b 126))) (b 126)) (b 126))) (a 27 (a 34 (a 41
  (a 2 (b 125) (a 9 (a 3 (b 125) (a 4 (b 125) (b 125))) (b 126))) (b 126)) (b 126)) (b 126))) (a
  20 (a 27 (a 34 (a 41 (a 2 (b 125) (a 9 (a 10 (a 11 (a 6 (b 125) (a 3 (b 125) (b 95))) (b 126))
  (b 126)) (b 126))) (b 126)) (b 126)) (b 126)) (b 126))) (a 33 (a 20 (a 27 (a 34 (a 41 (a 2 (b
  125) (a 9 (a 10 (a 11 (a 6 (b 125) (a 3 (b 125) (b 95))) (b 126)) (b 126)) (b 126))) (b 126)) (b
  126)) (b 126)) (b 126)) (b 126))))))

theorem baum7_ok : pruefe 7 seite7 0 0 baum7 = true := by decide +kernel

/-- Nine points, the edges 01, 02, 03 are true, 768 leaves. -/
def baum9 : Baum :=
  a 4 (a 5 (a 11 (b 63) (a 12 (b 63) (a 21 (b 63) (a 13 (b 63) (a 22 (b 63) (a 31 (b 63) (b
  63))))))) (a 6 (a 11 (b 95) (a 12 (b 95) (a 21 (b 95) (a 13 (b 95) (a 22 (b 95) (a 31 (b 95) (b
  95))))))) (a 7 (a 11 (b 159) (a 12 (b 159) (a 21 (b 159) (a 13 (b 159) (a 22 (b 159) (a 31 (b
  159) (b 159))))))) (a 8 (a 11 (b 287) (a 12 (b 287) (a 21 (b 287) (a 13 (b 287) (a 22 (b 287) (a
  31 (b 287) (b 287))))))) (a 11 (a 12 (b 63) (a 21 (b 63) (a 13 (b 63) (a 22 (b 63) (a 31 (b 63)
  (a 14 (b 63) (a 23 (b 63) (a 32 (b 63) (a 41 (b 63) (b 63)))))))))) (a 12 (a 21 (b 63) (a 13 (b
  63) (a 22 (b 63) (a 31 (b 63) (a 14 (b 63) (a 23 (b 63) (a 41 (b 63) (b 63)))))))) (a 21 (a 13
  (b 63) (a 22 (b 63) (a 31 (b 63) (a 14 (b 63) (a 23 (b 63) (a 41 (b 63) (b 63))))))) (a 13 (a 22
  (b 63) (a 31 (b 63) (a 14 (b 63) (a 23 (b 63) (a 32 (b 63) (b 63)))))) (a 22 (a 31 (b 63) (a 14
  (b 63) (a 23 (b 63) (a 32 (b 63) (b 63))))) (a 31 (a 14 (b 63) (a 23 (b 63) (a 32 (b 63) (b
  63)))) (a 14 (b 63) (a 23 (b 63) (a 32 (b 63) (b 63)))))))))))))) (a 5 (a 6 (a 11 (b 111) (a 12
  (b 111) (a 21 (b 111) (a 14 (b 111) (a 23 (b 111) (a 32 (b 111) (b 111))))))) (a 7 (a 11 (b 175)
  (a 12 (b 175) (a 21 (b 175) (a 14 (b 175) (a 23 (b 175) (a 32 (b 175) (b 175))))))) (a 8 (a 11
  (b 303) (a 12 (b 303) (a 21 (b 303) (a 14 (b 303) (a 23 (b 303) (a 32 (b 303) (b 303))))))) (a
  11 (a 12 (b 63) (a 21 (b 63) (a 13 (b 63) (a 22 (b 63) (a 31 (b 63) (a 14 (b 63) (a 23 (b 63) (a
  32 (b 63) (a 41 (b 63) (b 63)))))))))) (a 12 (a 21 (b 63) (a 13 (b 63) (a 22 (b 63) (a 31 (b 63)
  (a 14 (b 63) (a 23 (b 63) (a 41 (b 63) (b 63)))))))) (a 21 (a 13 (b 63) (a 22 (b 63) (a 31 (b
  63) (a 14 (b 63) (a 23 (b 63) (a 41 (b 63) (b 63))))))) (a 14 (a 13 (b 63) (a 22 (b 63) (a 31 (b
  63) (b 63)))) (a 23 (a 13 (b 63) (a 22 (b 63) (a 31 (b 63) (b 63)))) (a 32 (a 13 (b 63) (a 22 (b
  63) (a 31 (b 63) (b 63)))) (a 13 (b 63) (a 22 (b 63) (a 31 (b 63) (b 63))))))))))))) (a 6 (a 7
  (a 11 (b 207) (a 12 (b 207) (a 21 (b 207) (a 15 (b 207) (a 24 (b 207) (a 33 (b 207) (b
  207))))))) (a 8 (a 11 (b 335) (a 12 (b 335) (a 21 (b 335) (a 15 (b 335) (a 24 (b 335) (a 33 (b
  335) (b 335))))))) (a 11 (a 12 (b 95) (a 21 (b 95) (a 13 (b 95) (a 22 (b 95) (a 31 (b 95) (a 14
  (b 111) (a 23 (b 111) (a 32 (b 111) (a 41 (a 15 (b 95) (a 33 (b 95) (a 42 (b 95) (b 95)))) (b
  63)))))))))) (a 12 (a 21 (b 95) (a 13 (b 95) (a 22 (b 95) (a 31 (b 95) (a 14 (b 111) (a 23 (b
  111) (a 32 (b 111) (a 41 (a 15 (b 95) (a 24 (b 95) (a 42 (b 95) (b 95)))) (b 63))))))))) (a 21
  (a 13 (b 95) (a 22 (b 95) (a 31 (b 95) (a 14 (b 111) (a 23 (b 111) (a 32 (b 111) (a 41 (a 15 (b
  95) (a 24 (b 95) (a 42 (b 95) (b 95)))) (b 63)))))))) (a 15 (a 13 (b 95) (a 22 (b 95) (a 31 (b
  95) (b 95)))) (a 24 (a 13 (b 95) (a 22 (b 95) (a 31 (b 95) (b 95)))) (a 33 (a 13 (b 95) (a 22 (b
  95) (a 31 (b 95) (b 95)))) (a 13 (b 95) (a 22 (b 95) (a 31 (b 95) (b 95)))))))))))) (a 7 (a 8 (a
  11 (b 399) (a 12 (b 399) (a 21 (b 399) (a 16 (b 399) (a 25 (b 399) (a 34 (b 399) (b 399)))))))
  (a 11 (a 12 (b 159) (a 21 (b 159) (a 13 (b 159) (a 22 (b 159) (a 31 (b 159) (a 14 (b 175) (a 23
  (b 175) (a 32 (b 175) (a 41 (a 15 (b 207) (a 33 (b 207) (a 24 (b 207) (a 42 (a 51 (b 119) (b
  111)) (b 95))))) (b 63)))))))))) (a 12 (a 21 (b 159) (a 13 (b 159) (a 22 (b 159) (a 31 (b 159)
  (a 14 (b 175) (a 23 (b 175) (a 32 (b 175) (a 41 (a 15 (b 207) (a 24 (b 207) (a 33 (b 207) (a 42
  (a 51 (b 123) (b 111)) (b 95))))) (b 63))))))))) (a 21 (a 13 (b 159) (a 22 (b 159) (a 31 (b 159)
  (a 14 (b 175) (a 23 (b 175) (a 32 (b 175) (a 41 (a 15 (b 207) (a 24 (b 207) (a 33 (b 207) (a 42
  (a 51 (b 125) (b 111)) (b 95))))) (b 63)))))))) (a 16 (a 13 (b 159) (a 22 (b 159) (a 31 (b 159)
  (b 159)))) (a 25 (a 13 (b 159) (a 22 (b 159) (a 31 (b 159) (b 159)))) (a 34 (a 13 (b 159) (a 22
  (b 159) (a 31 (b 159) (b 159)))) (a 13 (b 159) (a 22 (b 159) (a 31 (b 159) (b 159))))))))))) (a
  8 (a 11 (a 12 (b 287) (a 21 (b 287) (a 13 (b 287) (a 22 (b 287) (a 31 (b 287) (a 14 (b 303) (a
  23 (b 303) (a 32 (b 303) (a 41 (a 15 (b 335) (a 33 (b 335) (a 24 (b 335) (a 42 (a 51 (b 119) (b
  111)) (b 95))))) (b 63)))))))))) (a 12 (a 21 (b 287) (a 13 (b 287) (a 22 (b 287) (a 31 (b 287)
  (a 14 (b 303) (a 23 (b 303) (a 32 (b 303) (a 41 (a 15 (b 335) (a 24 (b 335) (a 33 (b 335) (a 42
  (a 51 (b 123) (b 111)) (b 95))))) (b 63))))))))) (a 21 (a 13 (b 287) (a 22 (b 287) (a 31 (b 287)
  (a 14 (b 303) (a 23 (b 303) (a 32 (b 303) (a 41 (a 15 (b 335) (a 24 (b 335) (a 33 (b 335) (a 42
  (a 51 (b 125) (b 111)) (b 95))))) (b 63)))))))) (a 17 (a 13 (b 287) (a 22 (b 287) (a 31 (b 287)
  (b 287)))) (a 26 (a 13 (b 287) (a 22 (b 287) (a 31 (b 287) (b 287)))) (a 35 (a 13 (b 287) (a 22
  (b 287) (a 31 (b 287) (b 287)))) (a 13 (b 287) (a 22 (b 287) (a 31 (b 287) (b 287)))))))))) (a
  11 (a 12 (a 21 (b 63) (a 13 (b 63) (a 22 (b 63) (a 31 (b 63) (a 14 (b 63) (a 23 (b 63) (a 32 (b
  63) (a 41 (b 63) (b 63))))))))) (a 21 (a 13 (b 63) (a 22 (b 63) (a 31 (b 63) (a 14 (b 63) (a 23
  (b 63) (a 32 (b 63) (a 41 (b 63) (b 63)))))))) (a 13 (a 22 (b 63) (a 31 (b 63) (a 14 (b 63) (a
  23 (b 63) (a 32 (b 63) (a 41 (b 63) (b 63))))))) (a 22 (a 31 (b 63) (a 14 (b 63) (a 23 (b 63) (a
  32 (b 63) (a 41 (b 63) (b 63)))))) (a 14 (a 31 (b 63) (a 23 (b 63) (a 32 (b 63) (a 41 (b 63) (b
  63))))) (a 23 (a 31 (b 63) (a 32 (b 63) (a 41 (b 63) (b 63)))) (a 15 (a 31 (b 95) (a 32 (b 111)
  (a 41 (a 24 (b 95) (a 33 (b 95) (a 42 (b 95) (b 95)))) (b 63)))) (a 24 (a 31 (b 95) (a 32 (b
  111) (a 41 (a 33 (b 95) (a 42 (b 95) (b 95))) (b 63)))) (a 16 (a 31 (b 159) (a 32 (b 175) (a 41
  (a 33 (b 207) (a 42 (a 51 (b 119) (b 111)) (b 95))) (b 63)))) (a 25 (a 31 (b 159) (a 32 (b 175)
  (a 41 (a 33 (b 207) (a 42 (a 51 (b 119) (b 111)) (b 95))) (b 63)))) (a 17 (a 31 (b 287) (a 32 (b
  303) (a 41 (a 33 (b 335) (a 42 (a 51 (b 119) (b 111)) (b 95))) (b 63)))) (a 26 (a 31 (b 287) (a
  32 (b 303) (a 41 (a 33 (b 335) (a 42 (a 51 (b 119) (b 111)) (b 95))) (b 63)))) (a 31 (a 32 (b
  63) (a 33 (b 95) (a 51 (a 34 (b 159) (a 52 (a 61 (b 231) (b 207)) (b 175))) (b 111)))) (a 32 (a
  33 (b 111) (a 42 (a 34 (b 175) (a 43 (a 61 (b 215) (b 207)) (b 159))) (b 95))) (a 41 (a 33 (a 34
  (b 207) (a 43 (a 52 (b 183) (b 175)) (b 159))) (a 42 (a 51 (b 119) (b 111)) (b 95))) (b
  63)))))))))))))))) (a 12 (a 21 (a 13 (b 63) (a 22 (b 63) (a 31 (b 63) (a 14 (b 63) (a 23 (b 63)
  (a 41 (b 63) (b 63))))))) (a 13 (a 22 (b 63) (a 31 (b 63) (a 14 (b 63) (a 23 (b 63) (a 32 (b 63)
  (a 41 (b 63) (b 63))))))) (a 31 (a 22 (b 63) (a 14 (b 63) (a 23 (b 63) (a 41 (b 63) (b 63)))))
  (a 14 (a 22 (b 63) (a 23 (b 63) (a 32 (b 63) (a 41 (b 63) (b 63))))) (a 32 (a 22 (b 63) (a 23 (b
  63) (a 41 (b 63) (b 63)))) (a 15 (a 22 (b 95) (a 23 (b 111) (a 41 (a 24 (b 95) (a 33 (b 95) (a
  42 (b 95) (b 95)))) (b 63)))) (a 33 (a 22 (b 95) (a 23 (b 111) (a 41 (a 24 (b 95) (a 42 (b 95)
  (b 95))) (b 63)))) (a 16 (a 22 (b 159) (a 23 (b 175) (a 41 (a 24 (b 207) (a 42 (a 51 (b 123) (b
  111)) (b 95))) (b 63)))) (a 34 (a 22 (b 159) (a 23 (b 175) (a 41 (a 24 (b 207) (a 42 (a 51 (b
  123) (b 111)) (b 95))) (b 63)))) (a 17 (a 22 (b 287) (a 23 (b 303) (a 41 (a 24 (b 335) (a 42 (a
  51 (b 123) (b 111)) (b 95))) (b 63)))) (a 35 (a 22 (b 287) (a 23 (b 303) (a 41 (a 24 (b 335) (a
  42 (a 51 (b 123) (b 111)) (b 95))) (b 63)))) (a 22 (a 23 (b 63) (a 24 (b 95) (a 51 (a 25 (b 159)
  (a 52 (a 61 (b 235) (b 207)) (b 175))) (b 111)))) (a 23 (a 24 (b 111) (a 42 (a 25 (b 175) (a 43
  (a 61 (b 219) (b 207)) (b 159))) (b 95))) (a 41 (a 24 (a 25 (b 207) (a 43 (a 52 (b 187) (b 175))
  (b 159))) (a 42 (a 51 (b 123) (b 111)) (b 95))) (b 63))))))))))))))) (a 21 (a 22 (a 13 (b 63) (a
  31 (b 63) (a 14 (b 63) (a 23 (b 63) (a 32 (b 63) (a 41 (b 63) (b 63))))))) (a 31 (a 13 (b 63) (a
  14 (b 63) (a 23 (b 63) (a 41 (b 63) (b 63))))) (a 23 (a 13 (b 63) (a 14 (b 63) (a 32 (b 63) (a
  41 (b 63) (b 63))))) (a 32 (a 13 (b 63) (a 14 (b 63) (a 41 (b 63) (b 63)))) (a 24 (a 13 (b 95)
  (a 14 (b 111) (a 41 (a 15 (b 95) (a 33 (b 95) (a 42 (b 95) (b 95)))) (b 63)))) (a 33 (a 13 (b
  95) (a 14 (b 111) (a 41 (a 15 (b 95) (a 42 (b 95) (b 95))) (b 63)))) (a 25 (a 13 (b 159) (a 14
  (b 175) (a 41 (a 15 (b 207) (a 42 (a 51 (b 125) (b 111)) (b 95))) (b 63)))) (a 34 (a 13 (b 159)
  (a 14 (b 175) (a 41 (a 15 (b 207) (a 42 (a 51 (b 125) (b 111)) (b 95))) (b 63)))) (a 26 (a 13 (b
  287) (a 14 (b 303) (a 41 (a 15 (b 335) (a 42 (a 51 (b 125) (b 111)) (b 95))) (b 63)))) (a 35 (a
  13 (b 287) (a 14 (b 303) (a 41 (a 15 (b 335) (a 42 (a 51 (b 125) (b 111)) (b 95))) (b 63)))) (a
  13 (a 14 (b 63) (a 15 (b 95) (a 51 (a 16 (b 159) (a 52 (a 61 (b 237) (b 207)) (b 175))) (b
  111)))) (a 14 (a 15 (b 111) (a 42 (a 16 (b 175) (a 43 (a 61 (b 221) (b 207)) (b 159))) (b 95)))
  (a 41 (a 15 (a 16 (b 207) (a 43 (a 52 (b 189) (b 175)) (b 159))) (a 42 (a 51 (b 125) (b 111)) (b
  95))) (b 63)))))))))))))) (a 13 (a 22 (a 31 (b 63) (a 14 (b 63) (a 23 (b 63) (a 32 (b 63) (b
  63))))) (a 31 (a 14 (b 63) (a 23 (b 63) (a 32 (b 63) (b 63)))) (a 14 (a 23 (b 63) (a 32 (b 63)
  (a 41 (b 63) (b 63)))) (a 15 (a 24 (b 95) (a 33 (b 95) (a 42 (b 95) (b 95)))) (a 16 (a 25 (b
  159) (a 34 (b 159) (a 43 (b 159) (b 159)))) (a 17 (a 26 (b 287) (a 35 (b 287) (a 44 (b 287) (b
  287)))) (a 23 (a 32 (b 63) (a 41 (b 63) (a 24 (a 33 (b 95) (a 51 (b 111) (b 111))) (a 33 (a 42
  (b 95) (a 51 (b 111) (a 25 (a 52 (b 175) (a 34 (b 159) (b 175))) (a 34 (a 61 (b 207) (b 207)) (a
  43 (b 159) (b 159)))))) (a 42 (b 95) (b 95)))))) (a 32 (a 41 (b 63) (a 33 (a 24 (b 95) (a 51 (b
  111) (b 111))) (a 24 (a 42 (b 95) (a 51 (b 111) (a 25 (a 61 (b 207) (a 34 (b 159) (b 207))) (a
  34 (a 52 (b 175) (b 175)) (a 43 (b 159) (b 159)))))) (a 42 (b 95) (b 95))))) (a 41 (b 63) (b
  63)))))))))) (a 22 (a 31 (a 14 (b 63) (a 23 (b 63) (a 32 (b 63) (b 63)))) (a 23 (a 14 (b 63) (a
  32 (b 63) (a 41 (b 63) (b 63)))) (a 24 (a 15 (b 95) (a 33 (b 95) (a 42 (b 95) (b 95)))) (a 25 (a
  16 (b 159) (a 34 (b 159) (a 43 (b 159) (b 159)))) (a 26 (a 17 (b 287) (a 35 (b 287) (a 44 (b
  287) (b 287)))) (a 14 (a 32 (b 63) (a 41 (b 63) (a 15 (a 33 (b 95) (a 51 (b 111) (b 111))) (a 33
  (a 42 (b 95) (a 51 (b 111) (a 16 (a 52 (b 175) (a 34 (b 159) (b 175))) (a 34 (a 61 (b 207) (b
  207)) (a 43 (b 159) (b 159)))))) (a 42 (b 95) (b 95)))))) (a 32 (a 41 (b 63) (a 33 (a 15 (b 95)
  (a 51 (b 111) (b 111))) (a 15 (a 42 (b 95) (a 51 (b 111) (a 16 (a 61 (b 207) (a 34 (b 159) (b
  207))) (a 34 (a 52 (b 175) (b 175)) (a 43 (b 159) (b 159)))))) (a 42 (b 95) (b 95))))) (a 41 (b
  63) (b 63))))))))) (a 31 (a 32 (a 14 (b 63) (a 23 (b 63) (a 41 (b 63) (b 63)))) (a 33 (a 15 (b
  95) (a 24 (b 95) (a 42 (b 95) (b 95)))) (a 34 (a 16 (b 159) (a 25 (b 159) (a 43 (b 159) (b
  159)))) (a 35 (a 17 (b 287) (a 26 (b 287) (a 44 (b 287) (b 287)))) (a 14 (a 23 (b 63) (a 41 (b
  63) (a 15 (a 24 (b 95) (a 51 (b 111) (b 111))) (a 24 (a 42 (b 95) (a 51 (b 111) (a 16 (a 52 (b
  175) (a 25 (b 159) (b 175))) (a 25 (a 61 (b 207) (b 207)) (a 43 (b 159) (b 159)))))) (a 42 (b
  95) (b 95)))))) (a 23 (a 41 (b 63) (a 24 (a 15 (b 95) (a 51 (b 111) (b 111))) (a 15 (a 42 (b 95)
  (a 51 (b 111) (a 16 (a 61 (b 207) (a 25 (b 159) (b 207))) (a 25 (a 52 (b 175) (b 175)) (a 43 (b
  159) (b 159)))))) (a 42 (b 95) (b 95))))) (a 41 (b 63) (b 63)))))))) (a 14 (a 23 (b 63) (a 32 (b
  63) (a 41 (b 63) (b 63)))) (a 23 (a 32 (b 63) (a 41 (b 63) (b 63))) (a 32 (a 41 (b 63) (b 63))
  (a 41 (b 63) (b 63)))))))))))))))

theorem baum9_ok : pruefe 9 (fun _ a => a) (0 ||| 2^1 ||| 2^2 ||| 2^3) 0 baum9 = true := by
  decide +kernel

/-- Six points, no true edge at 0 and 1, 55 leaves. -/
def baum6 : Baum :=
  a 15 (a 16 (a 22 (a 17 (a 23 (a 29 (b 63) (b 63)) (a 29 (b 63) (b 63))) (a 23 (a 29 (b 63) (b
  63)) (a 29 (b 63) (b 63)))) (a 17 (a 23 (a 29 (b 63) (b 63)) (a 29 (b 63) (b 63))) (a 23 (a 29
  (b 63) (b 63)) (a 29 (b 63) (b 63))))) (a 22 (a 23 (a 17 (a 29 (b 63) (b 63)) (a 29 (b 63) (b
  63))) (a 17 (a 29 (b 63) (b 63)) (a 29 (b 63) (b 63)))) (a 17 (a 23 (a 29 (b 63) (b 63)) (a 29
  (b 63) (b 63))) (a 29 (a 23 (b 63) (b 63)) (b 63))))) (a 16 (a 22 (a 29 (a 17 (a 23 (b 63) (b
  63)) (a 23 (b 63) (b 63))) (a 17 (a 23 (b 63) (b 63)) (a 23 (b 63) (b 63)))) (a 17 (a 29 (a 23
  (b 63) (b 63)) (a 23 (b 63) (b 63))) (a 23 (a 29 (b 63) (b 63)) (b 63)))) (a 22 (a 23 (a 29 (a
  17 (b 63) (b 63)) (a 17 (b 63) (b 63))) (a 17 (a 29 (b 63) (b 63)) (b 63))) (a 17 (b 63) (b
  63))))

theorem baum6_ok : pruefe 6 (fun _ a => a) 0 (0 ||| 2^1 ||| 2^2 ||| 2^3 ||| 2^4 ||| 2^5 ||| 2^8 |||
    2^9 ||| 2^10 ||| 2^11) baum6 = true := by decide +kernel

end

/-! ### The proof -/

section
variable {α : Type*} [DecidableEq α] {f : Finset α → Bool} {Y : Finset α}

theorem als_liste {C : Finset α} {n : ℕ} (h : C.card = n) :
    ∃ l : List α, l.length = n ∧ l.Nodup ∧ l.toFinset = C :=
  ⟨C.toList, by rw [length_toList, h], nodup_toList C, toList_toFinset C⟩

/-- On each six-set at most one colour reaches six. -/
def Selten (f : Finset α → Bool) (Y : Finset α) : Prop :=
  ∀ S ⊆ Y, S.card = 6 → ¬ (6 ≤ (Zwei f true S).card ∧ 6 ≤ (Zwei f false S).card)

/-- Exchanging one point does not change the rare colour. -/
theorem austausch (K : Selten f Y) {C : Finset α} {x y : α} (C5 : C.card = 5) (CY : C ⊆ Y)
    (xY : x ∈ Y) (yY : y ∈ Y) (xC : x ∉ C) (yC : y ∉ C) (xy : x ≠ y)
    (h1 : ¬ 6 ≤ (Zwei f true (insert x C)).card) :
    6 ≤ (Zwei f false (insert y C)).card := by
  by_contra h2
  obtain ⟨l, len, nd, rfl⟩ := als_liste C5
  match l, len with
  | [c1, c2, c3, c4, c5], _ =>
    obtain ⟨m, c, sub, hm⟩ := pruefe_liste f baum7_ok [x, y, c1, c2, c3, c4, c5] rfl
      (by simp only [List.mem_toFinset] at xC yC
          exact List.nodup_cons.mpr ⟨by simpa [xy] using xC, List.nodup_cons.mpr ⟨yC, nd⟩⟩) x
      .null .null
    have subY := sub.trans (show _ ⊆ Y by
      intro z hz
      simp only [List.toFinset_cons, mem_insert] at hz
      rcases hz with rfl | rfl | hz
      · exact xY
      · exact yY
      · exact CY (by simpa using hz))
    by_cases m1 : m = 125
    · subst m1
      have := hm true (by decide)
      rw [show (liste 7 125).toFinset = {0, 2, 3, 4, 5, 6} by decide] at this
      exact h1 (by simpa [image_insert] using this)
    by_cases m2 : m = 126
    · subst m2
      have := hm false (by decide)
      rw [show (liste 7 126).toFinset = {1, 2, 3, 4, 5, 6} by decide] at this
      exact h2 (by simpa [image_insert] using this)
    exact K _ subY c ⟨hm true (by simp [seite7, m2]), hm false (by simp [seite7, m1])⟩

/-- The rare colour is the same on all six-sets. -/
theorem konstant (K : Selten f Y) :
    (∀ S ⊆ Y, S.card = 6 → ¬ 6 ≤ (Zwei f true S).card) ∨
    (∀ S ⊆ Y, S.card = 6 → ¬ 6 ≤ (Zwei f false S).card) := by
  by_contra! h
  obtain ⟨⟨S, SY, S6, hS⟩, T, TY, T6, hT⟩ := h
  have hS : ¬ 6 ≤ (Zwei f false S).card := fun h => K S SY S6 ⟨hS, h⟩
  have key : ∀ n, ∀ T ⊆ Y, T.card = 6 → (T \ S).card = n → ¬ 6 ≤ (Zwei f false T).card := by
    intro n
    induction n with
    | zero =>
      intro T _ T6 e
      have := eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp e)) (by omega)
      rwa [this]
    | succ n ih =>
      intro T TY T6 e hT
      obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (T \ S).card by omega)
      have e' := card_sdiff_add_card_inter T S
      have e'' := card_sdiff_add_card_inter S T
      rw [inter_comm] at e''
      obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (S \ T).card by omega)
      obtain ⟨xT, xS⟩ := mem_sdiff.mp hx
      obtain ⟨yS, yT⟩ := mem_sdiff.mp hy
      have xy : x ≠ y := fun e => yT (e ▸ xT)
      have yE : y ∉ T.erase x := fun h => yT (mem_of_mem_erase h)
      have E5 : (T.erase x).card = 5 := by rw [card_erase_of_mem xT, T6]
      refine ih (insert y (T.erase x)) (insert_subset (SY yS) ((erase_subset _ _).trans TY))
        (by rw [card_insert_of_notMem yE, E5]) ?_ ?_
      · rw [insert_sdiff_of_mem _ yS, erase_sdiff_comm, card_erase_of_mem hx, e]; rfl
      · refine austausch K E5 ((erase_subset _ _).trans TY) (TY xT) (SY yS) (notMem_erase x T) yE
          xy ?_
        rw [insert_erase xT]
        exact fun h => K T TY T6 ⟨h, hT⟩
  exact key _ T TY T6 rfl hT

def nachbarn (f : Finset α → Bool) (Y : Finset α) (u : α) : Finset α :=
  Y.filter fun v => v ≠ u ∧ f {u, v} = true

theorem mem_nachbarn {u v : α} : v ∈ nachbarn f Y u ↔ v ∈ Y ∧ v ≠ u ∧ f {u, v} = true := by
  simp [nachbarn]

theorem nachbarn_symm {u v : α} (uY : u ∈ Y) (h : v ∈ nachbarn f Y u) : u ∈ nachbarn f Y v := by
  obtain ⟨_, ne, e⟩ := mem_nachbarn.mp h
  exact mem_nachbarn.mpr ⟨uY, ne.symm, by rwa [pair_comm]⟩

/-- Every degree is at most two. -/
theorem grad (O : ∀ S ⊆ Y, S.card = 6 → ¬ 6 ≤ (Zwei f true S).card) (Y9 : Y.card = 9)
    {u : α} (uY : u ∈ Y) : (nachbarn f Y u).card ≤ 2 := by
  by_contra! big
  obtain ⟨D, sub, D3⟩ := exists_subset_card_eq (show 3 ≤ _ from big)
  have inf (v) (hv : v ∈ D) := mem_nachbarn.mp (sub hv)
  have uD : u ∉ D := fun h => (inf u h).2.1 rfl
  have DY : insert u D ⊆ Y := insert_subset uY fun v hv => (inf v hv).1
  obtain ⟨r, lr, nr, er⟩ := als_liste (C := Y \ insert u D) (n := 5) (by
    rw [card_sdiff_of_subset DY, card_insert_of_notMem uD, D3, Y9])
  obtain ⟨l, ll, nl, rfl⟩ := als_liste D3
  match l, ll with
  | [v1, v2, v3], _ =>
    have k (v) (hv : v ∈ [v1, v2, v3]) : f {u, v} = true := (inf v (List.mem_toFinset.mpr hv)).2.2
    have out (z) (hz : z ∈ r) : z ∉ u :: [v1, v2, v3] := fun h => by
      have : z ∈ Y \ insert u [v1, v2, v3].toFinset := er ▸ List.mem_toFinset.mpr hz
      exact (mem_sdiff.mp this).2 (by simpa using h)
    obtain ⟨m, c, sub, hm⟩ := pruefe_liste f baum9_ok ((u :: [v1, v2, v3]) ++ r) (by simp [lr])
      (List.nodup_append.mpr ⟨List.nodup_cons.mpr ⟨by simpa using uD, nl⟩, nr,
        fun a ha b hb e => out b hb (e ▸ ha)⟩) u
      (((Passt.null.zu (e := 1) (by simpa using k v1 (by simp))).zu (e := 2)
        (by simpa using k v2 (by simp))).zu (e := 3) (by simpa using k v3 (by simp))) .null
    refine O _ (sub.trans fun z hz => ?_) c (hm true rfl)
    rcases List.mem_append.mp (List.mem_toFinset.mp hz) with h | h
    · exact DY (by simpa using h)
    · exact (mem_sdiff.mp (er ▸ List.mem_toFinset.mpr h : z ∈ Y \ _)).1

/-- Two nonadjacent points have together at least four neighbours. -/
theorem vereinigung (O : ∀ S ⊆ Y, S.card = 6 → ¬ 6 ≤ (Zwei f true S).card) (Y9 : Y.card = 9)
    {u v : α} (uY : u ∈ Y) (vY : v ∈ Y) (uv : u ≠ v) (e : f {u, v} = false) :
    4 ≤ (nachbarn f Y u ∪ nachbarn f Y v).card := by
  by_contra! few
  have big : 4 ≤ (Y \ (insert u (insert v (nachbarn f Y u ∪ nachbarn f Y v)))).card := by
    have := le_card_sdiff (insert u (insert v (nachbarn f Y u ∪ nachbarn f Y v))) Y
    have := card_insert_le u (insert v (nachbarn f Y u ∪ nachbarn f Y v))
    have := card_insert_le v (nachbarn f Y u ∪ nachbarn f Y v)
    omega
  obtain ⟨D, sub, D4⟩ := exists_subset_card_eq big
  have inf (z) (hz : z ∈ D) : z ∈ Y ∧ z ≠ u ∧ z ≠ v ∧ f {u, z} = false ∧ f {v, z} = false := by
    obtain ⟨zY, h⟩ := mem_sdiff.mp (sub hz)
    simp only [mem_insert, mem_union, mem_nachbarn, not_or, not_and, Bool.not_eq_true] at h
    exact ⟨zY, h.1, h.2.1, h.2.2.1 zY h.1, h.2.2.2 zY h.2.1⟩
  obtain ⟨l, ll, nl, rfl⟩ := als_liste D4
  match l, ll with
  | [z1, z2, z3, z4], _ =>
    have k (z) (hz : z ∈ [z1, z2, z3, z4]) := inf z (List.mem_toFinset.mpr hz)
    obtain ⟨m, c, sub, hm⟩ := pruefe_liste f baum6_ok (u :: v :: [z1, z2, z3, z4]) rfl
      (List.nodup_cons.mpr ⟨fun h => by
          rcases List.mem_cons.mp h with h | h
          · exact uv h
          · exact (k u h).2.1 rfl,
        List.nodup_cons.mpr ⟨fun h => (k v h).2.2.1 rfl, nl⟩⟩) u .null
      ((((((((Passt.null.zu (e := 1) (by simpa using e)).zu (e := 2)
        (by simpa using (k z1 (by simp)).2.2.2.1)).zu (e := 3)
        (by simpa using (k z2 (by simp)).2.2.2.1)).zu (e := 4)
        (by simpa using (k z3 (by simp)).2.2.2.1)).zu (e := 5)
        (by simpa using (k z4 (by simp)).2.2.2.1)).zu (e := 8)
        (by simpa using (k z1 (by simp)).2.2.2.2)).zu (e := 9)
        (by simpa using (k z2 (by simp)).2.2.2.2)).zu (e := 10)
        (by simpa using (k z3 (by simp)).2.2.2.2) |>.zu (e := 11)
        (by simpa using (k z4 (by simp)).2.2.2.2))
    refine O _ (sub.trans fun z hz => ?_) c (hm true rfl)
    rcases List.mem_cons.mp (List.mem_toFinset.mp hz) with rfl | h
    · exact uY
    rcases List.mem_cons.mp h with rfl | h
    · exact vY
    · exact (k z h).1

/-- One rare colour on nine points is impossible. -/
theorem einseitig (Y9 : Y.card = 9) :
    ∃ S ⊆ Y, S.card = 6 ∧ 6 ≤ (Zwei f true S).card := by
  by_contra! O'
  have O : ∀ S ⊆ Y, S.card = 6 → ¬ 6 ≤ (Zwei f true S).card := fun S a b => not_le.mpr (O' S a b)
  -- All degrees are two, and nonadjacent points have no common neighbour.
  have fern (u v) (uY : u ∈ Y) (vY : v ∈ Y) (uv : u ≠ v) (e : f {u, v} = false) :
      (nachbarn f Y u).card = 2 ∧ Disjoint (nachbarn f Y u) (nachbarn f Y v) := by
    have a := vereinigung O Y9 uY vY uv e
    have b := card_union_add_card_inter (nachbarn f Y u) (nachbarn f Y v)
    have c := grad O Y9 uY
    have d := grad O Y9 vY
    exact ⟨by omega, disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))⟩
  have zwei (u) (uY : u ∈ Y) : (nachbarn f Y u).card = 2 := by
    have : 0 < (Y \ insert u (nachbarn f Y u)).card := by
      have := le_card_sdiff (insert u (nachbarn f Y u)) Y
      have := card_insert_le u (nachbarn f Y u)
      have := grad O Y9 uY
      omega
    obtain ⟨v, hv⟩ := card_pos.mp this
    obtain ⟨vY, h⟩ := mem_sdiff.mp hv
    simp only [mem_insert, mem_nachbarn, not_or, not_and, Bool.not_eq_true] at h
    exact (fern u v uY vY (Ne.symm h.1) (h.2 vY h.1)).1
  -- Every point lies in a triangle that contains all neighbours of its points.
  have dreieck (u) (uY : u ∈ Y) : ∃ v ∈ Y, ∃ w ∈ Y, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      f {u, v} = true ∧ f {u, w} = true ∧ f {v, w} = true ∧ nachbarn f Y u = {v, w} ∧
      nachbarn f Y v = {u, w} ∧ nachbarn f Y w = {u, v} := by
    obtain ⟨v, w, vw, e⟩ := card_eq_two.mp (zwei u uY)
    have hv : v ∈ nachbarn f Y u := by simp [e]
    have hw : w ∈ nachbarn f Y u := by simp [e]
    obtain ⟨vY, vu, fv⟩ := mem_nachbarn.mp hv
    obtain ⟨wY, wu, fw⟩ := mem_nachbarn.mp hw
    have fvw : f {v, w} = true := by
      by_contra n
      exact disjoint_left.mp (fern v w vY wY vw (by simpa using n)).2 (nachbarn_symm uY hv)
        (nachbarn_symm uY hw)
    have nvw : w ∈ nachbarn f Y v := mem_nachbarn.mpr ⟨wY, vw.symm, fvw⟩
    refine ⟨v, vY, w, wY, vu.symm, wu.symm, vw, fv, fw, fvw, e, ?_, ?_⟩
    · exact (eq_of_subset_of_card_le (insert_subset (nachbarn_symm uY hv)
        (singleton_subset_iff.mpr nvw)) (by rw [zwei v vY, card_pair wu.symm])).symm
    · exact (eq_of_subset_of_card_le (insert_subset (nachbarn_symm uY hw)
        (singleton_subset_iff.mpr (nachbarn_symm vY nvw))) (by rw [zwei w wY, card_pair vu.symm])).symm
  obtain ⟨u, uY⟩ := card_pos.mp (show 0 < Y.card by omega)
  obtain ⟨v, vY, w, wY, uv, uw, vw, f1, f2, f3, nu, nv, nw⟩ := dreieck u uY
  have : 0 < (Y \ {u, v, w}).card := by
    have := le_card_sdiff {u, v, w} Y
    have := card_le_three (a := u) (b := v) (c := w)
    omega
  obtain ⟨x, hx⟩ := card_pos.mp this
  obtain ⟨xY, hx⟩ := mem_sdiff.mp hx
  obtain ⟨y, yY, z, zY, xy, xz, yz, g1, g2, g3, _, _, _⟩ := dreieck x xY
  -- A neighbour of x outside the first triangle.
  have weg (y) (yY : y ∈ Y) (xy : x ≠ y) (g : f {x, y} = true) : y ∉ ({u, v, w} : Finset α) := by
    intro m
    have nx : x ∈ nachbarn f Y y := mem_nachbarn.mpr ⟨xY, xy, by rwa [pair_comm]⟩
    simp only [mem_insert, mem_singleton] at m
    refine hx ?_
    rcases m with rfl | rfl | rfl
    · rw [nu] at nx; simp only [mem_insert, mem_singleton] at nx ⊢; tauto
    · rw [nv] at nx; simp only [mem_insert, mem_singleton] at nx ⊢; tauto
    · rw [nw] at nx; simp only [mem_insert, mem_singleton] at nx ⊢; tauto
  have dis : Disjoint ({u, v, w} : Finset α) {x, y, z} := by
    rw [disjoint_right]
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact hx
    · exact weg _ yY xy g1
    · exact weg _ zY xz g2
  have t1 : ({u, v, w} : Finset α).card = 3 := card_eq_three.mpr ⟨u, v, w, uv, uw, vw, rfl⟩
  have t2 : ({x, y, z} : Finset α).card = 3 := card_eq_three.mpr ⟨x, y, z, xy, xz, yz, rfl⟩
  have alle {a b c : α} (h1 : f {a, b} = true) (h2 : f {a, c} = true) (h3 : f {b, c} = true) :
      ∀ P ∈ powersetCard 2 {a, b, c}, f P = true := by
    intro P hP
    obtain ⟨PS, P2⟩ := mem_powersetCard.mp hP
    obtain ⟨p, q, pq, rfl⟩ := card_eq_two.mp P2
    have hp := PS (mem_insert_self p {q})
    have hq := PS (mem_insert_of_mem (mem_singleton_self q))
    simp only [mem_insert, mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      first | exact absurd rfl pq | assumption | rwa [pair_comm]
  refine O ({u, v, w} ∪ {x, y, z}) ?_ (by rw [card_union_of_disjoint dis, t1, t2]) ?_
  · intro a ha
    simp only [mem_union, mem_insert, mem_singleton] at ha
    rcases ha with (rfl | rfl | rfl) | rfl | rfl | rfl <;> assumption
  · have d2 : Disjoint (powersetCard 2 ({u, v, w} : Finset α)) (powersetCard 2 {x, y, z}) := by
      rw [disjoint_left]
      intro P h1 h2
      obtain ⟨p1, c⟩ := mem_powersetCard.mp h1
      obtain ⟨a, ha⟩ := card_pos.mp (show 0 < P.card by omega)
      exact disjoint_left.mp dis (p1 ha) ((mem_powersetCard.mp h2).1 ha)
    have six : (powersetCard 2 ({u, v, w} : Finset α) ∪ powersetCard 2 {x, y, z}).card = 6 := by
      rw [card_union_of_disjoint d2, card_powersetCard, card_powersetCard, t1, t2]; rfl
    rw [← six]
    refine card_le_card fun P hP => mem_zwei.mpr ?_
    rcases mem_union.mp hP with h | h
    · obtain ⟨p, c⟩ := mem_powersetCard.mp h
      exact ⟨p.trans subset_union_left, .inl ⟨c, alle f1 f2 f3 P h⟩⟩
    · obtain ⟨p, c⟩ := mem_powersetCard.mp h
      exact ⟨p.trans subset_union_right, .inl ⟨c, alle g1 g2 g3 P h⟩⟩

/-- Among nine points there are six on which both colours have six hits. -/
theorem neun (f : Finset α → Bool) {Y : Finset α} (Y9 : Y.card = 9) :
    ∃ S ⊆ Y, S.card = 6 ∧ 6 ≤ (Zwei f true S).card ∧ 6 ≤ (Zwei f false S).card := by
  by_contra! h
  have K : Selten f Y := fun S SY S6 ⟨a, b⟩ => absurd (h S SY S6 a) (not_lt.mpr b)
  rcases konstant K with O | O
  · obtain ⟨S, a, b, c⟩ := einseitig (f := f) Y9
    exact O S a b c
  · obtain ⟨S, a, b, c⟩ := einseitig (f := fun T => !f T) Y9
    rw [zwei_nicht] at c
    exact O S a b c

end
end Kern
