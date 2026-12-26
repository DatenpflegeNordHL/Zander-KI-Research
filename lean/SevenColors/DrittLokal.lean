/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Mehr9

/-! # The graph of one minority colour, small configurations

`Lok f t` collects the two local facts on the graph of the `t`-pairs that the point bound needs:
at most five edges on five points, and at most five six-sets with exactly six edges on nine points.
Four small configurations are excluded by certificates of type `Bw`, checked in the kernel. -/

open Finset
namespace Kern.Dritt
open Neuner (anz)

variable {n : ℕ} {f : Finset (Fin n) → Option (Fin 3)} {t : Fin 3}

/-- The pair `x y` has colour `t`. -/
def Adj (f : Finset (Fin n) → Option (Fin 3)) (t : Fin 3) (x y : Fin n) : Prop :=
  x ≠ y ∧ f {x, y} = some t

instance : DecidableRel (Adj f t) := fun x y => inferInstanceAs (Decidable (x ≠ y ∧ _))

theorem Adj.symm {x y : Fin n} (h : Adj f t x y) : Adj f t y x :=
  ⟨h.1.symm, by rw [pair_comm]; exact h.2⟩

theorem Adj.ne {x y : Fin n} (h : Adj f t x y) : x ≠ y := h.1

theorem adj_comm {x y : Fin n} : Adj f t x y ↔ Adj f t y x := ⟨Adj.symm, Adj.symm⟩

structure Lok (f : Finset (Fin n) → Option (Fin 3)) (t : Fin 3) : Prop where
  fuenf : ∀ X : Finset (Fin n), X.card ≤ 5 → anz f X t ≤ 5
  sechs : ∀ F : Finset (Finset (Fin n)), F.card = 6 → (F.biUnion id).card ≤ 9 →
    ¬ ∀ T ∈ F, T.card = 6 ∧ anz f T t = 6

/-- Certificates: a five-set with six edges, six six-sets with exactly six edges, a case split on
the pair `i j` (first without, then with the edge). -/
inductive Bw
  | f (T : ℕ)
  | s (l : List ℕ)
  | z (i j : ℕ) (a b : Bw)

/-- Code of the pair `i < j`. -/
def pk (i j : ℕ) : ℕ := 10*i + j

/-- All codes of pairs of points below ten. -/
def pkL : List (ℕ × ℕ) :=
  (List.range 10).flatMap fun i => ((List.range 10).filter (i < ·)).map fun j => (i, j)

def punkteL (T : ℕ) : List ℕ := (List.range 10).filter (T.testBit ·)

/-- Number of pairs in `T` with their bit in `m`. -/
def zaehlt (m T : ℕ) : ℕ :=
  (pkL.filter fun p => T.testBit p.1 && T.testBit p.2 && m.testBit (pk p.1 p.2)).length

def pruefe (k : ℕ) : Bw → ℕ → ℕ → Bool
  | .f T, J, _ => decide (T < 2^k) && decide ((punkteL T).length ≤ 5) && decide (6 ≤ zaehlt J T)
  | .s l, J, N => l.length == 6 && decide l.Nodup &&
      l.all (fun T => decide (T < 2^k) && (punkteL T).length == 6 && decide (6 ≤ zaehlt J T) &&
        decide (9 ≤ zaehlt N T)) && decide ((punkteL (l.foldr (· ||| ·) 0)).length ≤ 9)
  | .z i j a b, J, N => decide (i < j) && decide (j < k) && pruefe k a J (N ||| 2^pk i j) &&
      pruefe k b (J ||| 2^pk i j) N

open Classical in
/-- The set of the points named by the mask `T`. -/
noncomputable def bild (l : List (Fin n)) (T : ℕ) : Finset (Fin n) :=
  univ.filter fun x => ∃ i, T.testBit i = true ∧ l[i]? = some x

theorem mem_bild {l : List (Fin n)} {T : ℕ} {x : Fin n} :
    x ∈ bild l T ↔ ∃ i, T.testBit i = true ∧ l[i]? = some x := by simp [bild]

theorem lt_of_bit {T k i : ℕ} (h : T < 2^k) (b : T.testBit i = true) : i < k := by
  by_contra c
  rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))] at b
  cases b

variable {l : List (Fin n)}

theorem get_inj (nd : l.Nodup) {i j : ℕ} {x : Fin n} (hi : l[i]? = some x) (hj : l[j]? = some x) :
    i = j := by
  obtain ⟨a, ha⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨b, hb⟩ := List.getElem?_eq_some_iff.mp hj
  exact (List.Nodup.getElem_inj_iff nd).mp (ha.trans hb.symm)

theorem card_bild (nd : l.Nodup) (le : l.length ≤ 10) {T : ℕ} (h : T < 2^l.length) :
    (bild l T).card = (punkteL T).length := by
  have nd' : (punkteL T).Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup nd']
  symm
  refine card_bij (fun i _ => if h : i < l.length then l[i] else l[0]'(by
      rcases Nat.eq_zero_or_pos l.length with z | z
      · rename_i hi
        have := (List.mem_filter.mp (List.mem_toFinset.mp hi)).2
        exact absurd (lt_of_bit ‹T < 2^l.length› this) (by omega)
      · exact z)) (fun i hi => ?_) (fun i hi j hj e => ?_) fun x hx => ?_
  · have b := (List.mem_filter.mp (List.mem_toFinset.mp hi)).2
    have lt := lt_of_bit h b
    rw [dite_eq_left lt]
    exact mem_bild.mpr ⟨i, b, by simp [lt]⟩
  · have bi := lt_of_bit h (List.mem_filter.mp (List.mem_toFinset.mp hi)).2
    have bj := lt_of_bit h (List.mem_filter.mp (List.mem_toFinset.mp hj)).2
    rw [dite_eq_left bi, dite_eq_left bj] at e
    exact (List.Nodup.getElem_inj_iff nd).mp e
  · obtain ⟨i, b, e⟩ := mem_bild.mp hx
    have lt := lt_of_bit h b
    refine ⟨i, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), b⟩), ?_⟩
    rw [dite_eq_left lt]
    simpa [lt] using e

theorem pkL_nodup : pkL.Nodup := by decide +kernel

theorem mem_pkL {p : ℕ × ℕ} (h : p ∈ pkL) : p.1 < p.2 ∧ p.2 < 10 := by
  revert p; decide +kernel

/-- Pairs named by the bits of `m` below `T` are pairs of `bild l T`. -/
theorem zaehlt_le (nd : l.Nodup) {T m : ℕ} (h : T < 2^l.length) {P : Finset (Fin n) → Prop}
    [DecidablePred P]
    (hm : ∀ i j x y, i < j → m.testBit (pk i j) = true → l[i]? = some x → l[j]? = some y →
      P {x, y}) : zaehlt m T ≤ ((powersetCard 2 (bild l T)).filter P).card := by
  unfold zaehlt
  rw [← List.toFinset_card_of_nodup (pkL_nodup.filter _)]
  have key : ∀ p ∈ (pkL.filter fun p => T.testBit p.1 && T.testBit p.2 &&
      m.testBit (pk p.1 p.2)).toFinset, p.1 < p.2 ∧ T.testBit p.1 = true ∧ T.testBit p.2 = true ∧
      m.testBit (pk p.1 p.2) = true ∧ ∃ x y, l[p.1]? = some x ∧ l[p.2]? = some y := by
    intro p hp
    obtain ⟨a, b⟩ := List.mem_filter.mp (List.mem_toFinset.mp hp)
    simp only [Bool.and_eq_true] at b
    have l1 := lt_of_bit h b.1.1
    have l2 := lt_of_bit h b.1.2
    exact ⟨(mem_pkL a).1, b.1.1, b.1.2, b.2, _, _, List.getElem?_eq_getElem l1,
      List.getElem?_eq_getElem l2⟩
  rcases isEmpty_or_nonempty (Fin n) with em | em
  · refine le_trans (le_of_eq (card_eq_zero.mpr (eq_empty_of_forall_notMem fun p hp => ?_)))
      (Nat.zero_le _)
    obtain ⟨_, _, _, _, x, _⟩ := key p hp
    exact em.elim x
  choose! a b c d x y hx hy using key
  refine card_le_card_of_injOn (fun p => {x p, y p}) (fun p hp => ?_) (fun p hp q hq e => ?_)
  · refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, card_pair ?_⟩, hm _ _ _ _ (a p hp) (d p hp)
      (hx p hp) (hy p hp)⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact mem_bild.mpr ⟨_, b p hp, hx p hp⟩
      · rw [mem_singleton.mp hz]; exact mem_bild.mpr ⟨_, c p hp, hy p hp⟩
    · intro e
      have := get_inj nd (hx p hp) (e ▸ hy p hp)
      have := a p hp
      omega
  · have e : ({x p, y p} : Finset (Fin n)) = {x q, y q} := e
    have m1 : x p ∈ ({x q, y q} : Finset (Fin n)) := e ▸ mem_insert_self _ _
    have m2 : y p ∈ ({x q, y q} : Finset (Fin n)) := e ▸ mem_insert_of_mem (mem_singleton_self _)
    have hp' := a p hp
    have hq' := a q hq
    have xp := hx p hp
    have yp := hy p hp
    simp only [mem_insert, mem_singleton] at m1 m2
    rcases m1 with m1 | m1 <;> rcases m2 with m2 | m2 <;> rw [m1] at xp <;> rw [m2] at yp
    · have := get_inj nd xp yp; omega
    · exact Prod.ext (get_inj nd xp (hx q hq)) (get_inj nd yp (hy q hq))
    · have := get_inj nd xp (hy q hq); have := get_inj nd yp (hx q hq); omega
    · have := get_inj nd xp yp; omega

theorem bit_oder {m i j a b : ℕ} (jb : j < 10) (hb : b < 10)
    (h : (m ||| 2^pk i j).testBit (pk a b) = true) :
    m.testBit (pk a b) = true ∨ a = i ∧ b = j := by
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
  rcases h with h | h
  · exact .inl h
  · unfold pk at h; exact .inr (by omega)

/-- **Soundness of the certificates.** -/
theorem lokal (L : Lok f t) (nd : l.Nodup) (le : l.length ≤ 10) (w : Bw) :
    ∀ J N : ℕ,
    (∀ i j x y, i < j → J.testBit (pk i j) = true → l[i]? = some x → l[j]? = some y → Adj f t x y) →
    (∀ i j x y, i < j → N.testBit (pk i j) = true → l[i]? = some x → l[j]? = some y →
      ¬ Adj f t x y) → pruefe l.length w J N = true → False := by
  induction w with
  | f T =>
    intro J N hJ _ h
    simp only [pruefe, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨lt, five⟩, six⟩ := h
    have a := zaehlt_le nd lt (P := fun Q => f Q = some t) (m := J)
      fun i j x y ij b hx hy => (hJ i j x y ij b hx hy).2
    have b := L.fuenf (bild l T) (by rw [card_bild nd le lt]; exact five)
    unfold Neuner.anz at b
    omega
  | s s =>
    intro J N hJ hN h
    simp only [pruefe, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨six, sn⟩, all⟩, nine⟩ := h
    have inj : ∀ a ∈ s, ∀ b ∈ s, bild l a = bild l b → a = b := by
      intro a ha b hb e
      have la := (all a ha).1.1.1
      have lb := (all b hb).1.1.1
      refine Nat.eq_of_testBit_eq fun i => Bool.eq_iff_iff.mpr ?_
      constructor
      · intro bi
        have lt := lt_of_bit la bi
        have : l[i] ∈ bild l b := e ▸ mem_bild.mpr ⟨i, bi, by simp [lt]⟩
        obtain ⟨j, bj, hj⟩ := mem_bild.mp this
        rwa [get_inj nd (i := i) (j := j) (by simp [lt]) hj]
      · intro bi
        have lt := lt_of_bit lb bi
        have : l[i] ∈ bild l a := e ▸ mem_bild.mpr ⟨i, bi, by simp [lt]⟩
        obtain ⟨j, bj, hj⟩ := mem_bild.mp this
        rwa [get_inj nd (i := i) (j := j) (by simp [lt]) hj]
    have orlt : ∀ r : List ℕ, (∀ T ∈ r, T < 2^l.length) → r.foldr (· ||| ·) 0 < 2^l.length := by
      intro r hr
      induction r with
      | nil => simp
      | cons a r ih => exact Nat.or_lt_two_pow (hr a (by simp)) (ih fun T hT => hr T (by simp [hT]))
    have orbit : ∀ (r : List ℕ) T, T ∈ r → ∀ i, T.testBit i = true →
        (r.foldr (· ||| ·) 0).testBit i = true := by
      intro r T hT i b
      induction r with
      | nil => cases hT
      | cons a r ih =>
        rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true]
        rcases List.mem_cons.mp hT with rfl | hT
        · exact .inl b
        · exact .inr (ih hT)
    refine L.sechs (s.toFinset.image (bild l)) ?_ ?_ ?_
    · rw [card_image_of_injOn fun a ha b hb => inj a (by simpa using ha) b (by simpa using hb),
        List.toFinset_card_of_nodup sn, six]
    · rw [← card_bild nd le (orlt s fun T hT => (all T hT).1.1.1)] at nine
      refine le_trans (card_le_card fun x hx => ?_) nine
      obtain ⟨T, hT, xT⟩ := mem_biUnion.mp hx
      obtain ⟨T', hT', rfl⟩ := mem_image.mp hT
      obtain ⟨i, b, e⟩ := mem_bild.mp xT
      exact mem_bild.mpr ⟨i, orbit s T' (List.mem_toFinset.mp hT') i b, e⟩
    · intro T hT
      obtain ⟨T, hT', rfl⟩ := mem_image.mp hT
      obtain ⟨⟨⟨lt, c6⟩, j6⟩, n9⟩ := all T (List.mem_toFinset.mp hT')
      have a := zaehlt_le nd lt (P := fun Q => f Q = some t) (m := J)
        fun i j x y ij b hx hy => (hJ i j x y ij b hx hy).2
      have b := zaehlt_le nd lt (P := fun Q => ¬ f Q = some t) (m := N)
        fun i j x y ij b hx hy => fun h => hN i j x y ij b hx hy ⟨fun e => by
          have := get_inj nd hx (e ▸ hy); omega, h⟩
      have c := card_filter_add_card_filter_not (s := powersetCard 2 (bild l T))
        (fun Q => f Q = some t)
      have cb := card_bild nd le lt
      rw [card_powersetCard, cb, c6] at c
      have : Nat.choose 6 2 = 15 := rfl
      refine ⟨by rw [cb, c6], ?_⟩
      unfold Neuner.anz
      omega
  | z i j a b ia ib =>
    intro J N hJ hN h
    simp only [pruefe, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨ij, jk⟩, ha⟩, hb⟩ := h
    have hx : l[i]? = some (l[i]'(by omega)) := List.getElem?_eq_getElem _
    have hy : l[j]? = some (l[j]'jk) := List.getElem?_eq_getElem _
    by_cases g : Adj f t (l[i]'(by omega)) (l[j]'jk)
    · refine ib _ _ (fun a b x y ab h xa yb => ?_) hN hb
      have bl := (List.getElem?_eq_some_iff.mp yb).1
      rcases bit_oder (by omega) (by omega) h with h | ⟨rfl, rfl⟩
      · exact hJ a b x y ab h xa yb
      · rw [xa] at hx; rw [yb] at hy
        rwa [← Option.some.inj hx, ← Option.some.inj hy] at g
    · refine ia _ _ hJ (fun a b x y ab h xa yb => ?_) ha
      have bl := (List.getElem?_eq_some_iff.mp yb).1
      rcases bit_oder (by omega) (by omega) h with h | ⟨rfl, rfl⟩
      · exact hN a b x y ab h xa yb
      · rw [xa] at hx; rw [yb] at hy
        rwa [← Option.some.inj hx, ← Option.some.inj hy] at g

/-- The mask of a list of pairs. -/
def maske (r : List (ℕ × ℕ)) : ℕ := r.foldr (fun p m => m ||| 2^pk p.1 p.2) 0

/-- The form in which the certificates are used: `r` lists edges between the points of `l`. -/
theorem lokal' (L : Lok f t) (nd : l.Nodup) (le : l.length ≤ 10) {r : List (ℕ × ℕ)}
    (hr : ∀ p ∈ r, p.2 < 10 ∧ ∀ x y, l[p.1]? = some x → l[p.2]? = some y → Adj f t x y) (w : Bw)
    (h : pruefe l.length w (maske r) 0 = true) : False := by
  refine lokal L nd le w (maske r) 0 (fun i j x y ij b hx hy => ?_) (fun i j x y ij b => by
    simp at b) h
  have jl := (List.getElem?_eq_some_iff.mp hy).1
  clear h
  induction r with
  | nil => simp [maske] at b
  | cons p r ih =>
    rcases bit_oder (hr p (by simp)).1 (by omega) b with b | ⟨rfl, rfl⟩
    · exact ih (fun q hq => hr q (by simp [hq])) b
    · exact (hr p (by simp)).2 x y hx hy

def zertK1 : Bw :=
  .z 1 3 (.z 2 3 (.z 0 4 (.z 0 5 (.z 0 6 (.z 0 7 (.z 1 4 (.z 1 5 (.z 1 7 (.z 2 4 (.z 2 5 (.z 2 6 
(.z 3 6 (.z 3 7 (.z 6 7 (.z 4 5 (.z 4 6 (.z 4 7 (.z 5 6 (.z 5 7 (.s [63, 95, 159, 111, 175, 207]) 
(.s [63, 95, 159, 111, 207, 231])) (.z 5 7 (.s [63, 95, 159, 175, 207, 231]) (.s [63, 95, 159, 
207, 123, 235]))) (.z 5 7 (.s [63, 95, 175, 207, 215, 189]) (.s [63, 95, 207, 183, 215, 187]))) 
(.z 4 7 (.z 5 6 (.s [63, 159, 111, 207, 215, 123]) (.s [63, 159, 207, 119, 215, 125])) (.z 5 6 
(.s [63, 111, 207, 123, 219, 221]) (.s [63, 207, 119, 219, 125, 221])))) (.z 4 6 (.z 4 7 (.z 5 6 
(.z 5 7 (.s [95, 159, 111, 175, 207, 123]) (.s [95, 159, 111, 207, 183, 231])) (.s [95, 159, 207, 
119, 125, 126])) (.z 5 7 (.s [95, 175, 207, 183, 215, 187]) (.f 185))) (.z 5 6 (.z 4 7 (.s [159, 
111, 207, 119, 215, 125]) (.s [111, 207, 119, 219, 125, 221])) (.f 121)))) (.f 199)) (.f 143)) 
(.f 79)) (.f 79)) (.f 47)) (.f 31)) (.f 143)) (.f 47)) (.f 31)) (.f 143)) (.f 79)) (.f 47)) (.f 
31)) (.f 31)) (.f 31)

def zertK2 : Bw :=
  .z 0 2 (.z 1 3 (.z 0 5 (.z 0 6 (.z 0 7 (.z 1 4 (.z 1 6 (.z 1 7 (.z 2 4 (.z 2 5 (.z 2 7 (.z 3 4 
(.z 3 5 (.z 3 6 (.z 4 5 (.z 4 6 (.z 4 7 (.z 5 6 (.z 5 7 (.z 6 7 (.s [63, 95, 159, 111, 175, 207]) 
(.s [63, 95, 159, 111, 175, 221])) (.z 6 7 (.s [63, 95, 159, 111, 207, 187]) (.s [63, 95, 159, 
111, 231, 187]))) (.z 5 7 (.z 6 7 (.s [63, 95, 159, 175, 207, 119]) (.s [63, 95, 159, 175, 119, 
231])) (.z 6 7 (.s [63, 95, 159, 207, 119, 231]) (.f 230)))) (.z 5 7 (.z 6 7 (.s [63, 95, 175, 
207, 187, 221]) (.s [63, 95, 175, 215, 187, 219])) (.z 6 7 (.s [63, 95, 207, 183, 189, 221]) (.s 
[63, 95, 183, 215, 219, 189])))) (.z 4 7 (.z 5 6 (.z 6 7 (.s [63, 159, 111, 207, 119, 221]) (.s 
[63, 159, 111, 119, 215, 219])) (.z 6 7 (.s [63, 159, 207, 123, 125, 221]) (.s [63, 159, 215, 
123, 219, 125]))) (.z 6 7 (.z 5 6 (.s [63, 111, 207, 119, 215, 219]) (.s [63, 207, 215, 123, 219, 
125])) (.f 217)))) (.z 4 6 (.z 4 7 (.z 5 6 (.z 5 7 (.s [95, 159, 111, 175, 119, 187]) (.s [95, 
159, 111, 119, 183, 189])) (.z 5 7 (.s [95, 159, 175, 123, 187, 125]) (.s [95, 159, 183, 123, 
125, 189]))) (.z 5 7 (.z 5 6 (.s [95, 111, 175, 119, 183, 189]) (.s [95, 175, 183, 123, 125, 
189])) (.f 179))) (.z 5 6 (.z 4 7 (.z 5 7 (.s [159, 111, 175, 123, 187, 125]) (.s [159, 111, 183, 
123, 125, 189])) (.z 5 7 (.s [111, 175, 183, 123, 125, 189]) (.f 179))) (.f 115)))) (.f 79)) (.f 
47)) (.f 31)) (.f 143)) (.f 47)) (.f 31)) (.f 143)) (.f 79)) (.f 31)) (.f 143)) (.f 79)) (.f 47)) 
(.f 31)) (.f 31)

def zertK3 : Bw :=
  .z 0 2 (.z 0 3 (.z 1 3 (.z 2 4 (.z 1 4 (.z 2 5 (.z 0 7 (.z 1 7 (.z 1 5 (.z 3 7 (.z 3 5 (.z 4 5 
(.z 4 7 (.z 2 6 (.z 0 6 (.z 2 8 (.z 0 8 (.z 1 8 (.z 3 6 (.z 4 8 (.s [63, 159, 287, 175, 183, 
189]) (.z 5 8 (.s [63, 159, 175, 183, 315, 189]) (.f 313))) (.z 6 7 (.s [63, 159, 175, 207, 183, 
189]) (.f 206))) (.z 7 8 (.s [63, 159, 175, 399, 183, 189]) (.f 398))) (.z 1 8 (.z 5 8 (.s [63, 
159, 175, 303, 183, 189]) (.f 313)) (.f 271))) (.z 1 8 (.z 7 8 (.z 0 8 (.s [63, 159, 175, 399, 
183, 189]) (.f 271)) (.f 398)) (.f 271))) (.z 3 6 (.z 4 6 (.z 5 6 (.s [63, 159, 111, 175, 119, 
183]) (.f 103)) (.f 87)) (.f 79))) (.z 3 6 (.z 2 8 (.z 0 6 (.z 6 7 (.s [63, 159, 175, 207, 183, 
189]) (.f 199)) (.f 79)) (.f 334)) (.f 79))) (.z 4 8 (.z 2 8 (.z 7 8 (.z 2 6 (.z 4 6 (.z 0 6 (.z 
6 7 (.z 0 8 (.s [63, 175, 215, 187, 413, 190]) (.z 1 8 (.s [63, 175, 399, 215, 407, 187]) (.f 
271))) (.z 3 6 (.s [63, 95, 175, 207, 187, 219]) (.f 206))) (.z 3 6 (.z 6 7 (.s [63, 175, 207, 
187, 219, 221]) (.f 199)) (.f 79))) (.z 3 6 (.z 0 6 (.z 6 7 (.s [63, 175, 187, 219, 221, 190]) 
(.f 211)) (.f 87)) (.f 91))) (.z 3 6 (.z 6 7 (.z 4 6 (.z 0 6 (.s [63, 175, 207, 187, 221, 190]) 
(.f 79)) (.f 87)) (.f 199)) (.f 79))) (.f 412)) (.f 412)) (.f 412))) (.z 4 7 (.z 0 6 (.z 4 8 (.z 
0 8 (.z 4 6 (.z 5 6 (.z 5 8 (.z 2 6 (.z 2 8 (.s [159, 175, 119, 187, 317, 190]) (.z 1 8 (.s [159, 
175, 303, 119, 311, 187]) (.f 271))) (.z 3 6 (.s [159, 111, 175, 123, 187, 125]) (.f 79))) (.f 
313)) (.f 115)) (.f 115)) (.f 313)) (.f 313)) (.f 115)) (.f 179))) (.z 4 5 (.z 5 8 (.z 2 8 (.z 0 
8 (.z 4 7 (.z 4 8 (.z 7 8 (.s [159, 183, 187, 317, 429, 441]) (.f 428)) (.f 313)) (.f 185)) (.f 
313)) (.f 428)) (.f 313)) (.f 59))) (.z 3 5 (.z 4 7 (.z 2 8 (.z 7 8 (.z 2 6 (.z 3 6 (.z 4 5 (.z 6 
7 (.z 1 8 (.z 4 8 (.z 5 8 (.s [63, 183, 187, 190, 414, 430]) (.f 428)) (.f 412)) (.f 398)) (.f 
206)) (.f 185)) (.f 206)) (.f 206)) (.f 398)) (.f 398)) (.f 157)) (.f 173))) (.f 167)) (.f 167)) 
(.f 167)) (.f 167)) (.f 31)) (.f 31)) (.f 31)) (.f 31)) (.f 31)

def zertK4 : Bw :=
  .z 0 5 (.z 0 6 (.z 1 2 (.z 1 3 (.z 0 7 (.z 0 8 (.z 1 7 (.z 1 8 (.z 2 5 (.z 3 6 (.z 2 3 (.z 1 4 
(.z 2 6 (.z 3 5 (.z 5 6 (.z 2 8 (.z 3 7 (.z 2 4 (.z 3 4 (.z 5 8 (.z 6 7 (.z 4 5 (.z 4 6 (.z 4 7 
(.z 4 8 (.s [175, 335, 183, 231, 347, 363]) (.s [287, 175, 335, 183, 343, 231])) (.s [159, 175, 
335, 215, 231, 187])) (.s [95, 175, 335, 119, 231, 123])) (.z 4 6 (.s [63, 175, 335, 119, 231, 
123]) (.f 115))) (.z 7 8 (.s [175, 207, 335, 455, 235, 363]) (.f 482))) (.z 7 8 (.s [175, 303, 
335, 359, 423, 427]) (.f 482))) (.z 4 5 (.z 4 7 (.s [63, 159, 175, 335, 183, 187]) (.f 157)) (.f 
59))) (.z 3 4 (.z 4 6 (.z 4 8 (.s [95, 287, 175, 335, 343, 347]) (.f 285)) (.f 87)) (.f 31))) (.z 
7 8 (.z 3 4 (.z 4 7 (.z 2 4 (.z 6 7 (.s [159, 207, 335, 399, 231, 235]) (.s [159, 335, 399, 455, 
237, 238])) (.f 157)) (.f 157)) (.f 157)) (.f 397))) (.z 7 8 (.z 2 4 (.z 3 7 (.z 4 8 (.z 3 4 (.z 
5 8 (.s [287, 175, 303, 399, 359, 423]) (.s [287, 175, 399, 427, 365, 366])) (.f 285)) (.f 285)) 
(.f 397)) (.f 285)) (.f 397))) (.z 5 8 (.z 6 7 (.z 4 5 (.z 4 6 (.z 7 8 (.z 2 8 (.z 3 7 (.s [111, 
175, 335, 359, 235, 483]) (.s [111, 207, 335, 399, 359, 427])) (.s [111, 303, 423, 455, 483, 
365])) (.f 482)) (.f 115)) (.f 115)) (.f 227)) (.f 355))) (.z 3 7 (.z 3 4 (.z 5 6 (.z 5 8 (.z 4 5 
(.z 2 8 (.z 6 7 (.z 7 8 (.s [111, 303, 335, 231, 235, 427]) (.s [111, 303, 335, 399, 231, 423])) 
(.s [111, 303, 207, 335, 237, 238])) (.z 7 8 (.s [111, 399, 359, 423, 427, 365]) (.f 397))) (.f 
59)) (.f 299)) (.f 107)) (.f 59)) (.f 171))) (.z 2 8 (.z 2 4 (.z 5 6 (.z 6 7 (.z 4 6 (.z 3 5 (.z 
3 7 (.z 5 8 (.z 7 8 (.s [111, 175, 207, 359, 455, 363]) (.s [111, 175, 207, 399, 359, 423])) (.s 
[111, 175, 303, 207, 365, 366])) (.z 7 8 (.s [111, 399, 455, 235, 459, 237]) (.f 397))) (.z 3 7 
(.z 5 8 (.s [303, 207, 359, 235, 237, 365]) (.f 299)) (.f 171))) (.f 87)) (.f 199)) (.f 103)) (.f 
87)) (.f 327))) (.z 2 4 (.z 3 4 (.z 4 5 (.z 4 6 (.z 5 6 (.z 2 6 (.z 3 5 (.z 4 7 (.z 4 8 (.z 2 8 
(.s [63, 95, 287, 335, 119, 343]) (.z 7 8 (.s [63, 95, 119, 407, 123, 349]) (.f 397))) (.f 283)) 
(.f 151)) (.f 59)) (.f 87)) (.f 115)) (.f 87)) (.f 55)) (.f 31)) (.f 31))) (.z 2 8 (.z 3 7 (.z 2 
4 (.z 3 4 (.z 2 6 (.z 3 5 (.z 1 4 (.z 7 8 (.z 4 7 (.z 4 8 (.z 5 6 (.z 5 8 (.s [159, 287, 111, 
303, 399, 363]) (.s [159, 287, 111, 399, 359, 423])) (.z 5 8 (.s [159, 287, 303, 399, 359, 413]) 
(.f 355))) (.f 285)) (.f 157)) (.f 397)) (.f 31)) (.f 47)) (.f 79)) (.f 31)) (.f 31)) (.f 143)) 
(.f 271))) (.f 331)) (.f 167)) (.f 331)) (.f 167)) (.f 331)) (.f 167)) (.f 331)) (.f 167)) (.f 
331)) (.f 167)

/-- A triangle whose points have further neighbours. -/
theorem wahrK1 : pruefe 8 zertK1
    (maske [(0,1),(1,2),(0,2),(0,3),(3,4),(3,5),(1,6),(2,7)]) 0 = true := by decide +kernel

/-- A four-cycle with four pendant points. -/
theorem wahrK2 : pruefe 8 zertK2
    (maske [(0,1),(1,2),(2,3),(0,3),(0,4),(1,5),(2,6),(3,7)]) 0 = true := by decide +kernel

/-- A five-cycle with four pendant points and an edge between two of them. -/
theorem wahrK3 : pruefe 9 zertK3
    (maske [(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(1,6),(2,7),(3,8),(5,7)]) 0 = true := by
  decide +kernel

/-- Two five-cycles with a common edge at a point of degree four. -/
theorem wahrK4 : pruefe 9 zertK4
    (maske [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(2,7),(3,8),(5,7),(6,8)]) 0 = true := by
  decide +kernel

end Kern.Dritt
