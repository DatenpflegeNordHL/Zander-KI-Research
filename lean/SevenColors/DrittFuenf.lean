/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.DrittWelt

/-! # At most five pairs of a minority colour on five points -/

open Finset
namespace Kern.Dritt
open Neuner (anz anz_mono)

variable {n : ℕ} {f : Finset (Fin n) → Option (Fin 3)} {t A B C : Fin 3}

theorem card_univ_sdiff (U : Finset (Fin n)) : (univ \ U).card = n - U.card := by
  rw [card_sdiff_of_subset (subset_univ U), card_univ, Fintype.card_fin]

theorem draussen {U : Finset (Fin n)} {x : Fin n} : x ∈ univ \ U ↔ x ∉ U := by simp

/-- **Six points.**  With six `B`-pairs there are at most three `C`-pairs. -/
theorem Welt.sechs_drei (w : Welt f A B C) (hn : 24 ≤ n) {T : Finset (Fin n)} (six : T.card = 6)
    (hb : 6 ≤ anz f T B) : anz f T C ≤ 3 := by
  classical
  by_contra q
  -- three outer points
  have drei {v x y : Fin n} (hv : v ∈ univ \ T) (hx : x ∈ univ \ T) (hy : y ∈ univ \ T) :
      anz f T C + ∑ u ∈ {v, x, y}, (nb f C T u).card + anz f {v, x, y} C ≤ 5 := by
    have dis : Disjoint T {v, x, y} := disjoint_right.mpr fun z hz => by
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> exact draussen.mp ‹_›
    have a := w.nicht_beide (X := T ∪ {v, x, y}) ((card_union_le _ _).trans (by
      have : ({v, x, y} : Finset (Fin n)).card ≤ 3 := card_le_three
      omega)) (hb.trans (anz_mono subset_union_left B))
    rwa [anz_union dis] at a
  have cO := card_univ_sdiff T
  -- without `C`-pairs outside all is clear, otherwise none leads from `T` to the outside
  have hoch : Hoch f C (univ \ T) 8 := by
    intro I hI ind
    by_contra big
    by_cases e : Unab f C (univ \ T)
    · have := w.hoch C _ _ Subset.rfl e
      omega
    · simp only [Unab, not_forall, not_not] at e
      obtain ⟨x, hx, y, hy, xy⟩ := e
      obtain ⟨t, ht⟩ := card_pos.mp (show 0 < T.card by omega)
      have := w.hoch C _ _ Subset.rfl (ind.dazu (v := t) fun z hz a => by
        have k := drei (hI hz) hx hy
        have k1 : 0 < anz f {z, x, y} C := card_pos.mpr ⟨_, mem_paare (by simp) (by simp) xy⟩
        have k2 : 0 < (nb f C T z).card := card_pos.mpr ⟨t, mem_nb.mpr ⟨ht, a.symm⟩⟩
        have k3 := single_le_sum (f := fun u => (nb f C T u).card) (fun _ _ => Nat.zero_le _)
          (mem_insert_self z {x, y})
        omega)
      rw [card_insert_of_notMem fun h => draussen.mp (hI h) ht] at this
      omega
  have := haelfte (f := f) (t := C) 8 (univ \ T) hoch fun V hV ne => ?_
  · omega
  by_contra no
  push Not at no
  obtain ⟨v, hv⟩ := ne
  obtain ⟨x, hx, y, hy, xy⟩ := one_lt_card.mp (no v hv)
  obtain ⟨xV, vx⟩ := mem_nb.mp hx
  obtain ⟨yV, vy⟩ := mem_nb.mp hy
  have a := drei (hV hv) (hV xV) (hV yV)
  have b : 1 < anz f {v, x, y} C := one_lt_card.mpr ⟨_, mem_paare (by simp) (by simp) vx, _,
    mem_paare (by simp) (by simp) vy, fun e => by
      have : x ∈ ({v, y} : Finset (Fin n)) := e ▸ (by simp : x ∈ ({v, x} : Finset (Fin n)))
      simp only [mem_insert, mem_singleton] at this
      rcases this with h | h
      · exact vx.1 h.symm
      · exact xy h⟩
  omega

/-- Step (i): at most two `C`-pairs. -/
theorem Welt.fuenf_zwei (w : Welt f A B C) (hn : 24 ≤ n) {U : Finset (Fin n)} (five : U.card = 5)
    (hb : 6 ≤ anz f U B) : anz f U C ≤ 2 := by
  classical
  by_contra q
  have k (V) (hV : V ⊆ univ \ U) (c : V.card ≤ 4) : anz f V C ≤ 2 := by
    have dis : Disjoint U V := disjoint_right.mpr fun z hz => draussen.mp (hV hz)
    have a := w.nicht_beide (X := U ∪ V) ((card_union_le _ _).trans (by omega))
      (hb.trans (anz_mono subset_union_left B))
    rw [anz_union dis] at a
    omega
  have := haelfte (f := f) (t := C) 9 (univ \ U) (w.hoch C _) fun V hV ne => ?_
  · rw [card_univ_sdiff] at this; omega
  by_contra no
  push Not at no
  obtain ⟨v, hv⟩ := ne
  obtain ⟨x, hx, y, hy, xy⟩ := one_lt_card.mp (no v hv)
  obtain ⟨xV, vx⟩ := mem_nb.mp hx
  obtain ⟨yV, vy⟩ := mem_nb.mp hy
  obtain ⟨z, hz, zv⟩ := exists_mem_ne (no x xV) v
  obtain ⟨zV, xz⟩ := mem_nb.mp hz
  have sub : ({v, x, y, z} : Finset (Fin n)) ⊆ univ \ U := by
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact hV hv
    · exact hV xV
    · exact hV yV
    · exact hV zV
  have := k _ sub card_le_four
  refine absurd (two_lt_card.mpr ⟨{v, x}, mem_paare (by simp) (by simp) vx, {v, y},
    mem_paare (by simp) (by simp) vy, {x, z}, mem_paare (by simp) (by simp) xz, ?_, ?_, ?_⟩)
    (not_lt.mpr this)
  · intro e
    have h : x ∈ ({v, y} : Finset (Fin n)) := e ▸ (by simp)
    simp only [mem_insert, mem_singleton] at h
    exact h.elim (fun h => vx.1 h.symm) xy
  · intro e
    have h : v ∈ ({x, z} : Finset (Fin n)) := e ▸ (by simp)
    simp only [mem_insert, mem_singleton] at h
    exact h.elim vx.1 fun h => zv h.symm
  · intro e
    have h : v ∈ ({x, z} : Finset (Fin n)) := e ▸ (by simp)
    simp only [mem_insert, mem_singleton] at h
    exact h.elim vx.1 fun h => zv h.symm

/-- Outer points that give a `C`-hit together with `U`. -/
def gut (f : Finset (Fin n) → Option (Fin 3)) (A C : Fin 3) (U : Finset (Fin n)) :
    Finset (Fin n) :=
  (univ \ U).filter fun x => 1 ≤ (nb f C U x).card ∨ 6 ≤ anz f U A + (nb f A U x).card

theorem Welt.gut_wenig (w : Welt f A B C) {U : Finset (Fin n)} (five : U.card = 5)
    (hb : 6 ≤ anz f U B) (four : 4 ≤ (gut f A C U).card) : anz f (gut f A C U) C ≤ 1 := by
  classical
  refine wenig four fun V hV cV => ?_
  by_contra q
  have aus {x} (hx : x ∈ V) : x ∉ U := draussen.mp (mem_filter.mp (hV hx)).1
  have hit (x) (hx : x ∈ V) : ∃ h, f h = some C ∧ x ∈ h ∧ h ⊆ insert x U ∧
      (h.card = 2 ∨ h.card = 4 ∨ h.card = 6) := by
    rcases (mem_filter.mp (hV hx)).2 with g | g
    · obtain ⟨u, hu⟩ := card_pos.mp g
      obtain ⟨uU, a⟩ := mem_nb.mp hu
      exact ⟨{x, u}, a.2, mem_insert_self _ _, insert_subset (mem_insert_self _ _)
        (singleton_subset_iff.mpr (mem_insert_of_mem uU)), .inl (card_pair a.1)⟩
    · have c : (insert x U).card = 6 := by rw [card_insert_of_notMem (aus hx), five]
      refine ⟨insert x U, w.sechser c ?_ (hb.trans (anz_mono (subset_insert _ _) B)),
        mem_insert_self _ _, Subset.rfl, .inr (.inr c)⟩
      rw [anz_dazu (aus hx)]; exact g
  choose! h col xh hU ch using hit
  -- `h x` meets `V` in `x` only
  have nur {x y} (hx : x ∈ V) (hy : y ∈ V) (yh : y ∈ h x) : y = x := by
    rcases mem_insert.mp (hU x hx yh) with e | e
    · exact e
    · exact absurd e (aus hy)
  let P := (V.powersetCard 2).filter fun Q => f Q = some C
  have dis : Disjoint P (V.image h) := disjoint_left.mpr fun Q hP hQ => by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hQ
    obtain ⟨sub, two⟩ := mem_powersetCard.mp (mem_filter.mp hP).1
    obtain ⟨y, hy, ne⟩ := exists_mem_ne (by omega : 1 < (h x).card) x
    exact ne (nur hx (sub hy) hy)
  have cF : 6 ≤ (P ∪ V.image h).card := by
    rw [card_union_of_disjoint dis, card_image_of_injOn fun x hx y hy e =>
      nur hy hx (by rw [← show h x = h y from e]; exact xh x hx), cV]
    have : P.card = anz f V C := rfl
    omega
  refine w.neun (X := U ∪ V) ((card_union_le _ _).trans (by omega))
    (hb.trans (anz_mono subset_union_left B)) cF (fun Q hQ => ?_) fun Q hQ Q' hQ' ne sub => ?_
  · rcases mem_union.mp hQ with hQ | hQ
    · obtain ⟨a, b⟩ := mem_filter.mp hQ
      obtain ⟨sub, two⟩ := mem_powersetCard.mp a
      exact ⟨b, sub.trans subset_union_right, .inl two⟩
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hQ
      exact ⟨col x hx, (hU x hx).trans (insert_subset (mem_union_right _ hx) subset_union_left),
        ch x hx⟩
  · rcases mem_union.mp hQ with hQ | hQ <;> rcases mem_union.mp hQ' with hQ' | hQ'
    · have a := (mem_powersetCard.mp (mem_filter.mp hQ).1).2
      have b := (mem_powersetCard.mp (mem_filter.mp hQ').1).2
      exact ne (eq_of_subset_of_card_le sub (by omega))
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hQ'
      obtain ⟨s, two⟩ := mem_powersetCard.mp (mem_filter.mp hQ).1
      obtain ⟨y, hy, ne⟩ := exists_mem_ne (by omega : 1 < Q.card) x
      exact ne (nur hx (s hy) (sub hy))
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hQ
      obtain ⟨s, two⟩ := mem_powersetCard.mp (mem_filter.mp hQ').1
      have e : h x = {x} := eq_singleton_iff_unique_mem.mpr ⟨xh x hx, fun y hy =>
        nur hx (s (sub hy)) hy⟩
      have := ch x hx
      rw [e, card_singleton] at this
      omega
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hQ
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hQ'
      exact ne (by rw [nur hy hx (sub (xh x hx))])

/-- What the other outer points look like. -/
theorem Welt.schlecht (w : Welt f A B C) {U : Finset (Fin n)} (five : U.card = 5) {x : Fin n}
    (hx : x ∈ (univ \ U) \ gut f A C U) : nb f C U x = ∅ ∧ anz f U A ≤ (nb f B U x).card := by
  obtain ⟨xU, g⟩ := mem_sdiff.mp hx
  have g : ¬ (1 ≤ (nb f C U x).card ∨ 6 ≤ anz f U A + (nb f A U x).card) := fun h =>
    g (mem_filter.mpr ⟨xU, h⟩)
  push Not at g
  have a := w.grade (draussen.mp xU)
  have b : (nb f C U x).card = 0 := by omega
  exact ⟨card_eq_zero.mp b, by omega⟩

/-- Nine outer points without `B`-pair, each with one `B`-neighbour in `U`: six hits of size six. -/
theorem Welt.fuenf_tausch (w : Welt f A B C) {U : Finset (Fin n)} (five : U.card = 5)
    (hb : 7 ≤ anz f U B) {p q : Fin n} (hp : p ∈ U) (hq : q ∈ U) (pq : Adj f A p q)
    {L : Finset (Fin n)} (nine : L.card = 9) (LU : ∀ x ∈ L, x ∉ U) (ind : Unab f B L)
    (eins : ∀ x ∈ L, (nb f B U x).card ≤ 1) (nC : ∀ x ∈ L, nb f C U x = ∅) : False := by
  classical
  have nach (u) (hu : u ∈ U) : ∃ x ∈ L, Adj f B u x := by
    by_contra no
    push Not at no
    have := w.hoch B _ _ Subset.rfl (ind.dazu no)
    rw [card_insert_of_notMem fun h => LU u h hu] at this
    omega
  choose! x xL ux using nach
  have inj : Set.InjOn x U := fun u hu v hv e => card_le_one.mp (eins (x u) (xL u hu)) u
    (mem_nb.mpr ⟨hu, (ux u hu).symm⟩) v (mem_nb.mpr ⟨hv, e ▸ (ux v hv).symm⟩)
  obtain ⟨U0, h0, c0⟩ := exists_subset_card_eq (show 4 ≤ U.card by omega)
  let W := U0.image x
  have cW : W.card = 4 := by rw [card_image_of_injOn (inj.mono h0), c0]
  have WL : W ⊆ L := image_subset_iff.mpr fun u hu => xL u (h0 hu)
  have UW : Disjoint U W := disjoint_right.mpr fun y hy => LU y (WL hy)
  have hit (u) (hu : u ∈ ({p, q} : Finset (Fin n))) (Q) (hQ : Q ∈ (W.erase (x u)).powersetCard 2) :
      u ∈ U ∧ Q ⊆ W ∧ Q.card = 2 ∧ (U.erase u ∪ Q).card = 6 ∧ f (U.erase u ∪ Q) = some C := by
    obtain ⟨sQ, two⟩ := mem_powersetCard.mp hQ
    have QW : Q ⊆ W := sQ.trans (erase_subset _ _)
    obtain ⟨uU, o, oU, uo⟩ : u ∈ U ∧ ∃ o ∈ U, Adj f A u o := by
      rcases mem_insert.mp hu with rfl | hu
      · exact ⟨hp, q, hq, pq⟩
      · rw [mem_singleton.mp hu]; exact ⟨hq, p, hp, pq.symm⟩
    have dis : Disjoint (U.erase u) Q :=
      disjoint_of_subset_left (erase_subset _ _) (disjoint_of_subset_right QW UW)
    have four : (U.erase u).card = 4 := by rw [card_erase_of_mem uU, five]
    have six : (U.erase u ∪ Q).card = 6 := by rw [card_union_of_disjoint dis, four, two]
    -- losing `u`
    have a1 := w.grade (notMem_erase u U)
    have a2 : 0 < (nb f A (U.erase u) u).card :=
      card_pos.mpr ⟨o, mem_nb.mpr ⟨mem_erase.mpr ⟨uo.ne.symm, oU⟩, uo⟩⟩
    have a3 := anz_dazu (f := f) (t := B) (notMem_erase u U)
    rw [insert_erase uU] at a3
    -- gaining the two others
    have b1 := card_nsmul_le_sum Q (fun y => (nb f B (U.erase u) y).card) 1 fun y hy => by
      obtain ⟨yx, hy⟩ := mem_erase.mp (sQ hy)
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
      exact card_pos.mpr ⟨v, mem_nb.mpr ⟨mem_erase.mpr ⟨fun e => yx (e ▸ rfl), h0 hv⟩,
        (ux v (h0 hv)).symm⟩⟩
    have b2 := card_nsmul_le_sum Q (fun y => (nb f A (U.erase u) y).card) 3 fun y hy => by
      have yL := WL (QW hy)
      have c1 := w.grade (X := U.erase u) (x := y) fun h => LU y yL (mem_of_mem_erase h)
      have c2 := card_le_card (nb_mono (f := f) (t := B) (erase_subset u U) y)
      have c3 := card_le_card (nb_mono (f := f) (t := C) (erase_subset u U) y)
      rw [nC y yL, card_empty] at c3
      have := eins y yL
      omega
    rw [two, smul_eq_mul] at b1 b2
    have d1 := anz_union (f := f) (t := A) dis
    have d2 := anz_union (f := f) (t := B) dis
    exact ⟨uU, QW, two, six, w.sechser six (by omega) (by omega)⟩
  let P := ({p, q} : Finset (Fin n)).sigma fun u => (W.erase (x u)).powersetCard 2
  have cP : 6 ≤ P.card := by
    have k (u) : 3 ≤ ((W.erase (x u)).powersetCard 2).card := by
      rw [card_powersetCard]
      exact Nat.choose_le_choose 2 (show 3 ≤ (W.erase (x u)).card by
        have := pred_card_le_card_erase (s := W) (a := x u); omega)
    rw [card_sigma, sum_pair pq.ne]
    exact Nat.add_le_add (k p) (k q)
  refine w.neun (X := U ∪ W) ((card_union_le _ _).trans (by omega))
    ((show 6 ≤ anz f U B by omega).trans (anz_mono subset_union_left B))
    (F := P.image fun p => U.erase p.1 ∪ p.2) ?_ (fun T hT => ?_) fun T hT T' hT' ne sub => ?_
  · rw [card_image_of_injOn]
    · exact cP
    · rintro ⟨u, Q⟩ hp ⟨v, Q'⟩ hq e
      obtain ⟨hu, hQ⟩ := mem_sigma.mp hp
      obtain ⟨hv, hQ'⟩ := mem_sigma.mp hq
      have e : U.erase u ∪ Q = U.erase v ∪ Q' := e
      obtain ⟨uU, sQ, two, -⟩ := hit u hu Q hQ
      obtain ⟨-, sQ', two', -⟩ := hit v hv Q' hQ'
      have e1 : u = v := by
        by_contra uv
        have : u ∈ U.erase u ∪ Q := e ▸ mem_union_left _ (mem_erase.mpr ⟨uv, uU⟩)
        rcases mem_union.mp this with h | h
        · exact notMem_erase _ _ h
        · exact disjoint_left.mp UW uU (sQ h)
      have e2 : Q ⊆ Q' := fun x hx => by
        have : x ∈ U.erase v ∪ Q' := e ▸ mem_union_right _ hx
        rcases mem_union.mp this with h | h
        · exact absurd (sQ hx) (disjoint_left.mp UW (mem_of_mem_erase h))
        · exact h
      obtain rfl := eq_of_subset_of_card_le e2 (by rw [two, two'])
      subst e1; rfl
  · obtain ⟨p, hp, rfl⟩ := mem_image.mp hT
    obtain ⟨hu, hQ⟩ := mem_sigma.mp hp
    obtain ⟨-, a, -, b, c⟩ := hit _ hu _ hQ
    exact ⟨c, union_subset_union (erase_subset _ _) a, .inr (.inr b)⟩
  · obtain ⟨p, hp, rfl⟩ := mem_image.mp hT
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hT'
    obtain ⟨hu, hQ⟩ := mem_sigma.mp hp
    obtain ⟨hv, hQ'⟩ := mem_sigma.mp hq
    exact ne (eq_of_subset_of_card_le sub (by
      rw [(hit _ hu _ hQ).2.2.2.1, (hit _ hv _ hQ').2.2.2.1]))

/-- Step (ii): no `A`-pair. -/
theorem Welt.fuenf_null (w : Welt f A B C) (hn : 24 ≤ n) {U : Finset (Fin n)} (five : U.card = 5)
    (hb : 6 ≤ anz f U B) : anz f U A = 0 := by
  classical
  by_contra pos
  have c2 := w.fuenf_zwei (by omega) five hb
  have su := w.summe U
  rw [five, show Nat.choose 5 2 = 10 from rfl] at su
  let G := gut f A C U
  let L := (univ \ U) \ G
  have cO : (univ \ U).card = n - 5 := by rw [card_univ_sdiff, five]
  have GO : G ⊆ univ \ U := filter_subset _ _
  have cL : L.card + G.card = n - 5 := by rw [← cO]; exact card_sdiff_add_card_eq_card GO
  have G1 : 4 ≤ G.card → anz f G C ≤ 1 := w.gut_wenig five hb
  have G10 : G.card ≤ 10 := by
    by_contra q
    exact q (w.elf (G1 (by omega)))
  have vier' (V) (hV : V ⊆ L) (cV : V.card = 4) :
      anz f U B + ∑ v ∈ V, (nb f B U v).card + anz f V B ≤ 12 := by
    have dis : Disjoint U V := disjoint_right.mpr fun z hz =>
      draussen.mp (mem_sdiff.mp (hV hz)).1
    have a := w.zwoelf (X := U ∪ V) ((card_union_le _ _).trans (by omega))
    rwa [anz_union dis] at a
  have vier (V) (hV : V ⊆ L) (cV : V.card = 4) :
      anz f U B + 4 * anz f U A + anz f V B ≤ 12 := by
    have a := vier' V hV cV
    have b := card_nsmul_le_sum V (fun v => (nb f B U v).card) (anz f U A) fun v hv =>
      (w.schlecht five (hV hv)).2
    rw [cV, smul_eq_mul] at b
    omega
  have grad (V) (hV : V ⊆ L) (cV : V.card = 4) (x) (hx : x ∈ V) :
      anz f U B + (nb f B U x).card + anz f V B ≤ 9 := by
    have a := vier' V hV cV
    have b := card_nsmul_le_sum (V.erase x) (fun v => (nb f B U v).card) 1 fun v hv =>
      le_trans (by omega) (w.schlecht five (hV (mem_of_mem_erase hv))).2
    rw [card_erase_of_mem hx, cV, smul_eq_mul] at b
    have := add_sum_erase V (fun v => (nb f B U v).card) hx
    omega
  have L1 : anz f L B ≤ 1 := wenig (by omega) fun V hV cV => by have := vier V hV cV; omega
  have L10 := w.elf L1
  obtain ⟨V, hV, cV⟩ := exists_subset_card_eq (show 4 ≤ L.card by omega)
  have v0 := vier V hV cV
  -- nine points of `L` without `B`-pair are too many
  have schluss (L' : Finset (Fin n)) (LL : L' ⊆ L) (c : L'.card = 9) (ind : Unab f B L')
      (eins : ∀ x ∈ L', (nb f B U x).card ≤ 1) : False := by
    obtain ⟨Q, hQ⟩ := card_pos.mp (Nat.pos_of_ne_zero pos)
    obtain ⟨hQ, cQ⟩ := mem_filter.mp hQ
    obtain ⟨sQ, tQ⟩ := mem_powersetCard.mp hQ
    obtain ⟨p, q, pq, rfl⟩ := card_eq_two.mp tQ
    exact w.fuenf_tausch five (by omega) (sQ (by simp)) (sQ (by simp)) ⟨pq, cQ⟩ c
      (fun x hx => draussen.mp (mem_sdiff.mp (LL hx)).1) ind eins
      fun x hx => (w.schlecht five (LL hx)).1
  -- one `C`-pair in `U` makes `L` free of `B`
  have c2 : anz f U C = 2 := by
    by_contra ne
    have : anz f L B = 0 := by
      by_contra q
      obtain ⟨Q, hQ⟩ := card_pos.mp (Nat.pos_of_ne_zero q)
      obtain ⟨hQ, cQ⟩ := mem_filter.mp hQ
      obtain ⟨sQ, tQ⟩ := mem_powersetCard.mp hQ
      obtain ⟨V, a, b, c⟩ := exists_subsuperset_card_eq sQ (by omega : Q.card ≤ 4) (by omega)
      have := vier V b c
      have : 0 < anz f V B := card_pos.mpr ⟨Q, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨a, tQ⟩, cQ⟩⟩
      omega
    have ind := unab_of this
    obtain ⟨L', LL, c⟩ := exists_subset_card_eq (show 9 ≤ L.card by omega)
    refine schluss L' LL c (fun x hx y hy => ind x (LL hx) y (LL hy)) fun x hx => ?_
    obtain ⟨V, a, b, c⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr (LL hx))
      (by simp : ({x} : Finset (Fin n)).card ≤ 4) (by omega)
    have := grad V b c x (a (mem_singleton_self x))
    omega
  -- ten points of `L` contain one `B`-pair
  have G9 : 10 ≤ G.card := by
    by_contra klein
    obtain ⟨Q, hQ⟩ : ((L.powersetCard 2).filter fun Q => f Q = some B).Nonempty := by
      by_contra q
      have := w.hoch B L L Subset.rfl (unab_of (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp q)))
      omega
    have hQ0 := hQ
    obtain ⟨hQ, cQ⟩ := mem_filter.mp hQ
    obtain ⟨sQ, tQ⟩ := mem_powersetCard.mp hQ
    obtain ⟨p, q, pq, rfl⟩ := card_eq_two.mp tQ
    have pL : p ∈ L := sQ (by simp)
    refine schluss (L.erase p) (erase_subset _ _) (by rw [card_erase_of_mem pL]; omega) ?_ ?_
    · intro x hx y hy a
      have e := card_le_one.mp L1 _ (mem_paare (mem_of_mem_erase hx) (mem_of_mem_erase hy) a) _ hQ0
      have : p ∈ ({x, y} : Finset (Fin n)) := e ▸ mem_insert_self _ _
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl
      · exact notMem_erase _ _ hx
      · exact notMem_erase _ _ hy
    · intro x hx
      obtain ⟨V, a, b, c⟩ := exists_subsuperset_card_eq
        (insert_subset (mem_of_mem_erase hx) sQ) (card_le_three.trans (by omega : 3 ≤ 4)) (by omega)
      have := grad V b c x (a (mem_insert_self _ _))
      have : 0 < anz f V B := card_pos.mpr ⟨{p, q}, mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨(subset_insert _ _).trans a, tQ⟩, cQ⟩⟩
      omega
  -- every point of `U` has a `C`-neighbour in nine independent points of `G`
  obtain ⟨I, IG, ind, le⟩ := ausduennen (f := f) (t := C) G
  have G1 := G1 (by omega)
  have nach (u) (hu : u ∈ U) : ∃ g ∈ I, Adj f C u g := by
    by_contra no
    push Not at no
    have uI : u ∉ I := fun h => draussen.mp (GO (IG h)) hu
    have := w.hoch C _ _ Subset.rfl (ind.dazu no)
    rw [card_insert_of_notMem uI] at this
    omega
  choose! g gI ug using nach
  have gU (u) (hu : u ∈ U) : g u ∉ U := draussen.mp (GO (IG (gI u hu)))
  obtain ⟨V, hV, cV⟩ := exists_subset_card_eq (show 4 ≤ U.card by omega)
  have a := w.nicht_beide (X := U ∪ V.image g) ((card_union_le _ _).trans (by
    have := card_image_le (s := V) (f := g); omega)) (hb.trans (anz_mono subset_union_left B))
  have dis : Disjoint ((U.powersetCard 2).filter fun Q => f Q = some C)
      (V.image fun u => {u, g u}) := disjoint_left.mpr fun Q hP hQ => by
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hQ
    exact gU u (hV hu) ((mem_powersetCard.mp (mem_filter.mp hP).1).1 (by simp))
  have : ((U.powersetCard 2).filter fun Q => f Q = some C) ∪ (V.image fun u => {u, g u}) ⊆
      ((U ∪ V.image g).powersetCard 2).filter fun Q => f Q = some C := union_subset
    (filter_subset_filter _ (powersetCard_mono subset_union_left)) fun Q hQ => by
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hQ
      exact mem_paare (mem_union_left _ (hV hu))
        (mem_union_right _ (mem_image_of_mem g hu)) (ug u (hV hu))
  have := card_le_card this
  rw [card_union_of_disjoint dis, card_image_of_injOn, cV] at this
  · have : 2 + 4 ≤ anz f (U ∪ V.image g) C := c2 ▸ this
    omega
  · intro u hu v hv e
    have h : u ∈ ({v, g v} : Finset (Fin n)) :=
      (show ({u, g u} : Finset (Fin n)) = {v, g v} from e) ▸ mem_insert_self _ _
    simp only [mem_insert, mem_singleton] at h
    rcases h with h | h
    · exact h
    · exact absurd (hV hu) (h ▸ gU v (hV hv))

/-- Step (iii). -/
theorem Welt.fuenf_genau (w : Welt f A B C) (hn : 24 ≤ n) {U : Finset (Fin n)}
    (five : U.card = 5) : anz f U B ≤ 5 := by
  classical
  by_contra q
  have hb : 6 ≤ anz f U B := by omega
  have a0 := w.fuenf_null hn five hb
  have c2 := w.fuenf_zwei (by omega) five hb
  have su := w.summe U
  rw [five, show Nat.choose 5 2 = 10 from rfl] at su
  have weg (u) (hu : u ∈ U) : (U.erase u).card = 4 ∧ anz f (U.erase u) A = 0 ∧
      anz f (U.erase u) B + anz f (U.erase u) C = 6 := by
    have c : (U.erase u).card = 4 := by rw [card_erase_of_mem hu, five]
    have a := anz_mono (f := f) (erase_subset u U) A
    have b := w.summe (U.erase u)
    rw [c, show Nat.choose 4 2 = 6 from rfl] at b
    exact ⟨c, by omega, by omega⟩
  -- three points whose removal leaves five pairs
  let M := U.filter fun u => 5 ≤ anz f (U.erase u) B
  have M3 : 3 ≤ M.card := by
    by_contra m
    have cN : (U \ M).card + M.card = 5 := by
      rw [← five]; exact card_sdiff_add_card_eq_card (filter_subset _ _)
    have sub : ((U.powersetCard 2).filter fun Q => f Q = some C) ⊆ M.powersetCard 2 := by
      intro Q hQ
      obtain ⟨hQ', col⟩ := mem_filter.mp hQ
      obtain ⟨sQ, tQ⟩ := mem_powersetCard.mp hQ'
      refine mem_powersetCard.mpr ⟨fun u hu => ?_, tQ⟩
      by_contra uM
      have uU := sQ hu
      have : ¬ 5 ≤ anz f (U.erase u) B := fun h => uM (mem_filter.mpr ⟨uU, h⟩)
      have k := weg u uU
      have e := eq_of_subset_of_card_le (filter_subset_filter (fun Q => f Q = some C)
        (powersetCard_mono (n := 2) (erase_subset u U)))
        (show anz f U C ≤ anz f (U.erase u) C by omega)
      rw [← e] at hQ
      exact notMem_erase u U ((mem_powersetCard.mp (mem_filter.mp hQ).1).1 hu)
    have le := card_le_card sub
    rw [card_powersetCard] at le
    have m2 := Nat.choose_le_choose 2 (show M.card ≤ 2 by omega)
    have : anz f U C ≤ 1 := le.trans m2
    have k : M = U := filter_true_of_mem fun u hu => by have := weg u hu; have := anz_mono (f := f) (erase_subset u U) C; omega
    rw [k] at m
    omega
  -- exchanging a point
  have tausch (x) (hx : x ∉ U) (u) (hu : u ∈ U)
      (h : 6 ≤ anz f (U.erase u) B + (nb f B (U.erase u) x).card) : nb f A (U.erase u) x = ∅ := by
    have hx' : x ∉ U.erase u := fun h => hx (mem_of_mem_erase h)
    have a := w.fuenf_null hn (U := insert x (U.erase u))
      (by rw [card_insert_of_notMem hx', (weg u hu).1]) (by rw [anz_dazu hx']; exact h)
    rw [anz_dazu hx'] at a
    exact card_eq_zero.mp (by omega)
  have zwei {x y : Fin n} (hx : x ∉ U) (hy : y ∉ U) (xy : x ≠ y) :
      (nb f B U x).card + (nb f B U y).card ≤ 4 ∧ (nb f C U x).card + (nb f C U y).card ≤ 5 := by
    have dis : Disjoint U {x, y} := disjoint_right.mpr fun z hz => by
      rcases mem_insert.mp hz with rfl | hz
      · exact hx
      · rw [mem_singleton.mp hz]; exact hy
    have le : (U ∪ {x, y}).card ≤ 9 := (card_union_le _ _).trans (by rw [card_pair xy]; omega)
    have a := w.zwoelf le
    have b := w.nicht_beide le (hb.trans (anz_mono subset_union_left B))
    rw [anz_union dis, sum_pair xy] at a b
    omega
  have eins (x) (hx : x ∉ U) (h : (nb f B U x).Nonempty) : nb f A U x = ∅ := by
    obtain ⟨o, ho⟩ := h
    obtain ⟨u, hu, v, hv, uv⟩ := one_lt_card.mp
      (show 1 < (M.erase o).card by have := pred_card_le_card_erase (s := M) (a := o); omega)
    have k (u) (hu : u ∈ M.erase o) : nb f A (U.erase u) x = ∅ := by
      obtain ⟨uo, hu⟩ := mem_erase.mp hu
      obtain ⟨uU, five⟩ := mem_filter.mp hu
      refine tausch x hx u uU (Nat.add_le_add five (card_pos.mpr ⟨o, mem_nb.mpr
        ⟨mem_erase.mpr ⟨Ne.symm uo, (mem_nb.mp ho).1⟩, (mem_nb.mp ho).2⟩⟩))
    refine eq_empty_of_forall_notMem fun z hz => ?_
    obtain ⟨zU, a⟩ := mem_nb.mp hz
    by_cases zu : z = u
    · exact notMem_empty z (k v hv ▸ mem_nb.mpr ⟨mem_erase.mpr ⟨fun e => uv (zu.symm.trans e), zU⟩, a⟩)
    · exact notMem_empty z (k u hu ▸ mem_nb.mpr ⟨mem_erase.mpr ⟨zu, zU⟩, a⟩)
  let Z := (univ \ U).filter fun x => nb f B U x = ∅
  have cZ : n - 6 ≤ Z.card := by
    have a := card_filter_add_card_filter_not (s := univ \ U) fun x => nb f B U x = ∅
    rw [card_univ_sdiff, five] at a
    have : ((univ \ U).filter fun x => ¬ nb f B U x = ∅).card ≤ 1 := by
      refine card_le_one.mpr fun x hx y hy => ?_
      by_contra xy
      obtain ⟨hx, bx⟩ := mem_filter.mp hx
      obtain ⟨hy, by'⟩ := mem_filter.mp hy
      have hx := draussen.mp hx
      have hy := draussen.mp hy
      have a := zwei hx hy xy
      have b := w.grade hx
      have c := w.grade hy
      rw [eins x hx (ne_empty_iff_nonempty.mp bx), card_empty] at b
      rw [eins y hy (ne_empty_iff_nonempty.mp by'), card_empty] at c
      omega
    have e : Z.card = ((univ \ U).filter fun x => nb f B U x = ∅).card := rfl
    omega
  -- no four points without `A` and `B`
  have genau (u) (hu : u ∈ U) : anz f (U.erase u) B ≤ 5 := by
    by_contra q
    obtain ⟨x, hx, y, hy, xy⟩ := one_lt_card.mp (show 1 < Z.card by omega)
    obtain ⟨hx, bx⟩ := mem_filter.mp hx
    obtain ⟨hy, by'⟩ := mem_filter.mp hy
    have hx := draussen.mp hx
    have hy := draussen.mp hy
    have k {x} (hx : x ∉ U) (bx : nb f B U x = ∅) : 4 ≤ (nb f C U x).card := by
      have a := w.grade (X := U.erase u) (x := x) fun h => hx (mem_of_mem_erase h)
      have b := card_le_card (nb_mono (f := f) (t := B) (erase_subset u U) x)
      have c := card_le_card (nb_mono (f := f) (t := C) (erase_subset u U) x)
      rw [tausch x hx u hu (by omega), (weg u hu).1, card_empty] at a
      rw [bx, card_empty] at b
      omega
    have := k hx bx
    have := k hy by'
    have := zwei hx hy xy
    omega
  have := w.elf (t := B) (S := Z) (wenig (by omega) fun V hV cV => ?_)
  · omega
  by_contra q
  let P := (V.powersetCard 2).filter fun Q => f Q = some B
  have P2 : 2 ≤ P.card := by have : P.card = anz f V B := rfl; omega
  have VU : Disjoint U V := disjoint_right.mpr fun x hx =>
    draussen.mp (mem_filter.mp (hV hx)).1
  have PU {Q} (hQ : Q ∈ P) : Q ⊆ V ∧ Q.card = 2 ∧ f Q = some B := by
    obtain ⟨a, b⟩ := mem_filter.mp hQ
    exact ⟨(mem_powersetCard.mp a).1, (mem_powersetCard.mp a).2, b⟩
  have hit (u) (hu : u ∈ M) (Q) (hQ : Q ∈ P) : (U.erase u ∪ Q).card = 6 ∧
      f (U.erase u ∪ Q) = some C := by
    obtain ⟨QV, two, col⟩ := PU hQ
    obtain ⟨uU, five⟩ := mem_filter.mp hu
    have dis : Disjoint (U.erase u) Q :=
      disjoint_of_subset_left (erase_subset _ _) (disjoint_of_subset_right QV VU)
    have k := weg u uU
    have six : (U.erase u ∪ Q).card = 6 := by rw [card_union_of_disjoint dis, k.1, two]
    have b1 : anz f Q B = 1 := by
      unfold Neuner.anz
      rw [← two, powersetCard_self, filter_singleton, ite_eq_left col, card_singleton]
    have b0 : ∑ v ∈ Q, (nb f B (U.erase u) v).card = 0 := sum_eq_zero fun v hv => by
      have := card_le_card (nb_mono (f := f) (t := B) (erase_subset u U) v)
      rw [(mem_filter.mp (hV (QV hv))).2, card_empty] at this
      omega
    have b := anz_union (f := f) (t := B) dis
    have g := genau u uU
    have c := w.sechs_drei hn six (by omega)
    have s := w.summe (U.erase u ∪ Q)
    rw [six, show Nat.choose 6 2 = 15 from rfl] at s
    exact ⟨six, w.sechser six (by omega) (by omega)⟩
  refine w.neun (X := U ∪ V) ((card_union_le _ _).trans (by omega))
    (hb.trans (anz_mono subset_union_left B))
    (F := (M ×ˢ P).image fun p => U.erase p.1 ∪ p.2) ?_ (fun T hT => ?_) fun T hT T' hT' ne sub => ?_
  · rw [card_image_of_injOn, card_product]
    · exact Nat.mul_le_mul M3 P2
    · rintro ⟨u, Q⟩ hp ⟨v, Q'⟩ hq e
      obtain ⟨hu, hQ⟩ := mem_product.mp hp
      obtain ⟨hv, hQ'⟩ := mem_product.mp hq
      have e : U.erase u ∪ Q = U.erase v ∪ Q' := e
      have sQ := (PU hQ).1
      have sQ' := (PU hQ').1
      have uU := (mem_filter.mp hu).1
      have e1 : u = v := by
        by_contra uv
        have : u ∈ U.erase u ∪ Q := e ▸ mem_union_left _ (mem_erase.mpr ⟨uv, uU⟩)
        rcases mem_union.mp this with h | h
        · exact notMem_erase _ _ h
        · exact disjoint_left.mp VU uU (sQ h)
      have e2 : Q ⊆ Q' := fun x hx => by
        have : x ∈ U.erase v ∪ Q' := e ▸ mem_union_right _ hx
        rcases mem_union.mp this with h | h
        · exact absurd (sQ hx) (disjoint_left.mp VU (mem_of_mem_erase h))
        · exact h
      exact Prod.ext e1 (eq_of_subset_of_card_le e2 (by rw [(PU hQ).2.1, (PU hQ').2.1]))
  · obtain ⟨p, hp, rfl⟩ := mem_image.mp hT
    obtain ⟨hu, hQ⟩ := mem_product.mp hp
    have k := hit _ hu _ hQ
    exact ⟨k.2, union_subset_union (erase_subset _ _) (PU hQ).1, .inr (.inr k.1)⟩
  · obtain ⟨p, hp, rfl⟩ := mem_image.mp hT
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hT'
    obtain ⟨hu, hQ⟩ := mem_product.mp hp
    obtain ⟨hv, hQ'⟩ := mem_product.mp hq
    exact ne (eq_of_subset_of_card_le sub (by rw [(hit _ hu _ hQ).1, (hit _ hv _ hQ').1]))

/-- **Five points.**  At most five pairs of a minority colour. -/
theorem Welt.fuenf (w : Welt f A B C) (hn : 24 ≤ n) {X : Finset (Fin n)} (le : X.card ≤ 5) :
    anz f X B ≤ 5 := by
  obtain ⟨U, a, -, b⟩ := exists_subsuperset_card_eq (subset_univ X) le (by
    rw [card_univ, Fintype.card_fin]; omega)
  exact (anz_mono a B).trans (w.fuenf_genau hn b)

/-- The two local facts for the graph part. -/
theorem Welt.lok (w : Welt f A B C) (hn : 24 ≤ n) : Lok f B where
  fuenf _ le := w.fuenf hn le
  sechs F six le all := by
    have k (T) (hT : T ∈ F) : f T = some C := by
      obtain ⟨c, b⟩ := all T hT
      have d := w.sechs_drei hn c (by omega)
      have s := w.summe T
      rw [c, show Nat.choose 6 2 = 15 from rfl] at s
      exact w.sechser c (by omega) (by omega)
    obtain ⟨T, hT⟩ := card_pos.mp (show 0 < F.card by omega)
    have sub {T} (hT : T ∈ F) : T ⊆ F.biUnion id := subset_biUnion_of_mem id hT
    refine w.neun le (F := F) (by have := anz_mono (f := f) (sub hT) B; have := all T hT; omega)
      (by omega) (fun T hT => ⟨k T hT, sub hT, .inr (.inr (all T hT).1)⟩) fun T hT T' hT' ne s => ?_
    exact ne (eq_of_subset_of_card_le s (by rw [(all T hT).1, (all T' hT').1]))

end Kern.Dritt
