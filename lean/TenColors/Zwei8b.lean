/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.Zwei8a

open Finset
namespace Kern

section
variable {α : Type*} [DecidableEq α]

/-- Handshake, only for the edges that meet `K`. -/
theorem zwei8_hand (E : Finset (Finset α)) (two : ∀ e ∈ E, e.card = 2) (K : Finset α) :
    ∑ v ∈ K, (E.filter fun e => v ∈ e).card ≤ 2 * (E.filter fun e => ∃ v ∈ K, v ∈ e).card := by
  simp only [card_filter]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun e he => ?_
  rw [← card_filter]
  split
  · rw [mul_one, ← two e he]
    exact card_le_card fun v hv => (mem_filter.mp hv).2
  · rename_i h
    rw [filter_eq_empty_iff.mpr fun v hv hm => h ⟨v, hv, hm⟩]
    simp

variable {f : Finset α → Bool} {W : Finset α}

theorem zwei8_grad (O : ∀ S ⊆ W, S.card = 6 → ¬ 6 ≤ (Zwei f true S).card) (W8 : W.card = 8)
    {u : α} (uW : u ∈ W) : (nachbarn f W u).card ≤ 2 := by
  by_contra! big
  obtain ⟨D, sub, D3⟩ := exists_subset_card_eq (show 3 ≤ _ from big)
  have inf (v) (hv : v ∈ D) := mem_nachbarn.mp (sub hv)
  have uD : u ∉ D := fun h => (inf u h).2.1 rfl
  have DW : insert u D ⊆ W := insert_subset uW fun v hv => (inf v hv).1
  obtain ⟨r, lr, nr, er⟩ := als_liste (C := W \ insert u D) (n := 4) (by
    rw [card_sdiff_of_subset DW, card_insert_of_notMem uD, D3, W8])
  obtain ⟨l, ll, nl, rfl⟩ := als_liste D3
  match l, ll with
  | [v1, v2, v3], _ =>
    have k (v) (hv : v ∈ [v1, v2, v3]) : f {u, v} = true := (inf v (List.mem_toFinset.mpr hv)).2.2
    have out (z) (hz : z ∈ r) : z ∉ u :: [v1, v2, v3] := fun h => by
      have : z ∈ W \ insert u [v1, v2, v3].toFinset := er ▸ List.mem_toFinset.mpr hz
      exact (mem_sdiff.mp this).2 (by simpa using h)
    obtain ⟨m, c, sub, hm⟩ := pruefe_liste f zwei8_baum3_ok ((u :: [v1, v2, v3]) ++ r) (by simp [lr])
      (List.nodup_append.mpr ⟨List.nodup_cons.mpr ⟨by simpa using uD, nl⟩, nr,
        fun a ha b hb e => out b hb (e ▸ ha)⟩) u
      (((Passt.null.zu (e := 1) (by simpa using k v1 (by simp))).zu (e := 2)
        (by simpa using k v2 (by simp))).zu (e := 3) (by simpa using k v3 (by simp))) .null
    refine O _ (sub.trans fun z hz => ?_) c (hm true rfl)
    rcases List.mem_append.mp (List.mem_toFinset.mp hz) with h | h
    · exact DW (by simpa using h)
    · exact (mem_sdiff.mp (er ▸ List.mem_toFinset.mpr h : z ∈ W \ _)).1

theorem zwei8_vereinigung (O : ∀ S ⊆ W, S.card = 6 → ¬ 6 ≤ (Zwei f true S).card) (W8 : W.card = 8)
    {u v : α} (uW : u ∈ W) (vW : v ∈ W) (uv : u ≠ v) (e : f {u, v} = false) :
    3 ≤ (nachbarn f W u ∪ nachbarn f W v).card := by
  by_contra! few
  have big : 4 ≤ (W \ (insert u (insert v (nachbarn f W u ∪ nachbarn f W v)))).card := by
    have := le_card_sdiff (insert u (insert v (nachbarn f W u ∪ nachbarn f W v))) W
    have := card_insert_le u (insert v (nachbarn f W u ∪ nachbarn f W v))
    have := card_insert_le v (nachbarn f W u ∪ nachbarn f W v)
    omega
  obtain ⟨D, sub, D4⟩ := exists_subset_card_eq big
  have inf (z) (hz : z ∈ D) : z ∈ W ∧ z ≠ u ∧ z ≠ v ∧ f {u, z} = false ∧ f {v, z} = false := by
    obtain ⟨zW, h⟩ := mem_sdiff.mp (sub hz)
    simp only [mem_insert, mem_union, mem_nachbarn, not_or, not_and, Bool.not_eq_true] at h
    exact ⟨zW, h.1, h.2.1, h.2.2.1 zW h.1, h.2.2.2 zW h.2.1⟩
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
    · exact uW
    rcases List.mem_cons.mp h with rfl | h
    · exact vW
    · exact (k z h).1

/-- On eight points every point has exactly two rare neighbours. -/
theorem zwei8_zwei (O : ∀ S ⊆ W, S.card = 6 → ¬ 6 ≤ (Zwei f true S).card) (W8 : W.card = 8)
    {u : α} (uW : u ∈ W) : (nachbarn f W u).card = 2 := by
  refine le_antisymm (zwei8_grad O W8 uW) ?_
  by_contra! few
  obtain ⟨z, zW, zu, Nz⟩ : ∃ z ∈ W, z ≠ u ∧ nachbarn f W u ⊆ {z} := by
    rcases (nachbarn f W u).eq_empty_or_nonempty with e | ⟨z, hz⟩
    · obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (W.erase u).card by
        rw [card_erase_of_mem uW]; omega)
      exact ⟨z, mem_of_mem_erase hz, ne_of_mem_erase hz, by simp [e]⟩
    · obtain ⟨a, b, _⟩ := mem_nachbarn.mp hz
      exact ⟨z, a, b, fun w hw => mem_singleton.mpr
        (card_le_one.mp (by omega) w hw z hz)⟩
  let D := (W.erase u).erase z
  have D6 : D.card = 6 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨zu, zW⟩), card_erase_of_mem uW, W8]
  have DW : D ⊆ W := (erase_subset _ _).trans (erase_subset _ _)
  let E := (D.powersetCard 2).filter fun e => f e = true
  have E2 : ∀ e ∈ E, e.card = 2 := fun e he => (mem_powersetCard.mp (mem_filter.mp he).1).2
  have low : ∀ w ∈ D, 2 ≤ (E.filter fun e => w ∈ e).card := by
    intro w hw
    have wz := ne_of_mem_erase hw
    have wu := ne_of_mem_erase (mem_of_mem_erase hw)
    have no : w ∉ nachbarn f W u := fun h => wz (mem_singleton.mp (Nz h))
    have fuw : f {u, w} = false := by
      by_contra h
      exact no (mem_nachbarn.mpr ⟨DW hw, wu, by simpa using h⟩)
    have three := zwei8_vereinigung O W8 uW (DW hw) wu.symm fuw
    have : 2 ≤ ((nachbarn f W w).erase z).card := by
      have sub : nachbarn f W u ∪ nachbarn f W w ⊆ insert z ((nachbarn f W w).erase z) := by
        intro a ha
        rcases mem_union.mp ha with h | h
        · exact mem_insert.mpr (.inl (mem_singleton.mp (Nz h)))
        · by_cases az : a = z
          · exact mem_insert.mpr (.inl az)
          · exact mem_insert_of_mem (mem_erase.mpr ⟨az, h⟩)
      have := card_le_card sub
      have := card_insert_le z ((nachbarn f W w).erase z)
      omega
    refine this.trans (card_le_card_of_injOn (fun a => {w, a}) (fun a ha => ?_) fun a ha b hb e => ?_)
    · obtain ⟨az, ha⟩ := mem_erase.mp (mem_coe.mp ha)
      obtain ⟨aW, aw, fa⟩ := mem_nachbarn.mp ha
      have au : a ≠ u := by
        rintro rfl
        rw [pair_comm, fuw] at fa
        exact absurd fa (by decide)
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨insert_subset hw (singleton_subset_iff.mpr (mem_erase.mpr ⟨az, mem_erase.mpr ⟨au, aW⟩⟩)),
          card_pair aw.symm⟩, fa⟩, by simp⟩)
    · have aw := (mem_nachbarn.mp (mem_of_mem_erase (mem_coe.mp ha))).2.1
      have : a ∈ ({w, b} : Finset α) := by rw [← show ({w, a} : Finset α) = {w, b} from e]; simp
      simpa [aw] using this
  have a := zwei8_hand E E2 D
  have b := card_nsmul_le_sum D _ 2 low
  have c : (E.filter fun e => ∃ v ∈ D, v ∈ e).card ≤ E.card := card_filter_le _ _
  rw [D6, nsmul_eq_mul, Nat.cast_id] at b
  refine O D DW D6 (le_trans (show 6 ≤ E.card by omega)
    (card_le_card fun e he => ?_))
  obtain ⟨p, fe⟩ := mem_filter.mp he
  obtain ⟨p, q⟩ := mem_powersetCard.mp p
  exact mem_zwei.mpr ⟨p, .inl ⟨q, fe⟩⟩

theorem zwei8m_nicht (f : Finset α → Bool) (x y : α) (a : Bool) (S : Finset α) :
    Zwei8m (fun T => !f T) x y a S = Zwei8m f x y (!a) S := by
  unfold Zwei8m; rw [zwei_nicht]

theorem zwei8m_voll {f : Finset α → Bool} {x y : α} {S : Finset α} (h : ¬ (x ∈ S ∧ y ∈ S))
    (a : Bool) : Zwei8m f x y a S = Zwei f a S :=
  filter_true_of_mem fun _ hT => fun ⟨p, q⟩ =>
    h ⟨(mem_zwei.mp hT).1 p, (mem_zwei.mp hT).1 q⟩

/-- The nine-point step once the rare colour is known. -/
theorem zwei8_kern (f : Finset α → Bool) {x y : α} {Z : Finset α} (Z7 : Z.card = 7) (xy : x ≠ y)
    (xZ : x ∉ Z) (yZ : y ∉ Z)
    (O1 : ∀ S ⊆ insert x Z, S.card = 6 → ¬ 6 ≤ (Zwei f true S).card)
    (O2 : ∀ S ⊆ insert y Z, S.card = 6 → ¬ 6 ≤ (Zwei f true S).card)
    (O3 : ∀ S ⊆ insert x (insert y Z), S.card = 6 →
      ¬ (6 ≤ (Zwei8m f x y true S).card ∧ 6 ≤ (Zwei8m f x y false S).card)) : False := by
  have aus {R B : ℕ} {t : Baum} (h : zwei8_pruefe R B t = true) (r : List α) (len : r.length = 7)
      (nd : r.Nodup) (er : r.toFinset = Z)
      (hR : Passt 9 (fun T => f (T.image fun i => (x :: y :: r).getD i x)) true R)
      (hB : Passt 9 (fun T => f (T.image fun i => (x :: y :: r).getD i x)) false B) : False := by
    have xr : x ∉ r := fun m => xZ (er ▸ List.mem_toFinset.mpr m)
    have yr : y ∉ r := fun m => yZ (er ▸ List.mem_toFinset.mpr m)
    obtain ⟨S, sub, S6, h1, h2⟩ := zwei8_liste f h x y r len
      (List.nodup_cons.mpr ⟨by simp [xy, xr], List.nodup_cons.mpr ⟨yr, nd⟩⟩) hR hB
    rw [List.toFinset_cons, List.toFinset_cons, er] at sub
    by_cases xS : x ∈ S
    · by_cases yS : y ∈ S
      · exact O3 S sub S6 ⟨h1, h2 xS yS⟩
      · rw [zwei8m_voll fun m => yS m.2] at h1
        refine O1 S (fun z hz => ?_) S6 h1
        rcases mem_insert.mp (sub hz) with rfl | m
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem ((mem_insert.mp m).resolve_left fun e => yS (e ▸ hz))
    · rw [zwei8m_voll fun m => xS m.1] at h1
      exact O2 S (fun z hz => (mem_insert.mp (sub hz)).resolve_left fun e => xS (e ▸ hz)) S6 h1
  have nach (w) (wZ : w ∉ Z) (O : ∀ S ⊆ insert w Z, S.card = 6 → ¬ 6 ≤ (Zwei f true S).card) :
      ∃ a b, a ≠ b ∧ a ∈ Z ∧ b ∈ Z ∧ f {w, a} = true ∧ f {w, b} = true ∧
        ∀ z ∈ Z, z ≠ a → z ≠ b → f {w, z} = false := by
    obtain ⟨a, b, ab, e⟩ := card_eq_two.mp
      (zwei8_zwei O (by rw [card_insert_of_notMem wZ, Z7]) (mem_insert_self w Z))
    obtain ⟨a1, a2, a3⟩ := mem_nachbarn.mp (show a ∈ nachbarn f (insert w Z) w by simp [e])
    obtain ⟨b1, b2, b3⟩ := mem_nachbarn.mp (show b ∈ nachbarn f (insert w Z) w by simp [e])
    refine ⟨a, b, ab, (mem_insert.mp a1).resolve_left a2, (mem_insert.mp b1).resolve_left b2, a3, b3,
      fun z hz za zb => ?_⟩
    by_contra h
    have : z ∈ nachbarn f (insert w Z) w := mem_nachbarn.mpr
      ⟨mem_insert_of_mem hz, fun e => wZ (e ▸ hz), by simpa using h⟩
    rw [e] at this
    simp [za, zb] at this
  obtain ⟨a, b, ab, aZ, bZ, xa, xb, xo⟩ := nach x xZ O1
  obtain ⟨p, q, pq, pZ, qZ, yp, yq, yo⟩ := nach y yZ O2

  have voll (l : List α) (nl : l.Nodup) (lZ : ∀ z ∈ l, z ∈ Z) : ∃ r : List α, r.length = 7 - l.length ∧
      (l ++ r).Nodup ∧ (l ++ r).toFinset = Z ∧ ∀ z ∈ r, z ∈ Z ∧ z ∉ l := by
    have sub : l.toFinset ⊆ Z := fun z hz => lZ z (List.mem_toFinset.mp hz)
    obtain ⟨r, lr, nr, er⟩ := als_liste (C := Z \ l.toFinset) rfl
    have mr (z) (hz : z ∈ r) : z ∈ Z ∧ z ∉ l := by
      have := mem_sdiff.mp (er ▸ List.mem_toFinset.mpr hz : z ∈ Z \ l.toFinset)
      exact ⟨this.1, fun h => this.2 (List.mem_toFinset.mpr h)⟩
    refine ⟨r, by rw [lr, card_sdiff_of_subset sub, List.toFinset_card_of_nodup nl, Z7],
      List.nodup_append.mpr ⟨nl, nr, fun a ha b hb e => (mr b hb).2 (e ▸ ha)⟩, ?_, mr⟩
    rw [List.toFinset_append, er, union_sdiff_of_subset sub]
  -- two common neighbours
  by_cases zwei : ({a, b} : Finset α) = {p, q}
  · obtain ⟨r, lr, nr, er, mr⟩ := voll [a, b] (by simp [ab]) (by simp [aZ, bZ])
    match r, lr with
    | [z1, z2, z3, z4, z5], _ =>
      have k (z) (hz : z ∈ [z1, z2, z3, z4, z5]) : f {x, z} = false ∧ f {y, z} = false := by
        obtain ⟨m, n⟩ := mr z hz
        have n' : z ∉ ({p, q} : Finset α) := by rw [← zwei]; simpa using n
        simp only [mem_insert, mem_singleton, not_or] at n'
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at n
        exact ⟨xo z m n.1 n.2, yo z m n'.1 n'.2⟩
      have ka (z) (hz : z ∈ ({a, b} : Finset α)) : f {y, z} = true := by
        rw [zwei] at hz
        rcases mem_insert.mp hz with rfl | hz
        · exact yp
        · rwa [mem_singleton.mp hz]
      refine aus zwei8_baum22_ok ([a, b] ++ [z1, z2, z3, z4, z5]) rfl nr er ?_ ?_
      · exact (((Passt.null.zu (e := 2) (by simpa using xa)).zu (e := 3) (by simpa using xb)).zu
          (e := 11) (by simpa using ka a (by simp))).zu (e := 12) (by simpa using ka b (by simp))
      · exact (((((((((Passt.null.zu (e := 4) (by simpa using (k z1 (by simp)).1)).zu
          (e := 5) (by simpa using (k z2 (by simp)).1)).zu
          (e := 6) (by simpa using (k z3 (by simp)).1)).zu
          (e := 7) (by simpa using (k z4 (by simp)).1)).zu
          (e := 8) (by simpa using (k z5 (by simp)).1)).zu
          (e := 13) (by simpa using (k z1 (by simp)).2)).zu
          (e := 14) (by simpa using (k z2 (by simp)).2)).zu
          (e := 15) (by simpa using (k z3 (by simp)).2)).zu
          (e := 16) (by simpa using (k z4 (by simp)).2)).zu
          (e := 17) (by simpa using (k z5 (by simp)).2)

  have eins (a b q : α) (ab : a ≠ b) (aq : a ≠ q) (bq : b ≠ q) (aZ : a ∈ Z) (bZ : b ∈ Z) (qZ : q ∈ Z)
      (xa : f {x, a} = true) (xb : f {x, b} = true) (ya : f {y, a} = true) (yq : f {y, q} = true)
      (xo : ∀ z ∈ Z, z ≠ a → z ≠ b → f {x, z} = false)
      (yo : ∀ z ∈ Z, z ≠ a → z ≠ q → f {y, z} = false) : False := by
    obtain ⟨r, lr, nr, er, mr⟩ := voll [a, b, q] (by simp [ab, aq, bq]) (by simp [aZ, bZ, qZ])
    match r, lr with
    | [z2, z3, z4, z5], _ =>
      have k (z) (hz : z ∈ [z2, z3, z4, z5]) : f {x, z} = false ∧ f {y, z} = false := by
        obtain ⟨m, n⟩ := mr z hz
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at n
        exact ⟨xo z m n.1 n.2.1, yo z m n.1 n.2.2⟩
      refine aus zwei8_baum23_ok ([a, b, q] ++ [z2, z3, z4, z5]) rfl nr er ?_ ?_
      · exact (((Passt.null.zu (e := 2) (by simpa using xa)).zu (e := 3) (by simpa using xb)).zu
          (e := 11) (by simpa using ya)).zu (e := 13) (by simpa using yq)
      · exact (((((((((Passt.null.zu (e := 4) (by simpa using xo q qZ aq.symm bq.symm)).zu
          (e := 5) (by simpa using (k z2 (by simp)).1)).zu
          (e := 6) (by simpa using (k z3 (by simp)).1)).zu
          (e := 7) (by simpa using (k z4 (by simp)).1)).zu
          (e := 8) (by simpa using (k z5 (by simp)).1)).zu
          (e := 12) (by simpa using yo b bZ ab.symm bq)).zu
          (e := 14) (by simpa using (k z2 (by simp)).2)).zu
          (e := 15) (by simpa using (k z3 (by simp)).2)).zu
          (e := 16) (by simpa using (k z4 (by simp)).2)).zu
          (e := 17) (by simpa using (k z5 (by simp)).2)
  by_cases ap : a = p
  · subst ap
    exact eins a b q ab pq (fun e => zwei (by rw [e])) aZ bZ qZ xa xb yp yq xo yo
  by_cases aq : a = q
  · subst aq
    exact eins a b p ab pq.symm (fun e => zwei (by rw [e, pair_comm])) aZ bZ pZ xa xb yq yp xo
      fun z m n1 n2 => yo z m n2 n1
  by_cases bp : b = p
  · subst bp
    exact eins b a q ab.symm pq aq bZ aZ qZ xb xa yp yq (fun z m n1 n2 => xo z m n2 n1) yo
  by_cases bq : b = q
  · subst bq
    exact eins b a p ab.symm pq.symm ap bZ aZ pZ xb xa yq yp (fun z m n1 n2 => xo z m n2 n1)
      fun z m n1 n2 => yo z m n2 n1
  obtain ⟨r, lr, nr, er, mr⟩ := voll [a, b, p, q] (by simp [ab, ap, aq, bp, bq, pq])
    (by simp [aZ, bZ, pZ, qZ])
  match r, lr with
  | [z3, z4, z5], _ =>
    have k (z) (hz : z ∈ [z3, z4, z5]) : f {x, z} = false ∧ f {y, z} = false := by
      obtain ⟨m, n⟩ := mr z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at n
      exact ⟨xo z m n.1 n.2.1, yo z m n.2.2.1 n.2.2.2⟩
    refine aus zwei8_baum24_ok ([a, b, p, q] ++ [z3, z4, z5]) rfl nr er ?_ ?_
    · exact (((Passt.null.zu (e := 2) (by simpa using xa)).zu (e := 3) (by simpa using xb)).zu
        (e := 13) (by simpa using yp)).zu (e := 14) (by simpa using yq)
    · exact (((((((((Passt.null.zu
        (e := 4) (by simpa using xo p pZ (Ne.symm ap) (Ne.symm bp))).zu
        (e := 5) (by simpa using xo q qZ (Ne.symm aq) (Ne.symm bq))).zu
        (e := 6) (by simpa using (k z3 (by simp)).1)).zu
        (e := 7) (by simpa using (k z4 (by simp)).1)).zu
        (e := 8) (by simpa using (k z5 (by simp)).1)).zu
        (e := 11) (by simpa using yo a aZ ap aq)).zu
        (e := 12) (by simpa using yo b bZ bp bq)).zu
        (e := 15) (by simpa using (k z3 (by simp)).2)).zu
        (e := 16) (by simpa using (k z4 (by simp)).2)).zu
        (e := 17) (by simpa using (k z5 (by simp)).2)

theorem zwei8_marke (f : Finset α → Bool) {Y : Finset α} (Y9 : Y.card = 9) {x y : α} (xY : x ∈ Y)
    (yY : y ∈ Y) (xy : x ≠ y) : ∃ S ⊆ Y, S.card = 6 ∧ 6 ≤ (Zwei8m f x y true S).card ∧
      6 ≤ (Zwei8m f x y false S).card := by
  by_contra! h
  let Z := (Y.erase x).erase y
  have yx : y ∈ Y.erase x := mem_erase.mpr ⟨xy.symm, yY⟩
  have Z7 : Z.card = 7 := by rw [card_erase_of_mem yx, card_erase_of_mem xY, Y9]
  have xZ : x ∉ Z := fun m => notMem_erase x Y (mem_of_mem_erase m)
  have yZ : y ∉ Z := notMem_erase _ _
  have ex : insert y Z = Y.erase x := insert_erase yx
  have eY : insert x (insert y Z) = Y := by rw [ex, insert_erase xY]
  have xZY : insert x Z ⊆ Y := by
    rw [← eY]; exact insert_subset_insert _ (subset_insert _ _)
  have yZY : insert y Z ⊆ Y := by rw [ex]; exact erase_subset _ _
  have K1 : Selten f (insert x Z) := fun S SZ S6 ⟨a, b⟩ => by
    have n : ¬ (x ∈ S ∧ y ∈ S) := fun m => by
      rcases mem_insert.mp (SZ m.2) with e | e
      · exact xy e.symm
      · exact yZ e
    rw [← zwei8m_voll n] at a b
    exact absurd (h S (SZ.trans xZY) S6 a) (not_lt.mpr b)
  have K2 : Selten f (insert y Z) := fun S SZ S6 ⟨a, b⟩ => by
    have n : ¬ (x ∈ S ∧ y ∈ S) := fun m => by
      rcases mem_insert.mp (SZ m.1) with e | e
      · exact xy e
      · exact xZ e
    rw [← zwei8m_voll n] at a b
    exact absurd (h S (SZ.trans yZY) S6 a) (not_lt.mpr b)
  obtain ⟨S, SZ, S6⟩ := exists_subset_card_eq (show 6 ≤ Z.card by omega)
  have viel : 15 ≤ (Zwei f true S).card + (Zwei f false S).card := by
    have : (S.powersetCard 2).card = 15 := by rw [card_powersetCard, S6]; rfl
    rw [← this, ← card_filter_add_card_filter_not (s := S.powersetCard 2) (fun e => f e = true)]
    refine Nat.add_le_add (card_le_card fun e he => ?_) (card_le_card fun e he => ?_)
    all_goals
      obtain ⟨p, q⟩ := mem_filter.mp he
      obtain ⟨p, r⟩ := mem_powersetCard.mp p
      exact mem_zwei.mpr ⟨p, .inl ⟨r, by simpa using q⟩⟩
  have Sx := SZ.trans (subset_insert x Z)
  have Sy := SZ.trans (subset_insert y Z)
  rcases konstant K1 with O | O <;> rcases konstant K2 with O' | O'
  · exact zwei8_kern f Z7 xy xZ yZ O O' fun S a b ⟨c, d⟩ =>
      absurd (h S (eY ▸ a) b c) (not_lt.mpr d)
  · have := O S Sx S6; have := O' S Sy S6; omega
  · have := O S Sx S6; have := O' S Sy S6; omega
  · refine zwei8_kern (fun T => !f T) Z7 xy xZ yZ (fun S a b => ?_) (fun S a b => ?_)
      fun S a b ⟨c, d⟩ => ?_
    · rw [zwei_nicht]; exact O S a b
    · rw [zwei_nicht]; exact O' S a b
    · rw [zwei8m_nicht] at c d
      exact absurd (h S (eY ▸ a) b d) (not_lt.mpr c)

end

/-- Number of edges of `a` disjoint complete graphs of nearly equal size on `n` points; zero
outside the range `a ≤ 7`, `n ≤ 22` that is needed. -/
def zwei8_turan (a n : ℕ) : ℕ :=
  if a = 0 then (if n = 0 then 0 else 1000)
  else if 7 < a ∨ 22 < n then 0
  else (n % a) * ((n/a+1) * (n/a) / 2) + (a - n % a) * ((n/a) * (n/a-1) / 2)

theorem zwei8_turan_le {a n g : ℕ} (h : g < n) :
    zwei8_turan (a+1) n ≤ (g+1)*g/2 + zwei8_turan a (n-1-g) := by
  by_cases b : 7 < a+1 ∨ 22 < n
  · have : zwei8_turan (a+1) n = 0 := by
      unfold zwei8_turan; rw [ite_eq_right (by omega), ite_eq_left b]
    omega
  · have key : ∀ a < 7, ∀ n < 23, ∀ g < n,
        zwei8_turan (a+1) n ≤ (g+1)*g/2 + zwei8_turan a (n-1-g) := by decide +kernel
    exact key a (by omega) n (by omega) g h

theorem zwei8_unabhaengig {α : Type*} [DecidableEq α] (E : Finset (Finset α))
    (two : ∀ e ∈ E, e.card = 2) : ∀ (a : ℕ) (V : Finset α),
    (E.filter fun e => e ⊆ V).card < zwei8_turan a V.card →
      ∃ S ⊆ V, S.card = a+1 ∧ ∀ e ∈ E, ¬ e ⊆ S := by
  intro a
  induction a with
  | zero =>
    intro V h
    rcases V.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · simp [zwei8_turan] at h
    · exact ⟨{v}, singleton_subset_iff.mpr hv, by simp, fun e he s => by
        have := card_le_card s; rw [two e he, card_singleton] at this; omega⟩
  | succ a ih =>
    intro V h
    have ne : V.Nonempty := by
      rw [← ne_empty_iff_nonempty]; rintro rfl; simp [zwei8_turan] at h
    let N (v : α) := V.filter fun w => w ≠ v ∧ {v, w} ∈ E
    obtain ⟨v, vV, min⟩ := exists_min_image V (fun v => (N v).card) ne
    have vN : v ∉ N v := fun m => (mem_filter.mp m).2.1 rfl
    have NV : insert v (N v) ⊆ V := insert_subset vV (filter_subset _ _)
    have K : (insert v (N v)).card = (N v).card + 1 := card_insert_of_notMem vN
    have WV : (V \ insert v (N v)).card = V.card - 1 - (N v).card := by
      rw [card_sdiff_of_subset NV, K]; omega
    have lt := card_le_card NV
    let F := E.filter fun e => e ⊆ V
    have F2 : ∀ e ∈ F, e.card = 2 := fun e he => two e (mem_filter.mp he).1
    have deg : ∀ w ∈ insert v (N v), (N v).card ≤ (F.filter fun e => w ∈ e).card := by
      intro w hw
      refine (min w (NV hw)).trans (card_le_card_of_injOn (fun u => {w, u}) (fun u hu => ?_)
        fun u hu z hz e => ?_)
      · obtain ⟨uV, _, uE⟩ := mem_filter.mp (mem_coe.mp hu)
        exact mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨uE, insert_subset (NV hw)
          (singleton_subset_iff.mpr uV)⟩, by simp⟩)
      · have uw := (mem_filter.mp (mem_coe.mp hu)).2.1
        have : u ∈ ({w, z} : Finset α) := by rw [← show ({w, u} : Finset α) = {w, z} from e]; simp
        simpa [uw] using this
    have hand := (card_nsmul_le_sum _ _ _ deg).trans (zwei8_hand F F2 (insert v (N v)))
    rw [K, nsmul_eq_mul, Nat.cast_id] at hand
    have teil : (E.filter fun e => e ⊆ V \ insert v (N v)).card +
        (F.filter fun e => ∃ u ∈ insert v (N v), u ∈ e).card ≤ F.card := by
      rw [← card_union_of_disjoint (disjoint_left.mpr fun e he he' => by
        obtain ⟨_, u, hu, ue⟩ := mem_filter.mp he'
        exact (mem_sdiff.mp ((mem_filter.mp he).2 ue)).2 hu)]
      refine card_le_card (union_subset (fun e he => ?_) (filter_subset _ _))
      obtain ⟨a, b⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨a, b.trans sdiff_subset⟩
    have t := zwei8_turan_le (a := a) (show (N v).card < V.card by omega)
    have h : F.card < zwei8_turan (a+1) V.card := h
    obtain ⟨S, SW, Sa, free⟩ := ih (V \ insert v (N v)) (by
      rw [WV]
      have : ((N v).card + 1) * (N v).card / 2 ≤
          (F.filter fun e => ∃ u ∈ insert v (N v), u ∈ e).card := by omega
      omega)
    have vS : v ∉ S := fun m => (mem_sdiff.mp (SW m)).2 (mem_insert_self _ _)
    refine ⟨insert v S, insert_subset vV (SW.trans sdiff_subset),
      by rw [card_insert_of_notMem vS, Sa], fun e he s => ?_⟩
    by_cases ve : v ∈ e
    · obtain ⟨w, hw⟩ := card_eq_one.mp (show (e.erase v).card = 1 by
        rw [card_erase_of_mem ve, two e he])
      have ee : {v, w} = e := by rw [← insert_erase ve, hw]
      have we : w ∈ e.erase v := by simp [hw]
      have wS := (mem_insert.mp (s (mem_of_mem_erase we))).resolve_left (ne_of_mem_erase we)
      have wV := mem_sdiff.mp (SW wS)
      exact wV.2 (mem_insert_of_mem (mem_filter.mpr ⟨wV.1, ne_of_mem_erase we, ee ▸ he⟩))
    · exact free e he fun z hz => (mem_insert.mp (s hz)).resolve_left fun e => ve (e ▸ hz)

/-- Sets of at least two points instead of edges. -/
theorem zwei8_frei {α : Type*} [DecidableEq α] (K : Finset (Finset α)) (two : ∀ e ∈ K, 2 ≤ e.card)
    (a : ℕ) (V : Finset α) (few : K.card < zwei8_turan a V.card) :
    ∃ S ⊆ V, S.card = a+1 ∧ ∀ e ∈ K, ¬ e ⊆ S := by
  have pick : ∀ e : Finset α, ∃ p : Finset α, e ∈ K → p ⊆ e ∧ p.card = 2 := by
    intro e
    by_cases he : e ∈ K
    · obtain ⟨p, a, b⟩ := exists_subset_card_eq (two e he)
      exact ⟨p, fun _ => ⟨a, b⟩⟩
    · exact ⟨e, fun h => (he h).elim⟩
  choose p hp using pick
  obtain ⟨S, SV, Sa, free⟩ := zwei8_unabhaengig (K.image p) (fun e he => by
    obtain ⟨k, hk, rfl⟩ := mem_image.mp he; exact (hp k hk).2) a V
      (((card_filter_le _ _).trans card_image_le).trans_lt few)
  exact ⟨S, SV, Sa, fun e he s => free (p e) (mem_image_of_mem p he) ((hp e he).1.trans s)⟩

/-- Minimal members of a family whose colours have width at most five. -/
theorem zwei8_minimal {d k : ℕ} {c : Finset (Fin d) → Fin k} (D : Finset (Finset (Fin d)))
    (C : Finset (Fin k)) (farbe : ∀ x ∈ D, c x ∈ C) (schmal : ∀ t ∈ C, ¬ Sechs c t (· ∈ D)) :
    ∃ K ⊆ D, K.card ≤ 5 * C.card ∧ (∀ x ∈ K, ∀ y ∈ K, x ⊆ y → x = y) ∧
      ∀ x ∈ D, ∃ y ∈ K, y ⊆ x := by
  let K := D.filter fun x => ∀ y ∈ D, y ⊆ x → y = x
  have anti : ∀ x ∈ K, ∀ y ∈ K, x ⊆ y → x = y := fun x hx y hy s =>
    (mem_filter.mp hy).2 x (mem_filter.mp hx).1 s
  refine ⟨K, filter_subset _ _, ?_, anti, fun x hx => ?_⟩
  · refine card_le_mul_card_image_of_maps_to (f := c)
      (fun x hx => farbe x (mem_filter.mp hx).1) 5 fun t ht => ?_
    by_contra! big
    obtain ⟨E, sub, six⟩ := exists_subset_card_eq (show 6 ≤ _ from big)
    exact schmal t ht ⟨E, six, fun x hx => ⟨(mem_filter.mp (sub hx)).2,
      (mem_filter.mp (mem_filter.mp (sub hx)).1).1⟩, fun x hx y hy ne s =>
        ne (anti x (mem_filter.mp (sub hx)).1 y (mem_filter.mp (sub hy)).1 s)⟩
  · obtain ⟨y, hy, min⟩ := exists_min_image (D.filter (· ⊆ x)) card
      ⟨x, mem_filter.mpr ⟨hx, Subset.refl _⟩⟩
    obtain ⟨yD, yx⟩ := mem_filter.mp hy
    exact ⟨y, mem_filter.mpr ⟨yD, fun z zD zy =>
      eq_of_subset_of_card_le zy (min z (mem_filter.mpr ⟨zD, zy.trans yx⟩))⟩, yx⟩

example : zwei8_turan 7 20 = 19 ∧ zwei8_turan 7 18 = 15 ∧ zwei8_turan 3 12 = 18 := by decide +kernel

end Kern
