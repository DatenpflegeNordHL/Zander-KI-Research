/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.Eins8f

open Finset
namespace Kern

section
variable {α : Type*} [DecidableEq α]

theorem eins8_quad (a d : ℕ) : 2 * a * (d + 1) ≤ (d + 1) * d + a * (a + 1) := by
  rcases Nat.lt_or_ge d a with h | h
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt h
    nlinarith
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith

theorem eins8_unabh (a : ℕ) : ∀ (n : ℕ) {V : Finset α} {E : Finset (Finset α)}, V.card = n →
    Eins8Graph V E → ∃ S ⊆ V, (∀ e ∈ E, ¬ e ⊆ S) ∧
      2 * a * V.card ≤ 2 * E.card + a * (a+1) * S.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V E Vn g
  rcases V.eq_empty_or_nonempty with rfl | ne
  · refine ⟨∅, Subset.refl _, fun e he s => ?_, by simp⟩
    have := (g e he).1
    rw [subset_empty.mp s] at this; simp at this
  obtain ⟨z, zV, min⟩ := exists_min_image V (eins8Grad E) ne
  obtain ⟨N, NV, Nd, hN, hall⟩ := g.nachbarn z
  have zN : z ∉ N := fun m => ne_of_mem_erase (NV m) rfl
  have cV := eins8_rest_card zV NV
  have Vp := card_pos.mpr ne
  have NVc := card_le_card NV
  rw [card_erase_of_mem zV] at NVc
  obtain ⟨S, SV, frei, le⟩ := ih (V.erase z \ N).card (by omega) rfl (g.fern z N)
  have zS : z ∉ S := fun m => notMem_erase z V (mem_sdiff.mp (SV m)).1
  refine ⟨insert z S, insert_subset zV fun x hx => mem_of_mem_erase (mem_sdiff.mp (SV hx)).1,
    fun e he s => ?_, ?_⟩
  · by_cases ze : z ∈ e
    · obtain ⟨v, hv, r⟩ := hall e he ze
      have : v ∈ insert z S := s (by rw [r]; simp)
      rcases mem_insert.mp this with m | m
      · exact zN (m ▸ hv)
      · exact (mem_sdiff.mp (SV m)).2 hv
    · have eS : e ⊆ S := (subset_insert_iff_of_notMem ze).mp s
      refine frei e (mem_filter.mpr ⟨he, disjoint_left.mpr fun x xe m => ?_⟩) eS
      rcases mem_insert.mp m with r | m
      · exact ze (r ▸ xe)
      · exact (mem_sdiff.mp (SV (eS xe))).2 m
  ·
    let R := E.filter fun e => ¬ Disjoint e (insert z N)
    have teil : (eins8Fern E z N).card + R.card = E.card := card_filter_add_card_filter_not _
    have unten : (N.card + 1) * N.card ≤ ∑ v ∈ insert z N, eins8Grad E v := by
      have := card_nsmul_le_sum (insert z N) (eins8Grad E) N.card fun v hv => by
        rw [Nd]
        rcases mem_insert.mp hv with rfl | hv
        · exact le_rfl
        · exact min v (mem_of_mem_erase (NV hv))
      rwa [nsmul_eq_mul, Nat.cast_id, card_insert_of_notMem zN] at this
    have oben : ∑ v ∈ insert z N, eins8Grad E v ≤ 2 * R.card := by
      have e1 (v) (hv : v ∈ insert z N) : eins8Grad E v = (R.filter fun e => v ∈ e).card := by
        refine congrArg card (ext fun e => ?_)
        simp only [R, mem_filter]
        exact ⟨fun ⟨a, b⟩ => ⟨⟨a, fun d => disjoint_left.mp d b hv⟩, b⟩, fun ⟨⟨a, _⟩, b⟩ => ⟨a, b⟩⟩
      rw [sum_congr rfl e1]
      simp only [card_filter]
      rw [sum_comm]
      refine (sum_le_card_nsmul R _ 2 fun e he => ?_).trans (by simp [Nat.mul_comm])
      rw [← card_filter, ← (g e (mem_filter.mp he).1).1]
      exact card_le_card fun v hv => (mem_filter.mp hv).2
    rw [card_insert_of_notMem zS]
    rw [cV] at le
    obtain ⟨v, hv⟩ : ∃ v, V.card = v + 1 + N.card := ⟨V.card - 1 - N.card, by omega⟩
    rw [hv] at le ⊢
    rw [show v + 1 + N.card - 1 - N.card = v by omega] at le
    have q := unten.trans oben
    set d := N.card
    -- (a-d)(a-d-1) ≥ 0
    have quad := eins8_quad a d
    calc 2 * a * (v + 1 + d) = 2 * a * v + 2 * a * (d + 1) := by ring
      _ ≤ (2 * (eins8Fern E z N).card + a * (a+1) * S.card) + (2 * R.card + a * (a + 1)) :=
        Nat.add_le_add le (quad.trans (Nat.add_le_add_right q _))
      _ = 2 * E.card + a * (a+1) * (S.card + 1) := by rw [← teil]; ring

/-- Pairwise disjoint edges. -/
def Eins8Disj (M : Finset (Finset α)) : Prop := ∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint a b

theorem eins8_fuenfer {V : Finset α} (V18 : 18 ≤ V.card) {Y E : Finset (Finset α)}
    (gY : ∀ e ∈ Y, e.card = 2) (E15 : E.card ≤ 15) (gE : ∀ e ∈ E, e.card = 2)
    (dicht : ∀ S ⊆ V, S.card = 4 → ∃ e ∈ Y ∪ E, e ⊆ S) :
    ∃ M ⊆ Y, M.card = 5 ∧ Eins8Disj M := by
  classical
  by_contra! none
  have none' (M) (MY : M ⊆ Y) (dM : Eins8Disj M) : M.card ≤ 4 := by
    by_contra! big
    obtain ⟨M', sub, M5⟩ := exists_subset_card_eq (show 5 ≤ M.card from big)
    exact none M' (sub.trans MY) M5 fun a ha b hb => dM a (sub ha) b (sub hb)
  obtain ⟨M, hM, max⟩ := exists_max_image
    (Y.powerset.filter fun M => (∀ e ∈ M, e ⊆ V) ∧ Eins8Disj M) card
    ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, by simp, fun a ha => by simp at ha⟩⟩
  obtain ⟨MY, MV, dM⟩ := mem_filter.mp hM
  rw [mem_powerset] at MY
  have h4 := none' M MY dM
  let U := M.biUnion id
  have memU {x} : x ∈ U ↔ ∃ e ∈ M, x ∈ e := by simp [U]
  have U8 : U.card ≤ M.card * 2 := card_biUnion_le_card_mul M id 2 fun e he => (gY e (MY he)).le
  let F := V \ U

  have max' (M') (sub : M' ⊆ Y) (inV : ∀ e ∈ M', e ⊆ V) (dM' : Eins8Disj M') : M'.card ≤ M.card :=
    max M' (mem_filter.mpr ⟨mem_powerset.mpr sub, inV, dM'⟩)
  have freiF (e) (eY : e ∈ Y) (eF : e ⊆ F) : False := by
    have fr (x) (xM : x ∈ M) : Disjoint e x := disjoint_left.mpr fun q qe qx =>
      (mem_sdiff.mp (eF qe)).2 (memU.mpr ⟨x, xM, qx⟩)
    have eM : e ∉ M := fun m => by
      have := disjoint_self.mp (fr e m)
      have c := gY e eY
      rw [this] at c; simp at c
    have := max' (insert e M) (insert_subset eY MY) (fun x hx => by
      rcases mem_insert.mp hx with rfl | hx
      · exact eF.trans sdiff_subset
      · exact MV x hx) (fun a ha b hb ne => by
      rcases mem_insert.mp ha with ra | ma <;> rcases mem_insert.mp hb with rb | mb
      · exact (ne (ra.trans rb.symm)).elim
      · rw [ra]; exact fr b mb
      · rw [rb]; exact (fr a ma).symm
      · exact dM a ma b mb ne)
    rw [card_insert_of_notMem eM] at this
    omega

  have ende (m) (hm : m ∈ M) : ∃ x ∈ m, (F.filter fun u => {x, u} ∈ Y).card ≤ 1 := by
    obtain ⟨x, y, xy, rfl⟩ := card_eq_two.mp (gY m (MY hm))
    by_contra! big
    have bx := big x (by simp)
    have bY := big y (by simp)
    obtain ⟨u, hu⟩ := card_pos.mp (Nat.zero_lt_of_lt bx)
    obtain ⟨v, hv, vu⟩ := exists_mem_ne bY u
    obtain ⟨uF, xu⟩ := mem_filter.mp hu
    obtain ⟨vF, yv⟩ := mem_filter.mp hv
    obtain ⟨uV, uU⟩ := mem_sdiff.mp uF
    obtain ⟨vV, vU⟩ := mem_sdiff.mp vF
    have mV := MV _ hm
    have xV := mV (show x ∈ ({x, y} : Finset α) by simp)
    have yV := mV (show y ∈ ({x, y} : Finset α) by simp)
    have xU : x ∈ U := memU.mpr ⟨_, hm, by simp⟩
    have yU : y ∈ U := memU.mpr ⟨_, hm, by simp⟩
    have ux : u ≠ x := fun r => uU (r ▸ xU)
    have uy : u ≠ y := fun r => uU (r ▸ yU)
    have vx : v ≠ x := fun r => vU (r ▸ xU)
    have vy : v ≠ y := fun r => vU (r ▸ yU)
    have fremd {p q w e} (hp : p ∈ ({x, y} : Finset α)) (hw : w ∈ F) (he : e ∈ M.erase {x, y})
        (r : q = ({p, w} : Finset α)) : Disjoint q e := by
      obtain ⟨ne, eM⟩ := mem_erase.mp he
      rw [r, disjoint_left]
      intro z hz ze
      rcases mem_insert.mp hz with rfl | hz
      · exact disjoint_left.mp (dM _ eM _ hm ne) ze hp
      · obtain rfl := mem_singleton.mp hz
        exact (mem_sdiff.mp hw).2 (memU.mpr ⟨e, eM, ze⟩)
    have d1 (e) (he : e ∈ M.erase {x, y}) : Disjoint ({x, u} : Finset α) e :=
      fremd (by simp) uF he rfl
    have d2 (e) (he : e ∈ M.erase {x, y}) : Disjoint ({y, v} : Finset α) e :=
      fremd (by simp) vF he rfl
    have d12 : Disjoint ({x, u} : Finset α) {y, v} := by
      rw [disjoint_left]
      intro z hz hz'
      simp only [mem_insert, mem_singleton] at hz hz'
      rcases hz with rfl | rfl <;> rcases hz' with r | r
      · exact xy r
      · exact vx r.symm
      · exact uy r
      · exact vu r.symm
    have nicht {q : Finset α} (q2 : 0 < q.card) (d : ∀ e ∈ M.erase {x, y}, Disjoint q e) :
        q ∉ M.erase {x, y} := fun m => by
      have := disjoint_self.mp (d q m)
      rw [this] at q2; simp at q2
    have n2 : ({y, v} : Finset α) ∉ M.erase {x, y} := nicht (by rw [card_pair vy.symm]; omega) d2
    have n1 : ({x, u} : Finset α) ∉ insert {y, v} (M.erase {x, y}) := fun m => by
      rcases mem_insert.mp m with r | m
      · have : x ∈ ({y, v} : Finset α) := by rw [← r]; simp
        exact disjoint_left.mp d12 (by simp) this
      · exact nicht (by rw [card_pair ux.symm]; omega) d1 m
    have := max' (insert {x, u} (insert {y, v} (M.erase {x, y})))
      (insert_subset xu (insert_subset yv ((erase_subset _ _).trans MY))) (fun e he => by
        rcases mem_insert.mp he with rfl | he
        · exact insert_subset xV (singleton_subset_iff.mpr uV)
        rcases mem_insert.mp he with rfl | he
        · exact insert_subset yV (singleton_subset_iff.mpr vV)
        · exact MV e (mem_of_mem_erase he)) (fun a ha b hb ne => by
        rcases mem_insert.mp ha with rfl | ha
        · rcases mem_insert.mp hb with rfl | hb
          · exact (ne rfl).elim
          rcases mem_insert.mp hb with rfl | hb
          · exact d12
          · exact d1 b hb
        rcases mem_insert.mp ha with rfl | ha
        · rcases mem_insert.mp hb with rfl | hb
          · exact d12.symm
          rcases mem_insert.mp hb with rfl | hb
          · exact (ne rfl).elim
          · exact d2 b hb
        · rcases mem_insert.mp hb with rfl | hb
          · exact (d1 a ha).symm
          rcases mem_insert.mp hb with rfl | hb
          · exact (d2 a ha).symm
          · exact dM a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) ne)
    rw [card_insert_of_notMem n1, card_insert_of_notMem n2, card_erase_of_mem hm] at this
    have := card_pos.mpr ⟨_, hm⟩
    omega
  have wahl : ∀ m, ∃ x, m ∈ M → x ∈ m ∧ (F.filter fun u => {x, u} ∈ Y).card ≤ 1 := by
    intro m
    by_cases hm : m ∈ M
    · obtain ⟨x, a, b⟩ := ende m hm
      exact ⟨x, fun _ => ⟨a, b⟩⟩
    · obtain ⟨x, _⟩ := card_pos.mp (show 0 < V.card by omega)
      exact ⟨x, fun a => (hm a).elim⟩
  choose p hp using wahl
  let Q := M.image p
  have QU : Q ⊆ U := fun x hx => by
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hx
    exact memU.mpr ⟨m, hm, (hp m hm).1⟩
  have Qc : Q.card = M.card := card_image_of_injOn fun a ha b hb r => by
    by_contra ne
    exact disjoint_left.mp (dM a ha b hb ne) (hp a ha).1 (r ▸ (hp b hb).1)
  let W := F ∪ Q
  have UV : U ⊆ V := fun x hx => by
    obtain ⟨e, he, xe⟩ := memU.mp hx
    exact MV e he xe
  have WV : W ⊆ V := union_subset sdiff_subset (QU.trans UV)
  have FQ : Disjoint F Q := disjoint_left.mpr fun x a b => (mem_sdiff.mp a).2 (QU b)
  have Wc : 14 ≤ W.card := by
    rw [card_union_of_disjoint FQ, Qc]
    have : F.card = V.card - U.card := card_sdiff_of_subset UV
    omega
  let Y' := Y.filter fun e => e ⊆ W
  have Y10 : Y'.card ≤ 10 := by
    have sub : Y' ⊆ (Q.biUnion fun x => (F.filter fun u => {x, u} ∈ Y).image fun u => {x, u}) ∪
        Q.powersetCard 2 := by
      intro e he
      obtain ⟨eY, eW⟩ := mem_filter.mp he
      obtain ⟨x, y, xy, rfl⟩ := card_eq_two.mp (gY e eY)
      have hx := mem_union.mp (eW (show x ∈ ({x, y} : Finset α) by simp))
      have hy := mem_union.mp (eW (show y ∈ ({x, y} : Finset α) by simp))
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact (freiF _ eY (insert_subset hx (singleton_subset_iff.mpr hy))).elim
      · refine mem_union_left _ (mem_biUnion.mpr ⟨y, hy, mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, ?_⟩,
          pair_comm _ _⟩⟩)
        rwa [pair_comm]
      · exact mem_union_left _ (mem_biUnion.mpr ⟨x, hx, mem_image.mpr ⟨y, mem_filter.mpr ⟨hy, eY⟩,
          rfl⟩⟩)
      · exact mem_union_right _ (mem_powersetCard.mpr
          ⟨insert_subset hx (singleton_subset_iff.mpr hy), card_pair xy⟩)
    refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
    have b1 := card_biUnion_le_card_mul Q
      (fun x => (F.filter fun u => {x, u} ∈ Y).image fun u => ({x, u} : Finset α)) 1 fun x hx => by
        obtain ⟨m, hm, rfl⟩ := mem_image.mp hx
        exact card_image_le.trans (hp m hm).2
    rw [Qc] at b1
    rw [card_powersetCard, Qc]
    have : M.card.choose 2 ≤ 6 := (Nat.choose_le_choose 2 h4).trans (by decide)
    omega
  let E' := E.filter fun e => e ⊆ W
  obtain ⟨S, SW, frei, le⟩ := eins8_unabh 4 _ (V := W) (E := Y' ∪ E') rfl fun e he => by
    rcases mem_union.mp he with he | he
    · exact ⟨gY e (mem_filter.mp he).1, (mem_filter.mp he).2⟩
    · exact ⟨gE e (mem_filter.mp he).1, (mem_filter.mp he).2⟩
  have c1 := card_union_le Y' E'
  have c2 : E'.card ≤ E.card := card_filter_le _ _
  obtain ⟨S', S'S, S4⟩ := exists_subset_card_eq (show 4 ≤ S.card by omega)
  obtain ⟨e, he, eS⟩ := dicht S' ((S'S.trans SW).trans WV) S4
  have eW := (eS.trans S'S).trans SW
  refine frei e (mem_union.mpr ?_) (eS.trans S'S)
  exact (mem_union.mp he).imp (fun a => mem_filter.mpr ⟨a, eW⟩) fun a => mem_filter.mpr ⟨a, eW⟩

end
end Kern
