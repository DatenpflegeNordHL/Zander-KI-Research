/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.Eins8f

open Finset
namespace Kern

section
variable {α : Type*} [DecidableEq α]

structure Eins8Fast (V : Finset α) (G : Finset (Finset α)) (i : ℕ) (F : Finset (Finset α)) :
    Prop where
  sub : F ⊆ V.powersetCard i
  fehlt : ∀ e ∈ G, (F.filter fun x => Disjoint e x).card ≤ 5

variable {V : Finset α} {G E : Finset (Finset α)} {i : ℕ} {F : Finset (Finset α)}

/-- The basic estimate (`PairCover.charge`). -/
theorem Eins8Fast.cov (h : Eins8Fast V G i F) (EG : E ⊆ G) :
    F.card ≤ (eins8Cov V E i).card + 5 * E.card := by
  have s : F ⊆ eins8Cov V E i ∪ E.biUnion fun e => F.filter fun x => Disjoint e x := by
    intro x hx
    by_cases d : ∃ e ∈ E, Disjoint e x
    · obtain ⟨e, he, d⟩ := d
      exact mem_union_right _ (mem_biUnion.mpr ⟨e, he, mem_filter.mpr ⟨hx, d⟩⟩)
    · push Not at d
      exact mem_union_left _ (eins8_mem_cov.mpr ⟨mem_powersetCard.mp (h.sub hx), d⟩)
  have := card_biUnion_le_card_mul E (fun e => F.filter fun x => Disjoint e x) 5
    fun e he => h.fehlt e (EG he)
  have := (card_le_card s).trans (card_union_le _ _)
  omega

theorem Eins8Fast.stern (h : Eins8Fast V G i F) {z : α} {N : Finset α} (zV : z ∈ V)
    (NV : N ⊆ V.erase z) (N3 : N.card = 3) (hN : ∀ v ∈ N, {z, v} ∈ G) :
    ∃ F', Eins8Fast (V.erase z) (eins8Ohne G z) (i-1) F' ∧
      F.card ≤ 15 + (if 3 ≤ i then binom (V.card - 4) (i-3) else 0) + F'.card := by
  let S := N.image fun v => ({z, v} : Finset α)
  have SG : S ⊆ G := fun e he => by obtain ⟨v, hv, rfl⟩ := mem_image.mp he; exact hN v hv
  have S3 : S.card ≤ 3 := N3 ▸ card_image_le
  let A := F.filter fun x => z ∈ x
  have inj : Set.InjOn (fun x : Finset α => x.erase z) (A : Set (Finset α)) := fun x hx y hy r => by
    rw [← insert_erase (mem_filter.mp (mem_coe.mp hx)).2,
      ← insert_erase (mem_filter.mp (mem_coe.mp hy)).2]
    exact congrArg (insert z) r
  refine ⟨A.image fun x => x.erase z, ⟨fun y hy => ?_, fun e he => ?_⟩, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨hx, zx⟩ := mem_filter.mp hx
    obtain ⟨a, b⟩ := mem_powersetCard.mp (h.sub hx)
    exact mem_powersetCard.mpr ⟨erase_subset_erase _ a, by rw [card_erase_of_mem zx, b]⟩
  · obtain ⟨eG, ze⟩ := mem_filter.mp he
    refine le_trans (card_le_card_of_surjOn (fun x => x.erase z) fun y hy => ?_) (h.fehlt e eG)
    obtain ⟨hy, d⟩ := mem_filter.mp (mem_coe.mp hy)
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    refine ⟨x, mem_coe.mpr (mem_filter.mpr ⟨(mem_filter.mp hx).1, disjoint_left.mpr fun a ae ax =>
      disjoint_left.mp d ae (mem_erase.mpr ⟨fun r => ze (r ▸ ae), ax⟩)⟩), rfl⟩
  · rw [card_image_of_injOn inj]

    let B := (F.filter fun x => z ∉ x).filter fun x => N ⊆ x
    have s : F ⊆ (S.biUnion fun e => F.filter fun x => Disjoint e x) ∪ B ∪ A := by
      intro x hx
      by_cases zx : z ∈ x
      · exact mem_union_right _ (mem_filter.mpr ⟨hx, zx⟩)
      refine mem_union_left _ ?_
      by_cases Nx : N ⊆ x
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hx, zx⟩, Nx⟩)
      · obtain ⟨v, vN, vx⟩ := not_subset.mp Nx
        exact mem_union_left _ (mem_biUnion.mpr ⟨{z, v}, mem_image_of_mem _ vN,
          mem_filter.mpr ⟨hx, by simp [zx, vx]⟩⟩)
    have b1 := card_biUnion_le_card_mul S (fun e => F.filter fun x => Disjoint e x) 5
      fun e he => h.fehlt e (SG he)
    have b2 : B.card ≤ if 3 ≤ i then binom (V.card - 4) (i-3) else 0 := by
      have info {x} (hx : x ∈ B) : N ⊆ x ∧ z ∉ x ∧ x ⊆ V ∧ x.card = i := by
        obtain ⟨hx, a⟩ := mem_filter.mp hx
        obtain ⟨hx, b⟩ := mem_filter.mp hx
        exact ⟨a, b, mem_powersetCard.mp (h.sub hx)⟩
      split <;> rename_i i3
      · have cV : (V.erase z \ N).card = V.card - 4 := by rw [eins8_rest_card zV NV, N3]; omega
        rw [binom_eq, ← cV, ← card_powersetCard]
        refine card_le_card_of_injOn (fun x => x \ N) (fun x hx => ?_) fun x hx y hy r => ?_
        · obtain ⟨a, b, d, e⟩ := info (mem_coe.mp hx)
          refine mem_coe.mpr (mem_powersetCard.mpr ⟨fun q hq => ?_, by
            rw [card_sdiff_of_subset a, e, N3]⟩)
          obtain ⟨qx, qN⟩ := mem_sdiff.mp hq
          exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun r => b (r ▸ qx), d qx⟩, qN⟩
        · rw [← union_sdiff_of_subset (info (mem_coe.mp hx)).1,
            ← union_sdiff_of_subset (info (mem_coe.mp hy)).1]
          exact congrArg (N ∪ ·) r
      · rw [nonpos_iff_eq_zero, card_eq_zero]
        refine eq_empty_of_forall_notMem fun x hx => i3 ?_
        obtain ⟨a, _, _, e⟩ := info hx
        rw [← e, ← N3]; exact card_le_card a
    have c1 := card_le_card s
    have c2 := card_union_le ((S.biUnion fun e => F.filter fun x => Disjoint e x) ∪ B) A
    have c3 := card_union_le (S.biUnion fun e => F.filter fun x => Disjoint e x) B
    omega

def eins8Blatt (n i : ℕ) : ℕ :=
  max ((if 1 ≤ i then eins8F 2 (n-1) 2 2 (i-1) else 0) + (if 2 ≤ i then eins8F 1 (n-3) 1 2 (i-2) else 0))
    ((if 1 ≤ i then eins8F 3 (n-1) 3 2 (i-1) else 0) + (if 1 ≤ i then eins8F 3 (n-2) 3 2 (i-1) else 0))

theorem eins8_blatt (g : Eins8Graph V E) (e4 : E.card = 4) (deg : ∀ z, eins8Grad E z ≤ 2) {u : α}
    (blatt : eins8Grad E u = 1) (i : ℕ) : (eins8Cov V E i).card ≤ eins8Blatt V.card i := by
  obtain ⟨e, he⟩ := card_pos.mp (show 0 < (E.filter fun e => u ∈ e).card by
    change 0 < eins8Grad E u; omega)
  obtain ⟨eE, ue⟩ := mem_filter.mp he
  obtain ⟨_, _, _, _, hu⟩ := g.nachbarn u
  obtain ⟨z, _, ez⟩ := hu e eE ue
  have uz : ({z, u} : Finset α) ∈ E := by rw [pair_comm, ← ez]; exact eE
  have zV : z ∈ V := (g _ uz).2 (by simp)
  obtain ⟨N, NV, Nd, hN, hall⟩ := g.nachbarn z
  have uN : u ∈ N := by
    obtain ⟨v, hv, r⟩ := hall _ uz (by simp)
    have : u ∈ ({z, v} : Finset α) := by rw [← r]; simp
    rcases mem_insert.mp this with m | m
    · have := (g _ uz).1
      rw [m] at this; simp at this
    · rw [mem_singleton.mp m]; exact hv
  have ohne := eins8_ohne_card E z
  have fern := eins8_fern_card hall
  have summe : ∑ v ∈ N, eins8Grad E v ≤ 1 + (N.card - 1) * 2 := by
    rw [← add_sum_erase N _ uN, blatt, ← card_erase_of_mem uN]
    refine Nat.add_le_add_left ((sum_le_card_nsmul _ _ 2 fun v _ => deg v).trans ?_) _
    rw [nsmul_eq_mul, Nat.cast_id]
  have N1 : 1 ≤ N.card := card_pos.mpr ⟨u, uN⟩
  have N2 : N.card ≤ 2 := Nd ▸ deg z
  have zw := eins8_zweig (V := V) hN i
  have c1 : (V.erase z).card = V.card - 1 := card_erase_of_mem zV
  have c2 := eins8_rest_card zV NV
  have t1 (f a) (h : a ≤ (eins8Ohne E z).card) (j) :
      (eins8Cov (V.erase z) (eins8Ohne E z) j).card ≤ eins8F f (V.card - 1) a 2 j := by
    rw [← c1]
    exact eins8_F f j (g.ohne z) h fun v => (eins8_grad_mono (filter_subset _ _) v).trans (deg v)
  have t2 (f a) (h : a ≤ (eins8Fern E z N).card) (j) :
      (eins8Cov (V.erase z \ N) (eins8Fern E z N) j).card ≤
        eins8F f (V.card - 1 - N.card) a 2 j := by
    rw [← c2]
    exact eins8_F f j (g.fern z N) h fun v => (eins8_grad_mono (filter_subset _ _) v).trans (deg v)
  unfold eins8Blatt
  rcases (by omega : N.card = 2 ∨ N.card = 1) with c | c
  · refine le_max_of_le_left (zw.trans (Nat.add_le_add ?_ ?_))
    · split
      · exact t1 2 2 (by omega) _
      · exact le_rfl
    · rw [c] at t2 summe ⊢
      split
      · exact t2 1 1 (by omega) _
      · exact le_rfl
  · refine le_max_of_le_right (zw.trans (Nat.add_le_add ?_ ?_))
    · split
      · exact t1 3 3 (by omega) _
      · exact le_rfl
    · rw [c] at t2 summe ⊢
      split
      · exact t2 3 3 (by omega) _
      · exact le_rfl

/-- Six edges of degree at most two. -/
def eins8Sechs (n i : ℕ) : ℕ :=
  max (eins8F 6 n 6 1 i)
    (max ((if 1 ≤ i then eins8F 4 (n-1) 4 2 (i-1) else 0) +
        (if 2 ≤ i then eins8F 3 (n-3) 3 2 (i-2) else 0))
      ((if 1 ≤ i then eins8Blatt (n-1) (i-1) else 0) +
        (if 2 ≤ i then eins8F 2 (n-3) 2 2 (i-2) else 0)))

theorem eins8_sechs (g : Eins8Graph V E) (e6 : E.card = 6) (deg : ∀ z, eins8Grad E z ≤ 2) (i : ℕ) :
    (eins8Cov V E i).card ≤ eins8Sechs V.card i := by
  unfold eins8Sechs
  by_cases eins : ∀ z, eins8Grad E z ≤ 1
  · exact le_max_of_le_left (eins8_F 6 i g e6.ge eins)
  refine le_max_of_le_right ?_
  push Not at eins
  obtain ⟨z, hz⟩ := eins
  have dz : eins8Grad E z = 2 := le_antisymm (deg z) hz
  obtain ⟨N, NV, Nd, hN, hall⟩ := g.nachbarn z
  rw [dz] at Nd
  have zV : z ∈ V := by
    obtain ⟨e, he⟩ := card_pos.mp (show 0 < (E.filter fun e => z ∈ e).card by
      change 0 < eins8Grad E z; omega)
    exact (g e (mem_filter.mp he).1).2 (mem_filter.mp he).2
  have ohne := eins8_ohne_card E z
  have fern := eins8_fern_card hall
  have c1 : (V.erase z).card = V.card - 1 := card_erase_of_mem zV
  have c2 := eins8_rest_card zV NV
  have zw := eins8_zweig (V := V) hN i
  rw [Nd] at zw c2
  have dg (v) := (eins8_grad_mono (filter_subset (fun e => z ∉ e) E) v).trans (deg v)
  have t2 (f a) (h : a ≤ (eins8Fern E z N).card) (j) :
      (eins8Cov (V.erase z \ N) (eins8Fern E z N) j).card ≤ eins8F f (V.card - 3) a 2 j := by
    rw [show V.card - 3 = V.card - 1 - 2 by omega, ← c2]
    exact eins8_F f j (g.fern z N) h fun v => (eins8_grad_mono (filter_subset _ _) v).trans (deg v)
  by_cases f3 : 3 ≤ (eins8Fern E z N).card
  · refine le_max_of_le_left (zw.trans (Nat.add_le_add ?_ ?_))
    · split
      · rw [← c1]; exact eins8_F 4 _ (g.ohne z) (by omega) dg
      · exact le_rfl
    · split
      · exact t2 3 3 f3 _
      · exact le_rfl
  · obtain ⟨u, v, uv, rfl⟩ := card_eq_two.mp Nd
    rw [sum_pair uv] at fern
    have du := deg u
    have dv := deg v
    have uE : ({z, u} : Finset α) ∈ E := hN u (by simp)

    have blatt : eins8Grad (eins8Ohne E z) u = 1 := by
      have e : (E.filter fun e => u ∈ e) =
          insert {z, u} ((eins8Ohne E z).filter fun e => u ∈ e) := by
        ext e
        simp only [eins8Ohne, mem_filter, mem_insert]
        constructor
        · rintro ⟨eE, ue⟩
          by_cases ze : z ∈ e
          · left
            obtain ⟨w, _, r⟩ := hall e eE ze
            have : u ∈ ({z, w} : Finset α) := r ▸ ue
            rcases mem_insert.mp this with m | m
            · exact (ne_of_mem_erase (NV (show u ∈ {u, v} by simp)) m).elim
            · rw [r, mem_singleton.mp m]
          · exact .inr ⟨⟨eE, ze⟩, ue⟩
        · rintro (rfl | ⟨⟨eE, _⟩, ue⟩)
          · exact ⟨uE, by simp⟩
          · exact ⟨eE, ue⟩
      have cd := congrArg card e
      have nicht : ({z, u} : Finset α) ∉ (eins8Ohne E z).filter fun e => u ∈ e := fun m => by
        have m := (mem_filter.mp m).1
        exact (mem_filter.mp m).2 (by simp)
      rw [card_insert_of_notMem nicht] at cd
      change eins8Grad E u = eins8Grad (eins8Ohne E z) u + 1 at cd
      omega
    refine le_max_of_le_right (zw.trans (Nat.add_le_add ?_ ?_))
    · split
      · rw [← c1]; exact eins8_blatt (g.ohne z) (by omega) dg blatt _
      · exact le_rfl
    · split
      · exact t2 2 2 (by omega) _
      · exact le_rfl

/-- `p` disjoint edges. -/
def eins8Match (n p i : ℕ) : ℕ := eins8F p n p 1 i + 5 * p

theorem Eins8Fast.matching (h : Eins8Fast V G i F) (g : Eins8Graph V G) (EG : E ⊆ G)
    (dis : ∀ a ∈ E, ∀ b ∈ E, a ≠ b → Disjoint a b) : F.card ≤ eins8Match V.card E.card i := by
  refine (h.cov EG).trans (Nat.add_le_add_right (eins8_F _ i (fun e he => g e (EG he)) le_rfl
    fun z => card_le_one.mpr fun a ha b hb => ?_) _)
  obtain ⟨aE, za⟩ := mem_filter.mp ha
  obtain ⟨bE, zb⟩ := mem_filter.mp hb
  by_contra ne
  exact disjoint_left.mp (dis a aE b bE ne) za zb

/-- A triangle. -/
def eins8Drei (n i : ℕ) : ℕ :=
  (if 1 ≤ i then eins8F 1 (n-1) 1 1 (i-1) else 0) + (if 2 ≤ i then binom (n-3) (i-2) else 0) + 15

theorem Eins8Fast.dreieck (h : Eins8Fast V G i F) (g : Eins8Graph V G) {x y z : α} (xy : x ≠ y)
    (xz : x ≠ z) (yz : y ≠ z) (a : {x, y} ∈ G) (b : {x, z} ∈ G) (d : {y, z} ∈ G) :
    F.card ≤ eins8Drei V.card i := by
  let E : Finset (Finset α) := {{x, y}, {x, z}, {y, z}}
  have EG : E ⊆ G := by
    intro e he
    simp only [E, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> assumption
  have E3 : E.card ≤ 3 := card_le_three
  have xV := (g _ a).2 (show x ∈ {x, y} by simp)
  have NV : ({y, z} : Finset α) ⊆ V.erase x := by
    intro q hq
    refine mem_erase.mpr ⟨fun r => ?_, (g _ d).2 hq⟩
    subst r; simp [xy, xz] at hq
  have cN := card_pair yz
  have zw := eins8_zweig (V := V) (E := E) (z := x) (N := {y, z}) (fun v hv => by
    rcases mem_insert.mp hv with rfl | hv
    · simp [E]
    · rw [mem_singleton.mp hv]; simp [E]) i
  have c2 := eins8_rest_card xV NV
  rw [cN] at zw c2
  have rest : {{y, z}} ⊆ eins8Ohne E x := singleton_subset_iff.mpr
    (mem_filter.mpr ⟨by simp [E], by simp [xy, xz]⟩)
  have t1 (j) : (eins8Cov (V.erase x) (eins8Ohne E x) j).card ≤ eins8F 1 (V.card-1) 1 1 j := by
    refine (eins8_cov_anti rest j).trans ?_
    rw [← card_erase_of_mem xV]
    refine eins8_F 1 j (fun e he => ?_) (by simp) fun v => (card_filter_le _ _).trans (by simp)
    rw [mem_singleton.mp he]
    exact ⟨cN, NV⟩
  have t2 (j) := eins8_cov_binom (V.erase x \ {y, z}) (eins8Fern E x {y, z}) j
  rw [c2, show V.card - 1 - 2 = V.card - 3 by omega] at t2
  refine (h.cov EG).trans (Nat.add_le_add (zw.trans (Nat.add_le_add ?_ ?_)) (by omega))
  · split
    · exact t1 _
    · exact le_rfl
  · split
    · exact t2 _
    · exact le_rfl

def eins8B2 (i : ℕ) : ℕ := eins8F 2 20 2 2 i + 10
def eins8B4 (i : ℕ) : ℕ :=
  max (eins8F 4 21 4 2 i + 20) (15 + (if 3 ≤ i then binom 17 (i-3) else 0) + eins8B2 (i-1))
def eins8B6 (i : ℕ) : ℕ :=
  max (eins8Sechs 22 i + 30) (15 + (if 3 ≤ i then binom 18 (i-3) else 0) + eins8B4 (i-1))

theorem Eins8Fast.b2 (h : Eins8Fast V G i F) (g : Eins8Graph V G) (v : V.card = 20)
    (e : 2 ≤ G.card) : F.card ≤ eins8B2 i := by
  obtain ⟨E, EG, E2⟩ := exists_subset_card_eq e
  have := eins8_F 2 (e := 2) (D := 2) i (fun e he => g e (EG he)) E2.ge
    fun z => (card_filter_le _ _).trans E2.le
  have := h.cov EG
  rw [v] at *
  unfold eins8B2
  omega

theorem Eins8Graph.drei (g : Eins8Graph V G) {z : α} (big : 2 < eins8Grad G z) :
    z ∈ V ∧ ∃ N ⊆ V.erase z, N.card = 3 ∧ ∀ v ∈ N, {z, v} ∈ G := by
  obtain ⟨N, NV, Nd, hN, _⟩ := g.nachbarn z
  obtain ⟨M, MN, M3⟩ := exists_subset_card_eq (show 3 ≤ N.card by omega)
  obtain ⟨e, he⟩ := card_pos.mp (show 0 < (G.filter fun e => z ∈ e).card by
    change 0 < eins8Grad G z; omega)
  exact ⟨(g e (mem_filter.mp he).1).2 (mem_filter.mp he).2, M, MN.trans NV, M3,
    fun v hv => hN v (MN hv)⟩

theorem Eins8Fast.b4 (h : Eins8Fast V G i F) (g : Eins8Graph V G) (v : V.card = 21)
    (e : 4 ≤ G.card) (e' : ∀ a, 2 ≤ (eins8Ohne G a).card) : F.card ≤ eins8B4 i := by
  unfold eins8B4
  by_cases big : ∃ z, 2 < eins8Grad G z
  · obtain ⟨z, big⟩ := big
    obtain ⟨zV, N, NV, N3, hN⟩ := g.drei big
    obtain ⟨F', h', le⟩ := h.stern zV NV N3 hN
    have := h'.b2 (g.ohne z) (by rw [card_erase_of_mem zV, v]) (e' z)
    rw [v] at le
    exact le_max_of_le_right (le.trans (Nat.add_le_add_left this _))
  · push Not at big
    obtain ⟨E, EG, E4⟩ := exists_subset_card_eq e
    have := eins8_F 4 (e := 4) (D := 2) i (fun e he => g e (EG he)) E4.ge
      fun z => (eins8_grad_mono EG z).trans (big z)
    have := h.cov EG
    rw [v] at *
    exact le_max_of_le_left (by omega)

theorem Eins8Fast.b6 (h : Eins8Fast V G i F) (g : Eins8Graph V G) (v : V.card = 22)
    (e : 6 ≤ G.card) (e' : ∀ a, 4 ≤ (eins8Ohne G a).card)
    (e'' : ∀ a b, 2 ≤ (eins8Ohne (eins8Ohne G a) b).card) : F.card ≤ eins8B6 i := by
  unfold eins8B6
  by_cases big : ∃ z, 2 < eins8Grad G z
  · obtain ⟨z, big⟩ := big
    obtain ⟨zV, N, NV, N3, hN⟩ := g.drei big
    obtain ⟨F', h', le⟩ := h.stern zV NV N3 hN
    have := h'.b4 (g.ohne z) (by rw [card_erase_of_mem zV, v]) (e' z) (e'' z)
    rw [v] at le
    exact le_max_of_le_right (le.trans (Nat.add_le_add_left this _))
  · push Not at big
    obtain ⟨E, EG, E6⟩ := exists_subset_card_eq e
    have := eins8_sechs (fun e he => g e (EG he)) E6
      (fun z => (eins8_grad_mono EG z).trans (big z)) i
    have := h.cov EG
    rw [v] at *
    exact le_max_of_le_left (by omega)

end

theorem eins8_tabelle : [3,4,5,7,8,9,10].map eins8B6 =
    [42,91,529,10711,31179,70483,126447] := by decide +kernel

end Kern
