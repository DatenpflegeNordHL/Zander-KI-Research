/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.Zwei8e

open Finset
namespace Kern

section
variable {α : Type*} [DecidableEq α] {E : Finset (Finset α)} {R : Finset α}

theorem zwei8_rest (E15 : E.card ≤ 15) {V : Finset α} (X : Finset (Finset α)) (XE : X ⊆ E)
    (aus : ∀ e ∈ X, ¬ e ⊆ V) : (E.filter fun e => e ⊆ V).card + X.card ≤ 15 := by
  rw [← card_union_of_disjoint (disjoint_left.mpr fun e he hx => aus e hx (mem_filter.mp he).2)]
  exact (card_le_card (union_subset (filter_subset _ _) XE)).trans E15

theorem zwei8_plus (two : ∀ e ∈ E, e.card = 2)
    (no8 : ∀ S ⊆ R, S.card = 8 → ∃ e ∈ E, e ⊆ S) {V : Finset α} (VR : V ⊆ R) {v : α} (vR : v ∈ R)
    (vV : v ∉ V) (few : (E.filter fun e => e ⊆ V).card < zwei8_turan 6 V.card)
    (nach : ∀ e ∈ E, v ∈ e → ∃ q ∈ e, q ≠ v ∧ q ∉ V) : False := by
  obtain ⟨S, SV, S7, free⟩ := zwei8_unabhaengig E two 6 V few
  obtain ⟨e, he, s⟩ := no8 (insert v S) (insert_subset vR (SV.trans VR))
    (by rw [card_insert_of_notMem fun m => vV (SV m), S7])
  by_cases ve : v ∈ e
  · obtain ⟨q, qe, qv, qV⟩ := nach e he ve
    exact qV (SV ((mem_insert.mp (s qe)).resolve_left qv))
  · exact free e he fun q qe => (mem_insert.mp (s qe)).resolve_left fun h => ve (h ▸ qe)

theorem zwei8_grad2 (R18 : R.card = 18) (E15 : E.card ≤ 15) (two : ∀ e ∈ E, e.card = 2)
    (no8 : ∀ S ⊆ R, S.card = 8 → ∃ e ∈ E, e ⊆ S) {v : α} (vR : v ∈ R) :
    (E.filter fun e => v ∈ e).card ≤ 2 := by
  by_contra! big
  have a := zwei8_rest E15 (V := R.erase v) (E.filter fun e => v ∈ e) (filter_subset _ _)
    fun e he s => notMem_erase v R (s (mem_filter.mp he).2)
  obtain ⟨S, SV, S8, free⟩ := zwei8_unabhaengig E two 7 (R.erase v) (by
    rw [card_erase_of_mem vR, R18]
    exact lt_of_le_of_lt (show _ ≤ 12 by omega) (by decide))
  obtain ⟨e, he, s⟩ := no8 S (SV.trans (erase_subset _ _)) S8
  exact free e he s

theorem zwei8_grad1 (R18 : R.card = 18) (E15 : E.card ≤ 15) (two : ∀ e ∈ E, e.card = 2)
    (no8 : ∀ S ⊆ R, S.card = 8 → ∃ e ∈ E, e ⊆ S) {v : α} (vR : v ∈ R) : ∃ e ∈ E, v ∈ e := by
  by_contra! none
  refine zwei8_plus two no8 (erase_subset v R) vR (notMem_erase _ _) ?_
    fun e he ve => (none e he ve).elim
  rw [card_erase_of_mem vR, R18]
  exact lt_of_le_of_lt ((card_filter_le _ _).trans E15) (by decide)

theorem zwei8_weg (R18 : R.card = 18) (E15 : E.card ≤ 15) (two : ∀ e ∈ E, e.card = 2)
    (no8 : ∀ S ⊆ R, S.card = 8 → ∃ e ∈ E, e ⊆ S) {a a' b b' : α} (aR : a ∈ R) (aR' : a' ∈ R)
    (bR : b ∈ R) (ab : a ≠ b) (aa : a ≠ a') (ba : b ≠ a') (ab' : a ≠ b')
    (e1 : {a, a'} ∈ E) (e2 : {a, b} ∈ E) (e3 : {b, b'} ∈ E) : a' = b' := by
  by_contra ne
  have inj {x y z : α} (xy : x ≠ y) (e : ({x, y} : Finset α) = {x, z}) : y = z := by
    have : y ∈ ({x, z} : Finset α) := by rw [← e]; simp
    simpa [xy.symm] using this
  have n12 : ({a, a'} : Finset α) ≠ {a, b} := fun e => ba (inj aa e).symm

  have ka (e) (he : e ∈ E) (ae : a ∈ e) : e = {a, a'} ∨ e = {a, b} := by
    by_contra! n
    have sub : ({{a, a'}, {a, b}, e} : Finset (Finset α)) ⊆ E.filter fun e => a ∈ e := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨e1, by simp⟩
      · exact mem_filter.mpr ⟨e2, by simp⟩
      · exact mem_filter.mpr ⟨he, ae⟩
    have := (card_le_card sub).trans (zwei8_grad2 R18 E15 two no8 aR)
    rw [card_insert_of_notMem (by simp [n12, n.1.symm]), card_pair n.2.symm] at this
    omega

  have ka' (e) (he : e ∈ E) (ae : a' ∈ e) : e = {a, a'} := by
    by_contra n
    have V : (R \ {a, a', b}).card = 15 := by
      rw [card_sdiff_of_subset (insert_subset aR (insert_subset aR' (singleton_subset_iff.mpr bR))),
        R18, card_insert_of_notMem (by simp [aa, ab]), card_pair ba.symm]
    refine zwei8_plus two no8 (V := R \ {a, a', b}) sdiff_subset aR (by simp) ?_ fun f hf af => ?_
    · have := zwei8_rest E15 (V := R \ {a, a', b}) {{a, a'}, {a, b}, {b, b'}, e} (by
          intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption) (by
          intro x hx s
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact (mem_sdiff.mp (s (mem_insert_self a _))).2 (by simp)
          · exact (mem_sdiff.mp (s (mem_insert_self a _))).2 (by simp)
          · exact (mem_sdiff.mp (s (mem_insert_self b _))).2 (by simp)
          · exact (mem_sdiff.mp (s ae)).2 (by simp))
      have n13 : ({a, a'} : Finset α) ≠ {b, b'} := fun e => by
        have : a ∈ ({b, b'} : Finset α) := e ▸ mem_insert_self a _
        simp [ab, ab'] at this
      have n23 : ({a, b} : Finset α) ≠ {b, b'} := fun e => by
        have : a ∈ ({b, b'} : Finset α) := e ▸ mem_insert_self a _
        simp [ab, ab'] at this
      have n24 : ({a, b} : Finset α) ≠ e := fun h => by
        rw [← h] at ae; simp [aa.symm, ba.symm] at ae
      have n34 : ({b, b'} : Finset α) ≠ e := fun h => by
        rw [← h] at ae; simp [ne, ba.symm] at ae
      rw [card_insert_of_notMem (by simp [n12, n13, Ne.symm n]),
        card_insert_of_notMem (by simp [n23, n24]), card_pair n34] at this
      rw [V]
      exact lt_of_le_of_lt (show _ ≤ 11 by omega) (by decide)
    · rcases ka f hf af with rfl | rfl
      · exact ⟨a', by simp, aa.symm, by simp⟩
      · exact ⟨b, by simp, ab.symm, by simp⟩
  have V : (R \ {a, a'}).card = 16 := by
    rw [card_sdiff_of_subset (insert_subset aR (singleton_subset_iff.mpr aR')), R18, card_pair aa]
  refine zwei8_plus two no8 (V := R \ {a, a'}) sdiff_subset aR' (by simp) ?_ fun f hf af => ?_
  · have := zwei8_rest E15 (V := R \ {a, a'}) {{a, a'}, {a, b}} (insert_subset e1
      (singleton_subset_iff.mpr e2)) (by
        intro x hx s
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact (mem_sdiff.mp (s (mem_insert_self a _))).2 (by simp)
        · exact (mem_sdiff.mp (s (mem_insert_self a _))).2 (by simp))
    rw [card_pair n12] at this
    rw [V]
    exact lt_of_le_of_lt (show _ ≤ 13 by omega) (by decide)
  · rw [ka' f hf af]
    exact ⟨a, by simp, aa, by simp⟩

theorem zwei8_wechsel (R18 : R.card = 18) {G : Finset (Finset α)} (G14 : G.card ≤ 14)
    (two : ∀ e ∈ G, e.card = 2) (GR : ∀ e ∈ G, e ⊆ R) {m : Finset α} (mR : m ⊆ R)
    (no8 : ∀ a ∈ m, ∀ b ∈ m, a ≠ b → ∀ S ⊆ R, S.card = 8 → ∃ e ∈ insert {a, b} G, e ⊆ S) :
    m.card < 4 := by
  by_contra! m4
  have two' {a b : α} (ab : a ≠ b) : ∀ e ∈ insert {a, b} G, e.card = 2 := fun e he => by
    rcases mem_insert.mp he with rfl | he
    · exact card_pair ab
    · exact two e he
  have E15 (a b : α) : (insert ({a, b} : Finset α) G).card ≤ 15 :=
    (card_insert_le _ _).trans (by omega)

  have nb (a) (ha : a ∈ m) : ∃ a' ∈ R, a ≠ a' ∧ {a, a'} ∈ G := by
    obtain ⟨b, hb, d, hd, bd⟩ := one_lt_card.mp (show 1 < (m.erase a).card by
      rw [card_erase_of_mem ha]; omega)
    obtain ⟨e, he, ae⟩ := zwei8_grad1 R18 (E15 b d) (two' bd)
      (no8 b (mem_of_mem_erase hb) d (mem_of_mem_erase hd) bd) (mR ha)
    have eG : e ∈ G := by
      rcases mem_insert.mp he with rfl | he
      · rcases mem_insert.mp ae with r | r
        · exact (ne_of_mem_erase hb r.symm).elim
        · exact (ne_of_mem_erase hd (mem_singleton.mp r).symm).elim
      · exact he
    obtain ⟨a', h'⟩ := card_eq_one.mp (show (e.erase a).card = 1 by
      rw [card_erase_of_mem ae, two e eG])
    have m' : a' ∈ e.erase a := by simp [h']
    exact ⟨a', GR e eG (mem_of_mem_erase m'), (ne_of_mem_erase m').symm, by
      rw [← h', insert_erase ae]; exact eG⟩
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < m.card by omega)
  obtain ⟨a', aR', aa, ea⟩ := nb a ha

  have gleich (b) (hb : b ∈ m) (ba : b ≠ a) (ba' : b ≠ a') : {b, a'} ∈ G := by
    obtain ⟨b', bR', bb, eb⟩ := nb b hb
    by_cases ab' : a = b'
    · subst ab'

      obtain ⟨d, hd⟩ := card_pos.mp (show 0 < (((m.erase a).erase b).erase a').card by
        have := card_erase_of_mem ha
        have := card_erase_of_mem (mem_erase.mpr ⟨ba, hb⟩)
        have := pred_card_le_card_erase (s := (m.erase a).erase b) (a := a')
        omega)
      have da' := ne_of_mem_erase hd
      have db := ne_of_mem_erase (mem_of_mem_erase hd)
      have da := ne_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hd))
      have dm := mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hd))
      have := zwei8_grad2 R18 (E15 a d) (two' da.symm) (no8 a ha d dm da.symm) (mR ha)
      have inj {x y : α} (xa : a ≠ x) (e : ({a, x} : Finset α) = {a, y}) : x = y := by
        have : x ∈ ({a, y} : Finset α) := by rw [← e]; simp
        simpa [xa.symm] using this
      have sub : ({{a, d}, {a, a'}, {a, b}} : Finset (Finset α)) ⊆
          (insert {a, d} G).filter fun e => a ∈ e := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨mem_insert_self _ _, by simp⟩
        · exact mem_filter.mpr ⟨mem_insert_of_mem ea, by simp⟩
        · exact mem_filter.mpr ⟨mem_insert_of_mem (by rw [pair_comm]; exact eb), by simp⟩
      have t := (card_le_card sub).trans this
      rw [card_insert_of_notMem, card_pair fun e => ba' (inj aa e).symm] at t
      · omega
      · intro x
        rcases mem_insert.mp x with e | e
        · exact da' (inj da.symm e)
        · exact db (inj da.symm (mem_singleton.mp e))
    · have := zwei8_weg R18 (E15 a b) (two' ba.symm) (no8 a ha b hb ba.symm) (mR ha) aR' (mR hb)
        ba.symm aa ba' ab' (mem_insert_of_mem ea) (mem_insert_self _ _) (mem_insert_of_mem eb)
      rwa [this]
  -- then a' has three neighbours
  obtain ⟨b, hb, d, hd, bd⟩ := one_lt_card.mp (show 1 < ((m.erase a).erase a').card by
    have := card_erase_of_mem ha
    have := pred_card_le_card_erase (s := m.erase a) (a := a')
    omega)
  have ba' := ne_of_mem_erase hb
  have da' := ne_of_mem_erase hd
  have ba := ne_of_mem_erase (mem_of_mem_erase hb)
  have da := ne_of_mem_erase (mem_of_mem_erase hd)
  have bm := mem_of_mem_erase (mem_of_mem_erase hb)
  have dm := mem_of_mem_erase (mem_of_mem_erase hd)
  have := zwei8_grad2 R18 (E15 a b) (two' ba.symm) (no8 a ha b bm ba.symm) aR'
  have inj {x y : α} (xa : x ≠ a') (e : ({x, a'} : Finset α) = {y, a'}) : x = y := by
    have : x ∈ ({y, a'} : Finset α) := by rw [← e]; simp
    simpa [xa] using this
  have sub : ({{a, a'}, {b, a'}, {d, a'}} : Finset (Finset α)) ⊆
      (insert {a, b} G).filter fun e => a' ∈ e := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact mem_filter.mpr ⟨mem_insert_of_mem ea, by simp⟩
    · exact mem_filter.mpr ⟨mem_insert_of_mem (gleich b bm ba ba'), by simp⟩
    · exact mem_filter.mpr ⟨mem_insert_of_mem (gleich d dm da da'), by simp⟩
  have t := (card_le_card sub).trans this
  rw [card_insert_of_notMem, card_pair fun e => bd (inj ba' e)] at t
  · omega
  · intro x
    rcases mem_insert.mp x with e | e
    · exact ba (inj aa e).symm
    · exact da (inj aa (mem_singleton.mp e)).symm

end

/-! ### The local system -/

structure Zwei8Lok {k : ℕ} (g : Finset (Fin 22) → Fin k) (C : Finset (Fin k)) (A B : Fin k)
    (R : Finset (Fin 22)) : Prop where
  R18 : R.card = 18
  C3 : C.card = 3
  schmal : ∀ t ∈ C, ¬ Sechs g t fun S => S ⊆ R ∧ (S.card = 2 ∨ S.card = 4 ∨ S.card = 6)
  r1 : ∀ U ⊆ R, U.card = 2 → g U ∉ C → g U = A ∨ g U = B
  r2 : ∀ T ⊆ R, T.card = 4 → g T ∉ C → (∀ U ⊆ T, U.card = 2 → g U = A) → g T = B
  r2' : ∀ T ⊆ R, T.card = 4 → g T ∉ C → (∀ U ⊆ T, U.card = 2 → g U = B) → g T = A
  r3 : ∀ S ⊆ R, S.card = 6 → Sechs g A (fun T => T ⊂ S ∧ (T.card = 2 ∨ T.card = 4)) →
    Sechs g B (fun T => T ⊂ S ∧ (T.card = 2 ∨ T.card = 4)) → g S ∈ C

section
variable {k : ℕ} {g : Finset (Fin 22) → Fin k} {C : Finset (Fin k)} {A B : Fin k}
  {R : Finset (Fin 22)}

/-- One exception. -/
def Zwei8Aus (g : Finset (Fin 22) → Fin k) (C : Finset (Fin k)) (R S : Finset (Fin 22)) : Prop :=
  (S ⊆ R ∧ (S.card = 2 ∨ S.card = 4 ∨ S.card = 6)) ∧ g S ∈ C

theorem Zwei8Lok.neuner (z : Zwei8Lok g C A B R) {Y : Finset (Fin 22)} (YR : Y ⊆ R) (Y9 : Y.card = 9)
    {x y : Fin 22} (xY : x ∈ Y) (yY : y ∈ Y) (xy : x ≠ y)
    (alle : ∀ T ⊆ Y, Zwei8Aus g C R T → x ∈ T ∧ y ∈ T) :
    ∃ S ⊆ Y, S.card = 6 ∧ Zwei8Aus g C R S := by
  obtain ⟨S, SY, S6, a, b⟩ := zwei8_sechser g (a := A) (b := B) Y9 xY yY xy
    (fun U UY U2 n => z.r1 U (UY.trans YR) U2 fun m =>
      n (alle U UY ⟨⟨UY.trans YR, .inl U2⟩, m⟩))
    (fun T TY T4 n mono => z.r2 T (TY.trans YR) T4 (fun m =>
      n (alle T TY ⟨⟨TY.trans YR, .inr (.inl T4)⟩, m⟩)) mono)
    (fun T TY T4 n mono => z.r2' T (TY.trans YR) T4 (fun m =>
      n (alle T TY ⟨⟨TY.trans YR, .inr (.inl T4)⟩, m⟩)) mono)
  exact ⟨S, SY, S6, ⟨SY.trans YR, .inr (.inr S6)⟩, z.r3 S (SY.trans YR) S6 a b⟩

theorem Zwei8Lok.anti (z : Zwei8Lok g C A B R) (F : Finset (Finset (Fin 22)))
    (hF : ∀ S ∈ F, Zwei8Aus g C R S) (an : ∀ S ∈ F, ∀ T ∈ F, S ⊆ T → S = T) : F.card ≤ 15 := by
  have := card_le_mul_card_image_of_maps_to (s := F) (t := C) (f := g) (fun S hS => (hF S hS).2) 5
    fun t ht => by
      by_contra! big
      obtain ⟨E, sub, six⟩ := exists_subset_card_eq (show 6 ≤ _ from big)
      exact z.schmal t ht ⟨E, six, fun x hx => ⟨(mem_filter.mp (sub hx)).2,
        (hF x (mem_filter.mp (sub hx)).1).1⟩, fun x hx y hy ne s =>
          ne (an x (mem_filter.mp (sub hx)).1 y (mem_filter.mp (sub hy)).1 s)⟩
  rw [z.C3] at this
  exact this

/-- No eight points without a mark. -/
theorem Zwei8Lok.achter (z : Zwei8Lok g C A B R) {K : Finset (Finset (Fin 22))}
    (KA : ∀ x ∈ K, Zwei8Aus g C R x) (Kan : ∀ x ∈ K, ∀ y ∈ K, x ⊆ y → x = y)
    (unter : ∀ S, Zwei8Aus g C R S → ∃ x ∈ K, x ⊆ S) (p : Finset (Fin 22) → Finset (Fin 22))
    (hp : ∀ x ∈ K, p x ⊆ x ∧ (p x).card = 2) {S : Finset (Fin 22)} (SR : S ⊆ R) (S8 : S.card = 8)
    (frei : ∀ x ∈ K, ¬ p x ⊆ S) : False := by
  have K15 := z.anti K KA Kan

  have voll (Y) (YR : Y ⊆ R) (Y9 : Y.card = 9) : ∃ x ∈ K, x ⊆ Y := by
    by_contra! no
    obtain ⟨a, ha, b, hb, ab⟩ := one_lt_card.mp (show 1 < Y.card by omega)
    have nix (T) (TY : T ⊆ Y) : ¬ Zwei8Aus g C R T := fun h => by
      obtain ⟨x, hx, xT⟩ := unter T h
      exact no x hx (xT.trans TY)
    obtain ⟨E, EY, _, hE⟩ := z.neuner YR Y9 ha hb ab fun T TY h => (nix T TY h).elim
    exact nix E EY hE
  let O := R \ S
  have O10 : O.card = 10 := by
    change (R \ S).card = 10
    rw [card_sdiff_of_subset SR, z.R18, S8]
  have hO {o} (ho : o ∈ O) : o ∈ R ∧ o ∉ S := mem_sdiff.mp ho
  -- the reserved mark {o, v o}
  have res : ∀ o, ∃ x : Finset (Fin 22), ∃ v : Fin 22, o ∈ O →
      x ∈ K ∧ x ⊆ insert o S ∧ v ∈ S ∧ p x = {o, v} := by
    intro o
    by_cases ho : o ∈ O
    · obtain ⟨oR, oS⟩ := hO ho
      obtain ⟨x, hx, xY⟩ := voll (insert o S) (insert_subset oR SR)
        (by rw [card_insert_of_notMem oS, S8])
      obtain ⟨a, b⟩ := hp x hx
      have op : o ∈ p x := by
        by_contra n
        exact frei x hx fun q hq => (mem_insert.mp (xY (a hq))).resolve_left fun e => n (e ▸ hq)
      obtain ⟨v, hv⟩ := card_eq_one.mp (show ((p x).erase o).card = 1 by
        rw [card_erase_of_mem op, b])
      have vm : v ∈ (p x).erase o := by simp [hv]
      exact ⟨x, v, fun _ => ⟨hx, xY, (mem_insert.mp (xY (a (mem_of_mem_erase vm)))).resolve_left
        (ne_of_mem_erase vm), by rw [← hv, insert_erase op]⟩⟩
    · exact ⟨∅, o, fun h => (ho h).elim⟩
  choose m v hm using res
  have mpo {o} (ho : o ∈ O) : o ∈ p (m o) := by rw [(hm o ho).2.2.2]; simp
  have mpv {o} (ho : o ∈ O) : v o ∈ p (m o) := by rw [(hm o ho).2.2.2]; simp
  have ov {o} (ho : o ∈ O) : o ≠ v o := fun e => (hO ho).2 (e ▸ (hm o ho).2.2.1)
  have minj {o} (ho : o ∈ O) {o'} (ho' : o' ∈ O) (e : m o = m o') : o = o' := by
    have a : o ∈ insert o' S := by
      have a := (hp _ (hm o ho).1).1 (mpo ho)
      rw [e] at a
      exact (hm o' ho').2.1 a
    exact (mem_insert.mp a).resolve_right (hO ho).2

  let M := O.image m
  have MK : M ⊆ K := fun x hx => by
    obtain ⟨o, ho, rfl⟩ := mem_image.mp hx; exact (hm o ho).1
  have M10 : M.card = 10 := by
    rw [card_image_of_injOn fun a ha b hb e => minj (mem_coe.mp ha) (mem_coe.mp hb) e, O10]
  have str : ∀ x, ∃ r, x ∈ K → r ∈ p x ∧ r ∉ S := by
    intro x
    by_cases hx : x ∈ K
    · obtain ⟨r, a, b⟩ := not_subset.mp (frei x hx)
      exact ⟨r, fun _ => ⟨a, b⟩⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose r hr using str
  let U := O \ (K \ M).image r
  have UO : U ⊆ O := sdiff_subset
  have U20 : 20 ≤ K.card + U.card := by
    have a := le_card_sdiff ((K \ M).image r) O
    have b : ((K \ M).image r).card ≤ (K \ M).card := card_image_le
    rw [card_sdiff_of_subset MK, M10] at b
    have := card_le_card MK
    change O.card - _ ≤ U.card at a
    omega
  have nurM {x} (hx : x ∈ K) (sub : p x ⊆ S ∪ U) : ∃ o ∈ U, x = m o := by
    by_cases xM : x ∈ M
    · obtain ⟨o, ho, rfl⟩ := mem_image.mp xM
      exact ⟨o, (mem_union.mp (sub (mpo ho))).resolve_left (hO ho).2, rfl⟩
    · obtain ⟨a, b⟩ := hr x hx
      exact ((mem_sdiff.mp ((mem_union.mp (sub a)).resolve_left b)).2
        (mem_image_of_mem r (mem_sdiff.mpr ⟨hx, xM⟩))).elim
  have vinj {o} (ho : o ∈ U) {o'} (ho' : o' ∈ U) (e : v o = v o') : o = o' := by
    by_contra ne
    have vS := (hm o (UO ho)).2.2.1
    have oS := (hO (UO ho)).2
    have oS' := (hO (UO ho')).2
    obtain ⟨x, hx, xY⟩ := voll (insert o (insert o' (S.erase (v o))))
      (insert_subset (hO (UO ho)).1 (insert_subset (hO (UO ho')).1 ((erase_subset _ _).trans SR)))
      (by rw [card_insert_of_notMem fun h => (mem_insert.mp h).elim ne fun h =>
          oS (mem_of_mem_erase h), card_insert_of_notMem fun h => oS' (mem_of_mem_erase h),
          card_erase_of_mem vS, S8])
    have px := (hp x hx).1.trans xY
    obtain ⟨q, hq, rfl⟩ := nurM hx (px.trans (insert_subset (mem_union_right _ ho) (insert_subset
      (mem_union_right _ ho') ((erase_subset _ _).trans subset_union_left))))
    have q1 : q = o ∨ q = o' := by
      have := px (mpo (UO hq))
      simp only [mem_insert, mem_erase] at this
      rcases this with a | a | a
      · exact .inl a
      · exact .inr a
      · exact ((hO (UO hq)).2 a.2).elim
    have q2 : v q = v o := by rcases q1 with rfl | rfl <;> simp [e]
    have := px (mpv (UO hq))
    rw [q2] at this
    simp only [mem_insert, mem_erase] at this
    rcases this with a | a | a
    · exact oS (a ▸ vS)
    · exact oS' (a ▸ vS)
    · exact a.1 rfl

  have paar : ∀ i, ∃ E1 E2 : Finset (Fin 22), i ∈ U → E1 ≠ E2 ∧
      ∀ E, E = E1 ∨ E = E2 → Zwei8Aus g C R E ∧ E.card = 6 ∧ m i ⊆ E ∧
        ∀ x ∈ K, x ⊆ E → x = m i := by
    intro i
    by_cases hi : i ∈ U
    swap
    · exact ⟨∅, ∅, fun h => (hi h).elim⟩
    have iO := UO hi
    have ein (Y) (YR : Y ⊆ R) (Y9 : Y.card = 9) (iY : i ∈ Y) (vY : v i ∈ Y)
        (nur : ∀ x ∈ K, p x ⊆ Y → x = m i) : ∃ E ⊆ Y, Zwei8Aus g C R E ∧ E.card = 6 ∧ m i ⊆ E ∧
          ∀ x ∈ K, x ⊆ E → x = m i := by
      obtain ⟨E, EY, E6, hE⟩ := z.neuner YR Y9 iY vY (ov iO) fun T TY hT => by
        obtain ⟨x, hx, xT⟩ := unter T hT
        have e := nur x hx (((hp x hx).1.trans xT).trans TY)
        subst e
        exact ⟨xT ((hp _ hx).1 (mpo iO)), xT ((hp _ hx).1 (mpv iO))⟩
      obtain ⟨x, hx, xE⟩ := unter E hE
      have all (x) (hx : x ∈ K) (xE : x ⊆ E) : x = m i :=
        nur x hx (((hp x hx).1.trans xE).trans EY)
      exact ⟨E, EY, hE, E6, all x hx xE ▸ xE, all⟩
    obtain ⟨E1, E1Y, h1⟩ := ein (insert i S) (insert_subset (hO iO).1 SR)
      (by rw [card_insert_of_notMem (hO iO).2, S8]) (mem_insert_self _ _)
      (mem_insert_of_mem (hm i iO).2.2.1) fun x hx sub => by
        obtain ⟨o, ho, rfl⟩ := nurM hx (sub.trans (insert_subset (mem_union_right _ hi)
          subset_union_left))
        rw [(mem_insert.mp (sub (mpo (UO ho)))).resolve_right (hO (UO ho)).2]
    obtain ⟨J, JU, J4⟩ := exists_subset_card_eq (show 4 ≤ (U.erase i).card by
      rw [card_erase_of_mem hi]; omega)
    have JU' : J ⊆ U := JU.trans (erase_subset _ _)
    have iJ : i ∉ J := fun h => notMem_erase i U (JU h)
    have vJ : (J.image v).card = 4 := by
      rw [card_image_of_injOn fun a ha b hb e => vinj (JU' (mem_coe.mp ha)) (JU' (mem_coe.mp hb)) e,
        J4]
    have vJS : J.image v ⊆ S := fun q hq => by
      obtain ⟨o, ho, rfl⟩ := mem_image.mp hq; exact (hm o (UO (JU' ho))).2.2.1
    have S4 : (S \ J.image v).card = 4 := by rw [card_sdiff_of_subset vJS, S8, vJ]
    have dis : Disjoint (S \ J.image v) (insert i J) := disjoint_left.mpr fun q a b => by
      rcases mem_insert.mp b with rfl | b
      · exact (hO iO).2 (mem_sdiff.mp a).1
      · exact (hO (UO (JU' b))).2 (mem_sdiff.mp a).1
    have viJ : v i ∉ J.image v := fun h => by
      obtain ⟨o, ho, e⟩ := mem_image.mp h
      exact iJ (vinj (JU' ho) hi e ▸ ho)
    obtain ⟨E2, E2Y, h2⟩ := ein ((S \ J.image v) ∪ insert i J)
      (union_subset (sdiff_subset.trans SR) (insert_subset (hO iO).1 fun q hq =>
        (hO (UO (JU' hq))).1))
      (by rw [card_union_of_disjoint dis, S4, card_insert_of_notMem iJ, J4])
      (mem_union_right _ (mem_insert_self _ _))
      (mem_union_left _ (mem_sdiff.mpr ⟨(hm i iO).2.2.1, viJ⟩)) fun x hx sub => by
        obtain ⟨o, ho, rfl⟩ := nurM hx (sub.trans (union_subset_union sdiff_subset
          (insert_subset hi JU')))
        have a := (mem_union.mp (sub (mpo (UO ho)))).resolve_left fun h =>
          (hO (UO ho)).2 (mem_sdiff.mp h).1
        rcases mem_insert.mp a with rfl | a
        · rfl
        · have vS := (hm o (UO ho)).2.2.1
          rcases mem_union.mp (sub (mpv (UO ho))) with b | b
          · exact ((mem_sdiff.mp b).2 (mem_image_of_mem v a)).elim
          · exact ((hO (UO ((insert_subset hi JU') b))).2 vS).elim
    refine ⟨E1, E2, fun _ => ⟨fun e => ?_, fun E h => ?_⟩⟩
    · have sub : E1 ⊆ insert i (S \ J.image v) := fun q hq => by
        have a := E1Y hq
        have b := E2Y (e ▸ hq)
        rcases mem_insert.mp a with rfl | a
        · exact mem_insert_self _ _
        · refine mem_insert_of_mem ((mem_union.mp b).resolve_right fun b => ?_)
          exact (hO (UO ((insert_subset hi JU') b))).2 a
      have := (card_le_card sub).trans (card_insert_le _ _)
      rw [h1.2.1, S4] at this
      omega
    · rcases h with rfl | rfl
      · exact h1
      · exact h2
  choose E1 E2 hE using paar
  -- the large antichain
  let F := (K \ U.image m) ∪ (U.image E1 ∪ U.image E2)
  have inE {S} (hS : S ∈ U.image E1 ∪ U.image E2) : ∃ i ∈ U, Zwei8Aus g C R S ∧ S.card = 6 ∧
      m i ⊆ S ∧ ∀ x ∈ K, x ⊆ S → x = m i := by
    rcases mem_union.mp hS with h | h <;> obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    · exact ⟨i, hi, (hE i hi).2 _ (.inl rfl)⟩
    · exact ⟨i, hi, (hE i hi).2 _ (.inr rfl)⟩
  have fremd {x S} (hx : x ∈ K \ U.image m) (hS : S ∈ U.image E1 ∪ U.image E2) :
      ¬ x ⊆ S ∧ ¬ S ⊆ x := by
    obtain ⟨xK, no⟩ := mem_sdiff.mp hx
    obtain ⟨i, hi, _, _, a, b⟩ := inE hS
    exact ⟨fun s => no (b x xK s ▸ mem_image_of_mem m hi), fun s => no
      (Kan _ (hm i (UO hi)).1 x xK (a.trans s) ▸ mem_image_of_mem m hi)⟩
  have F15 := z.anti F (fun S hS => by
      rcases mem_union.mp hS with h | h
      · exact KA S (mem_sdiff.mp h).1
      · obtain ⟨_, _, h, _⟩ := inE h; exact h) fun S hS T hT s => by
    rcases mem_union.mp hS with h | h <;> rcases mem_union.mp hT with h' | h'
    · exact Kan S (mem_sdiff.mp h).1 T (mem_sdiff.mp h').1 s
    · exact ((fremd h h').1 s).elim
    · exact ((fremd h' h).2 s).elim
    · obtain ⟨_, _, _, a, _⟩ := inE h
      obtain ⟨_, _, _, b, _⟩ := inE h'
      exact eq_of_subset_of_card_le s (by omega)
  have eind {i} (hi : i ∈ U) {j} (hj : j ∈ U) {E} (a : E = E1 i ∨ E = E2 i) (b : E = E1 j ∨ E = E2 j) :
      i = j := by
    have x := (hE i hi).2 E a
    have y := (hE j hj).2 E b
    exact minj (UO hi) (UO hj) (y.2.2.2 (m i) (hm i (UO hi)).1 x.2.2.1)
  have c1 : (U.image E1).card = U.card := card_image_of_injOn fun i hi j hj e =>
    eind (mem_coe.mp hi) (mem_coe.mp hj) (.inl rfl) (.inl e)
  have c2 : (U.image E2).card = U.card := card_image_of_injOn fun i hi j hj e =>
    eind (mem_coe.mp hi) (mem_coe.mp hj) (.inr rfl) (.inr e)
  have c3 : Disjoint (U.image E1) (U.image E2) := disjoint_left.mpr fun E a b => by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp a
    obtain ⟨j, hj, e⟩ := mem_image.mp b
    have := eind hi hj (.inl rfl) (.inr e.symm)
    subst this
    exact (hE i hi).1 e.symm
  have c4 : Disjoint (K \ U.image m) (U.image E1 ∪ U.image E2) := disjoint_left.mpr fun S a b =>
    (fremd a b).1 (Subset.refl _)
  have c5 : (U.image m).card = U.card := card_image_of_injOn fun i hi j hj e =>
    minj (UO (mem_coe.mp hi)) (UO (mem_coe.mp hj)) e
  have UK : U.image m ⊆ K := fun x hx => by
    obtain ⟨o, ho, rfl⟩ := mem_image.mp hx; exact (hm o (UO ho)).1
  have := card_le_card UK
  change ((K \ U.image m) ∪ (U.image E1 ∪ U.image E2)).card ≤ 15 at F15
  rw [card_union_of_disjoint c4, card_union_of_disjoint c3, c1, c2, card_sdiff_of_subset UK, c5]
    at F15
  omega

theorem Zwei8Lok.zehn (z : Zwei8Lok g C A B R) {W : Fin k} (WC : W ∈ C) :
    10 ≤ ((R.powersetCard 2).filter fun U => g U ∈ C ∧ g U ≠ W).card := by
  classical
  obtain ⟨K, KD, K5, Kan, unter⟩ := zwei8_minimal (c := g)
    ((univ : Finset (Finset (Fin 22))).filter fun x => Zwei8Aus g C R x) C
    (fun x hx => (mem_filter.mp hx).2.2) fun t ht s =>
      z.schmal t ht (s.mono fun x hx => (mem_filter.mp hx).2.1)
  have KA (x) (hx : x ∈ K) := (mem_filter.mp (KD hx)).2
  have unter' (S) (h : Zwei8Aus g C R S) := unter S (mem_filter.mpr ⟨mem_univ _, h⟩)
  rw [z.C3] at K5
  have K2 (x) (hx : x ∈ K) : 2 ≤ x.card := by have := (KA x hx).1.2; omega
  have : ∀ x : Finset (Fin 22), ∃ q : Finset (Fin 22), x ∈ K → q ⊆ x ∧ q.card = 2 := by
    intro x
    by_cases hx : x ∈ K
    · obtain ⟨q, a, b⟩ := exists_subset_card_eq (K2 x hx)
      exact ⟨q, fun _ => ⟨a, b⟩⟩
    · exact ⟨x, fun h => (hx h).elim⟩
  choose p hp using this
  have voll (p : Finset (Fin 22) → Finset (Fin 22)) (hp : ∀ x ∈ K, p x ⊆ x ∧ (p x).card = 2) (S)
      (SR : S ⊆ R) (S8 : S.card = 8) : ∃ x ∈ K, p x ⊆ S := by
    by_contra! no
    exact z.achter KA Kan unter' p hp SR S8 no
  have K15 : 15 ≤ K.card := by
    by_contra! few
    obtain ⟨S, SR, S8, free⟩ := zwei8_frei K K2 7 R (by
      rw [z.R18]; exact lt_of_lt_of_le few (by decide))
    obtain ⟨x, hx, s⟩ := voll p hp S SR S8

    obtain ⟨S, SR, S8, free⟩ := zwei8_unabhaengig (K.image p) (fun e he => by
      obtain ⟨y, hy, rfl⟩ := mem_image.mp he; exact (hp y hy).2) 7 R (by
      rw [z.R18]
      exact lt_of_lt_of_le (((card_filter_le _ _).trans card_image_le).trans_lt few) (by decide))
    obtain ⟨x, hx, s⟩ := voll p hp S SR S8
    exact free _ (mem_image_of_mem p hx) s

  have echt (y) (hy : y ∈ K) : y.card = 2 := by
    have lt := zwei8_wechsel z.R18 (G := (K.erase y).image p) (m := y)
      (card_image_le.trans (by rw [card_erase_of_mem hy]; omega))
      (fun e he => by
        obtain ⟨x, hx, rfl⟩ := mem_image.mp he; exact (hp x (mem_of_mem_erase hx)).2)
      (fun e he => by
        obtain ⟨x, hx, rfl⟩ := mem_image.mp he
        exact (hp x (mem_of_mem_erase hx)).1.trans (KA x (mem_of_mem_erase hx)).1.1)
      (KA y hy).1.1 fun a ha b hb ab S SR S8 => by
        obtain ⟨x, hx, s⟩ := voll (fun x => if x = y then {a, b} else p x) (fun x hx => by
          by_cases e : x = y
          · simp only [e, ite_true]
            exact ⟨insert_subset ha (singleton_subset_iff.mpr hb), card_pair ab⟩
          · simp only [e, ite_false]; exact hp x hx) S SR S8
        by_cases e : x = y
        · simp only [e, ite_true] at s
          exact ⟨_, mem_insert_self _ _, s⟩
        · simp only [e, ite_false] at s
          exact ⟨_, mem_insert_of_mem (mem_image_of_mem p (mem_erase.mpr ⟨e, hx⟩)), s⟩
    have := (KA y hy).1.2
    omega
  have W5 : (K.filter fun x => g x = W).card ≤ 5 := by
    by_contra! big
    exact z.schmal W WC (sechs_ebene (r := 2) big (fun x hx =>
      ⟨(mem_filter.mp hx).2, (KA x (mem_filter.mp hx).1).1⟩) fun x hx => echt x (mem_filter.mp hx).1)
  have split := card_filter_add_card_filter_not (s := K) (fun x => g x = W)
  refine (show 10 ≤ (K.filter fun x => ¬ g x = W).card by omega).trans (card_le_card fun x hx => ?_)
  obtain ⟨a, b⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(KA x a).1.1, echt x a⟩, (KA x a).2, b⟩

end

section
variable {k : ℕ} {c : Finset (Fin 22) → Fin k} {P L H : Finset (Fin k)} {A B : Fin k}

theorem Zwei8.zehnVierer (h : Zwei8 c P L H A B) {X : Finset (Fin 22)} (X2 : X.card = 2)
    (cX : c X ∉ L) :
    10 ≤ (((univ : Finset (Fin 22)).powersetCard 4).filter fun Q => c Q ∈ L ∩ H ∧ X ⊆ Q).card := by
  obtain ⟨Z, ZX, Z2, cZ⟩ := h.gegen X (by omega)
  obtain ⟨gl, WH⟩ := h.gleich X2 Z2 cX cZ
  have Zc : Zᶜ.card = 20 := by rw [card_compl, Fintype.card_fin, Z2]
  have oX : Offen X := offen_iff.mpr (by omega)
  have oZ : Offen Zᶜ := offen_iff.mpr (by omega)
  let g (S : Finset (Fin 22)) := c (X ∪ S)
  let R := (X ∪ Z)ᶜ
  have XR {S : Finset (Fin 22)} (SR : S ⊆ R) : Disjoint X S := disjoint_left.mpr fun q a b =>
    mem_compl.mp (SR b) (mem_union_left _ a)
  have cXS {S : Finset (Fin 22)} (SR : S ⊆ R) : (X ∪ S).card = 2 + S.card := by
    rw [card_union_of_disjoint (XR SR), X2]
  have mono {S T : Finset (Fin 22)} (SR : S ⊆ R) (s : X ∪ S ⊆ X ∪ T) : S ⊆ T := fun q hq =>
    (mem_union.mp (s (mem_union_right _ hq))).resolve_left fun m => disjoint_left.mp (XR SR) m hq

  have heb {t : Fin k} {Q Q' : Finset (Fin 22) → Prop} (s : Sechs g t Q)
      (hQ : ∀ S, Q S → S ⊆ R ∧ Q' (X ∪ S)) : Sechs c t Q' := by
    obtain ⟨F, F6, hF, an⟩ := s
    have FR (S) (hS : S ∈ F) := (hQ S (hF S hS).2).1
    refine ⟨F.image fun S => X ∪ S, ?_, fun x hx => ?_, fun x hx y hy ne s => ?_⟩
    · rw [card_image_of_injOn fun S hS T hT e => Subset.antisymm
        (mono (FR S hS) (Eq.subset e)) (mono (FR T hT) (Eq.subset e.symm)), F6]
    · obtain ⟨S, hS, rfl⟩ := mem_image.mp hx
      exact ⟨(hF S hS).1, (hQ S (hF S hS).2).2⟩
    · obtain ⟨S, hS, rfl⟩ := mem_image.mp (mem_coe.mp hx)
      obtain ⟨T, hT, rfl⟩ := mem_image.mp (mem_coe.mp hy)
      exact an hS hT (fun e => ne (by rw [e])) (mono (FR S hS) s)
  have WC : c X ∉ L ∩ H := fun m => cX (mem_inter.mp m).1

  have neu {S : Finset (Fin 22)} (n : g S ∉ insert (c X) (L ∩ H)) (nA : g S ≠ A) (nB : g S ≠ B) :
      c X ≠ g S ∧ g S ∉ L := by
    simp only [mem_insert, not_or] at n
    exact ⟨Ne.symm n.1, fun m => by
      rcases h.rest _ m with m | m | m
      · exact n.2 m
      · exact nA m
      · exact nB m⟩
  have N2 {S : Finset (Fin 22)} (oS : Offen (X ∪ S)) (n : g S ∉ L) : ∀ t ∈ ({c X, g S} : Finset _),
      t ∉ L ∧ ∃ x, Offen x ∧ c x = t ∧ x ⊆ X ∪ S := fun t ht => by
    rcases mem_insert.mp ht with rfl | ht
    · exact ⟨cX, X, oX, rfl, subset_union_left⟩
    · rw [mem_singleton.mp ht]; exact ⟨n, _, oS, rfl, Subset.refl _⟩
  have unterhalb {S T : Finset (Fin 22)} (SR : S ⊆ R) (T0 : 0 < T.card) (S6 : S.card ≤ 6)
      (TS : T ⊂ S) : T ⊆ R ∧ Offen (X ∪ T) ∧ X ∪ T ⊂ X ∪ S := by
    have TR := TS.subset.trans SR
    have lt := card_lt_card TS
    exact ⟨TR, offen_iff.mpr (by rw [cXS TR]; omega), Finset.ssubset_iff_subset_ne.mpr
      ⟨union_subset_union (Subset.refl _) TS.subset, fun e => by
        have := congrArg card e
        rw [cXS TR, cXS SR] at this; omega⟩⟩
  have vierer {A B : Fin k} (h : Zwei8 c P L H A B) (T) (TR : T ⊆ R) (T4 : T.card = 4)
      (n : g T ∉ insert (c X) (L ∩ H)) (mo : ∀ U ⊆ T, U.card = 2 → g U = A) : g T = B := by
    have oT : Offen (X ∪ T) := offen_iff.mpr (by rw [cXS TR]; omega)
    have six : Sechs c A fun x => Offen x ∧ x ⊂ X ∪ T :=
      heb (Q := fun U => U ⊂ T ∧ U.card = 2) (sechs_ebene (F := T.powersetCard 2) (r := 2)
        (by rw [card_powersetCard, T4]; decide) (fun U hU => by
          obtain ⟨a, b⟩ := mem_powersetCard.mp hU
          exact ⟨mo U a b, Finset.ssubset_iff_subset_ne.mpr
            ⟨a, fun e => by rw [e] at b; omega⟩, b⟩) fun U hU => (mem_powersetCard.mp hU).2)
        fun U ⟨a, b⟩ => unterhalb TR (by omega) (by omega) a
    have nA : g T ≠ A := h.st.gesperrt h.AL six oT (Subset.refl _)
    by_contra nB
    simp only [mem_insert, not_or] at n
    have nL : g T ∉ L := fun m => by
      rcases h.rest _ m with m | m | m
      · exact n.2 m
      · exact nA m
      · exact nB m
    exact h.sperrA (X := X ∪ T) (n := 16) (by rw [cXS TR]; omega) six {c X, g T} (N2 oT nL)
      (by rw [card_pair (Ne.symm n.1)]) sieben16
  have lok : Zwei8Lok g (insert (c X) (L ∩ H)) A B R := {
    R18 := by
      change (X ∪ Z)ᶜ.card = 18
      rw [card_compl, Fintype.card_fin, card_union_of_disjoint ZX.symm, X2, Z2]
    C3 := by rw [card_insert_of_notMem WC, h.s2]
    schmal := fun t ht s => by
      have oS {S : Finset (Fin 22)} (hS : S ⊆ R ∧ (S.card = 2 ∨ S.card = 4 ∨ S.card = 6)) :
          Offen (X ∪ S) := offen_iff.mpr (by rw [cXS hS.1]; omega)
      rcases mem_insert.mp ht with rfl | ht
      · refine h.st.frei X Zᶜ oX oZ gl.symm (heb s fun S hS => ⟨hS.1, oS hS, ?_, ?_⟩)
        · exact Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left, fun e => by
            have := congrArg card e; rw [cXS hS.1] at this; omega⟩
        · refine Finset.ssubset_iff_subset_ne.mpr ⟨fun q hq => mem_compl.mpr fun qZ => ?_, fun e => by
            have := congrArg card e; rw [cXS hS.1] at this; omega⟩
          rcases mem_union.mp hq with m | m
          · exact disjoint_left.mp ZX qZ m
          · exact mem_compl.mp (hS.1 m) (mem_union_right _ qZ)
      · exact h.st.beide t (mem_inter.mp ht).1 (mem_inter.mp ht).2 (heb s fun S hS => ⟨hS.1, oS hS⟩)
    r1 := fun U UR U2 n => by
      simp only [mem_insert, not_or] at n
      have oU : Offen (X ∪ U) := offen_iff.mpr (by rw [cXS UR]; omega)
      have UL : g U ∈ L := by
        by_contra nL
        exact n.1 (h.viererregel X2 Z2 cX cZ (.inr gl) (Q := X ∪ U) (by rw [cXS UR, U2])
          subset_union_left (Subset.refl _) oU nL)
      exact (h.rest _ UL).resolve_left n.2
    r2 := vierer h
    r2' := vierer h.tausch
    r3 := fun S SR S6 sA sB => by
      by_contra n
      have oS : Offen (X ∪ S) := offen_iff.mpr (by rw [cXS SR]; omega)
      have mk {t : Fin k} (s : Sechs g t fun T => T ⊂ S ∧ (T.card = 2 ∨ T.card = 4)) :
          Sechs c t fun x => Offen x ∧ x ⊂ X ∪ S :=
        heb s fun T hT => unterhalb SR (by have := hT.2; omega) (by omega) hT.1
      obtain ⟨ne, nL⟩ := neu n (h.st.gesperrt h.AL (mk sA) oS (Subset.refl _))
        (h.st.gesperrt h.BL (mk sB) oS (Subset.refl _))
      exact h.sperrAB (X := X ∪ S) (n := 14) (by rw [cXS SR]; omega) (mk sA) (mk sB) {c X, g S}
        (N2 oS nL) (by rw [card_pair ne]) sechs14m }
  refine (lok.zehn (mem_insert_self _ _)).trans (card_le_card_of_injOn (fun U => X ∪ U)
    (fun U hU => ?_) fun U hU V hV e => ?_)
  · obtain ⟨a, b, n⟩ := mem_filter.mp (mem_coe.mp hU)
    obtain ⟨UR, U2⟩ := mem_powersetCard.mp a
    exact mem_coe.mpr (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by rw [cXS UR, U2]⟩,
      (mem_insert.mp b).resolve_left n, subset_union_left⟩)
  · have UR := (mem_powersetCard.mp (mem_filter.mp (mem_coe.mp hU)).1).1
    have VR := (mem_powersetCard.mp (mem_filter.mp (mem_coe.mp hV)).1).1
    exact Subset.antisymm (mono UR (Eq.subset e)) (mono VR (Eq.subset e.symm))

end

/-- **Two common colours.** -/
theorem acht22_zwei : Aus 8 22 4 4 2 := by
  intro k c P L H st p8 l4 h4 s2
  obtain ⟨A, B, h⟩ := Zwei8.aus st p8 l4 h4 s2
  obtain ⟨X, _, X2, cX⟩ := h.paar ∅ (by simp)
  obtain ⟨Y, YX, Y2, cY⟩ := h.paar X (by omega)
  have a := h.zehnVierer X2 cX
  have b := h.zehnVierer Y2 cY
  let F (X : Finset (Fin 22)) := ((univ : Finset (Fin 22)).powersetCard 4).filter fun Q =>
    c Q ∈ L ∩ H ∧ X ⊆ Q
  have mF {X Q} (hQ : Q ∈ F X) : Q.card = 4 ∧ c Q ∈ L ∩ H ∧ X ⊆ Q :=
    ⟨(mem_powersetCard.mp (mem_filter.mp hQ).1).2, (mem_filter.mp hQ).2⟩
  have m4 {Q} (hQ : Q ∈ F X ∪ F Y) : Q.card = 4 ∧ c Q ∈ L ∩ H := by
    rcases mem_union.mp hQ with m | m <;> exact ⟨(mF m).1, (mF m).2.1⟩
  have u := st.antikette (F X ∪ F Y) (fun Q hQ => ⟨offen_iff.mpr (by have := (m4 hQ).1; omega),
    (m4 hQ).2⟩) fun Q hQ Q' hQ' s => eq_of_subset_of_card_le s (by rw [(m4 hQ).1, (m4 hQ').1])
  have i : (F X ∩ F Y).card ≤ 1 := by
    refine card_le_one.mpr fun Q hQ Q' hQ' => ?_
    have key {Q} (hQ : Q ∈ F X ∩ F Y) : X ∪ Y = Q := by
      obtain ⟨m, n⟩ := mem_inter.mp hQ
      exact eq_of_subset_of_card_le (union_subset (mF m).2.2 (mF n).2.2) (by
        rw [(mF m).1, card_union_of_disjoint YX.symm, X2, Y2])
    rw [← key hQ, ← key hQ']
  have := card_union_add_card_inter (F X) (F Y)
  rw [s2] at u
  change 10 ≤ (F X).card at a
  change 10 ≤ (F Y).card at b
  omega

end Kern
