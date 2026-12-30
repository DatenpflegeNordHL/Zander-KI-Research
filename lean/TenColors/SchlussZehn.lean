/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.SchlussBasis

open Finset
namespace Kern
variable {d k : ℕ} {c : Finset (Fin d) → Fin k} {P L H : Finset (Fin k)}
  {X Y S W Z : Finset (Fin d)} {R B i : Fin k}

theorem ZweiU.rang (a : ZweiU c P L H W R B) (p : NeuU c H X)
    (col : i = B ∨ i = c X) (v : VerfU c L i S)
    {r : ℕ} (lo : 2 < r) (hi : r < S.card)
    (F : Finset (Finset (Fin d))) (inh : ∀ z ∈ F, c z = i ∧ X ⊆ z ∧ z ⊆ S ∧ z.card = r) :
    F.card ≤ 5 := by
  rcases col with rfl | rfl
  · have l := Or.resolve_left v (mem_sdiff.mp a.blau).2
    exact (a.o.anker a.blau).rang l hi F fun z hz => ⟨(inh z hz).1, (inh z hz).2.2⟩
  have x2 := p.zwei
  by_contra! h
  have six : Sechs c (c X) fun z => X ⊂ z ∧ z ⊂ S := by
    apply sechs_ebene (r := r) (show 6 ≤ F.card from h)
    · intro z hz
      obtain ⟨e, xz, zs, zr⟩ := inh z hz
      exact ⟨e, echt xz (by omega), echt zs (by omega)⟩
    · exact fun z hz => (inh z hz).2.2.2
  rcases v with alt | ⟨Y, sy, cy⟩
  · exact a.o.ganz.oben X trivial alt (six.mono fun _ hz => ⟨trivial, hz.1⟩)
  · exact a.o.ganz.frei X Y trivial trivial cy.symm
      (six.mono fun _ hz => ⟨trivial, hz.1, hz.2.trans_subset sy⟩)

theorem ZweiU.ausnahmen (a : ZweiU c P L H W R B) (p : NeuU c H X)
    (xs : X ⊆ S) (sw : S ⊆ W) (lo : 9 ≤ S.card) (hi : S.card ≤ 10)
    (F : Finset (Finset (Fin d))) (inh : ∀ z ∈ F, z ∈ band X S 8 ∧
      ¬ (VerfU c L B z ∧ VerfU c L (c X) z)) : F.card ≤ 5 := by
  rcases (a.farbe p xs sw hi).2.2.1 (by omega) with v | v
  · refine a.rang p (.inl rfl) v (by decide : 2 < 8) lo F ?_
    intro z hz
    obtain ⟨b, no⟩ := inh z hz
    obtain ⟨xz, zs, z8⟩ := mem_band.mp b
    have e := (a.farbe p xz (zs.trans sw) (by omega)).2.2.2 z8
    exact ⟨e.2 (fun l => no ⟨v.klein zs, l⟩), xz, zs, z8⟩
  · refine a.rang p (.inr rfl) v (by decide : 2 < 8) lo F ?_
    intro z hz
    obtain ⟨b, no⟩ := inh z hz
    obtain ⟨xz, zs, z8⟩ := mem_band.mp b
    have e := (a.farbe p xz (zs.trans sw) (by omega)).2.2.2 z8
    exact ⟨e.1 (fun l => no ⟨l, v.klein zs⟩), xz, zs, z8⟩

theorem ZweiU.fuenf_zehn (a : ZweiU c P L H W R B) (p : NeuU c H X) :
    AusfallGrenze c R X W 10 26 := by
  classical
  intro S hs F sub tot
  obtain ⟨xs, sw, s10⟩ := mem_band.mp hs
  have x2 := p.zwei
  let A := band X S 8
  let gut (z) := VerfU c L B z ∧ VerfU c L (c X) z
  have size : A.card = 28 := by unfold A; rw [card_band xs (by omega), s10, x2]; rfl
  have bad := a.ausnahmen p xs sw (by omega) s10.le (A.filter fun z => ¬ gut z)
    (fun _ hz => mem_filter.mp hz)
  have schranke (i) (col : i = B ∨ i = c X) :
      (F.filter fun z => c z = i).card ≤ 21 := by
    let D := F.filter fun z => c z = i
    let g (Y : Finset (Fin d)) := (D.filter (· ⊆ Y)).card
    have sum : ∑ Y ∈ A, g Y = D.card * 10 := by
      unfold g
      rw [count_swap A D (fun Y z => z ⊆ Y), ← smul_eq_mul, ← sum_const]
      refine sum_congr rfl ?_
      intro z hz
      obtain ⟨xz, zs, z5⟩ := mem_band.mp (sub (mem_filter.mp hz).1)
      have e : A.filter (z ⊆ ·) = band z S 8 := by
        ext Y
        simp only [A, mem_filter, mem_band]
        exact ⟨fun ⟨⟨_, b⟩, r⟩ => ⟨r, b⟩, fun ⟨r, b⟩ => ⟨⟨xz.trans r, b⟩, r⟩⟩
      rw [e, card_band zs (by omega), s10, z5]
      rfl
    have gut5 : ∑ Y ∈ A.filter gut, g Y ≤ (A.filter gut).card • (5 : ℕ) := by
      refine sum_le_card_nsmul _ _ 5 ?_
      intro Y hy
      obtain ⟨b, l⟩ := mem_filter.mp hy
      obtain ⟨_, _, y8⟩ := mem_band.mp b
      have v : VerfU c L i Y := col.elim (fun h => h.symm ▸ l.1) (fun h => h.symm ▸ l.2)
      refine a.rang p col v (by decide : 2 < 5) (by omega) _ ?_
      intro z hz
      obtain ⟨h, zy⟩ := mem_filter.mp hz
      obtain ⟨zf, eq⟩ := mem_filter.mp h
      obtain ⟨xz, _, z5⟩ := mem_band.mp (sub zf)
      exact ⟨eq, xz, zy, z5⟩
    have alle20 : ∑ Y ∈ A.filter (fun z => ¬ gut z), g Y ≤
        (A.filter (fun z => ¬ gut z)).card • (20 : ℕ) := by
      refine sum_le_card_nsmul _ _ 20 ?_
      intro Y hy
      obtain ⟨xy, _, y8⟩ := mem_band.mp (mem_filter.mp hy).1
      have e : (band X Y 5).card = 20 := by rw [card_band xy (by omega), y8, x2]; rfl
      rw [← e]
      refine card_le_card ?_
      intro z hz
      obtain ⟨h, zy⟩ := mem_filter.mp hz
      obtain ⟨xz, _, z5⟩ := mem_band.mp (sub (mem_filter.mp h).1)
      exact mem_band.mpr ⟨xz, zy, z5⟩
    rw [smul_eq_mul] at gut5 alle20
    have ges := Nat.add_le_add gut5 alle20
    rw [sum_filter_add_sum_filter_not, sum] at ges
    have := card_filter_add_card_filter_not (s := A) gut
    change D.card ≤ 21
    omega
  have f5 (i) (col : i = B ∨ i = c X) (v : VerfU c L i S) :
      (F.filter fun z => c z = i).card ≤ 5 := by
    refine a.rang p col v (by decide : 2 < 5) (by omega) _ ?_
    intro z hz
    obtain ⟨zf, eq⟩ := mem_filter.mp hz
    exact ⟨eq, mem_band.mp (sub zf)⟩
  have le : F.card ≤ (F.filter fun z => c z = B).card + (F.filter fun z => c z = c X).card := by
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro z hz
    obtain ⟨xz, zs, z5⟩ := mem_band.mp (sub hz)
    rcases (a.farbe p xz (zs.trans sw) (by omega)).2.1 z5 (tot z hz) with e | e
    · exact mem_union_left _ (mem_filter.mpr ⟨hz, e⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hz, e⟩)
  rcases (a.farbe p xs sw s10.le).2.2.1 (by omega) with l | l
  · have := f5 B (.inl rfl) l
    have := schranke (c X) (.inr rfl)
    omega
  · have := f5 (c X) (.inr rfl) l
    have := schranke B (.inl rfl)
    omega

end Kern
