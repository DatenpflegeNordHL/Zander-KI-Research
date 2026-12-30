/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.PreisAusfall
import TenColors.PreisInzidenz

open Finset
namespace Kern
variable {d k : ℕ} {c : Finset (Fin d) → Fin k} {P L H : Finset (Fin k)}
  {W : Finset (Fin d)} {t : Fin k}

theorem EinU.keine_21 (a : EinU c P L H W t) (w21 : W.card = 21) : False := by
  classical
  let A := (powersetCard 2 W).filter fun p => c p ≠ t
  let Z := powersetCard 5 W
  let B := Z.filter (PreisLebt c t)
  let T (p) := (band p W 3).filter fun z => c z ≠ t
  let g (p Y) := ((T p).filter (· ⊆ Y)).card
  have mA {p} : p ∈ A ↔ (p ⊆ W ∧ p.card = 2) ∧ c p ≠ t := by
    simp only [A, mem_filter, mem_powersetCard]
  have mZ {Y} : Y ∈ Z ↔ Y ⊆ W ∧ Y.card = 5 := mem_powersetCard
  have pos : 0 < A.card := by
    obtain ⟨S, sw, s4⟩ := exists_subset_card_eq (by omega : 4 ≤ W.card)
    obtain ⟨p, ps, p2, ne⟩ := a.vier sw s4
    exact card_pos.mpr ⟨p, mA.mpr ⟨⟨ps.trans sw, p2⟩, ne⟩⟩
  have links (p) (hp : p ∈ A) : 776 ≤ (B.filter (p ⊆ ·)).card := by
    obtain ⟨⟨pw, p2⟩, ne⟩ := mA.mp hp
    have e : (band p W 5).filter (PreisLebt c t) = B.filter (p ⊆ ·) := by
      ext Y
      simp only [B, mem_filter, mem_band, mZ]
      tauto
    have alle : (band p W 5).card = 969 := by
      rw [card_band pw (by omega), w21, p2]
      rfl
    have klein := a.ausfall_21 p2 ne W (mem_band.mpr ⟨pw, Subset.refl _, w21⟩)
      ((band p W 5).filter fun Y => ¬ PreisLebt c t Y) (filter_subset _ _)
      (fun _ h => (mem_filter.mp h).2)
    have h := card_filter_add_card_filter_not (s := band p W 5) (PreisLebt c t)
    rw [e, alle] at h
    omega
  have rechts (p) (hp : p ∈ A) : ∑ Y ∈ Z.filter (p ⊆ ·), g p Y ≤ 765 := by
    obtain ⟨⟨pw, p2⟩, ne⟩ := mA.mp hp
    have klein : (T p).card ≤ 5 := a.drei_grenze (by omega) pw p2 ne
    unfold g
    rw [count_swap (Z.filter (p ⊆ ·)) (T p) (fun Y z => z ⊆ Y)]
    refine le_trans (sum_le_card_nsmul _ _ 153 ?_) ?_
    · intro z hz
      obtain ⟨_, zw, z3⟩ := mem_band.mp (mem_filter.mp hz).1
      have e : (band z W 5).card = 153 := by
        rw [card_band zw (by omega), w21, z3]
        rfl
      rw [← e]
      refine card_le_card ?_
      intro Y hy
      obtain ⟨h, zy⟩ := mem_filter.mp hy
      exact mem_band.mpr ⟨zy, mZ.mp (mem_filter.mp h).1⟩
    · rw [smul_eq_mul]
      omega
  have lokal (Y) (hy : Y ∈ B) :
      (A.filter (· ⊆ Y)).card ≤ ∑ p ∈ A.filter (· ⊆ Y), g p Y := by
    obtain ⟨h, lebt⟩ := mem_filter.mp hy
    obtain ⟨yw, y5⟩ := mZ.mp h
    have e : (powersetCard 2 Y).filter (fun p => c p ≠ t) = A.filter (· ⊆ Y) := by
      ext p
      rw [mem_filter, mem_powersetCard, mem_filter, mA]
      exact ⟨fun ⟨⟨py, p2⟩, ne⟩ => ⟨⟨⟨py.trans yw, p2⟩, ne⟩, py⟩,
        fun ⟨⟨⟨_, p2⟩, ne⟩, py⟩ => ⟨⟨py, p2⟩, ne⟩⟩
    have rel := a.inzidenz y5 lebt
    rw [e] at rel
    refine rel.trans (sum_le_sum fun p _ => card_le_card ?_)
    intro z hz
    obtain ⟨b, ne⟩ := mem_filter.mp hz
    obtain ⟨pz, zy, z3⟩ := mem_band.mp b
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_band.mpr ⟨pz, zy.trans yw, z3⟩, ne⟩, zy⟩
  have s1 := sum_le_sum links
  have s2 := sum_le_sum lokal
  rw [count_swap B A (fun Y p => p ⊆ Y)] at s2
  have s3 : ∑ Y ∈ B, ∑ p ∈ A.filter (· ⊆ Y), g p Y ≤
      ∑ p ∈ A, ∑ Y ∈ Z.filter (p ⊆ ·), g p Y := by
    refine (sum_le_sum_of_subset (filter_subset _ Z)).trans_eq ?_
    simp_rw [sum_filter]
    exact sum_comm
  have s4 := sum_le_sum rechts
  have contra := s1.trans (s2.trans (s3.trans s4))
  rw [sum_const, sum_const, smul_eq_mul, smul_eq_mul] at contra
  omega

theorem ObererPreis.ein_U (o : ObererPreis c P L H) (b : (H \ L).card = 1) :
    d ≤ 20 + 5 * (L ∩ H).card := by
  by_contra! h
  obtain ⟨W, w21, rein⟩ := preis_ohne_T o.ganz (by omega : 21 + 5 * (L ∩ H).card ≤ d)
    (by decide)
  obtain ⟨t, eq⟩ := card_eq_one.mp b
  have a : EinU c P L H W t := by
    refine ⟨o, by rw [eq]; exact mem_singleton_self _, ?_⟩
    intro X xw pos hx
    have mem : c X ∈ H \ L :=
      mem_sdiff.mpr ⟨hx, fun l => rein X xw pos (mem_inter.mpr ⟨hx, l⟩)⟩
    rw [eq] at mem
    exact mem_singleton.mp mem
  exact a.keine_21 w21

theorem preis_ein_oben_scharf (m : KleinsterPreisfehler c P L H) (b : (H \ L).card = 1) :
    d ≤ 20 + 5 * (L ∩ H).card :=
  m.oben.ein_U b

theorem preis_ein_oben (m : KleinsterPreisfehler c P L H) (b : (H \ L).card = 1) :
    d ≤ 21 + 5 * (L ∩ H).card :=
  (preis_ein_oben_scharf m b).trans (Nat.add_le_add_right (by decide) _)

end Kern
