/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.SchlussSumme

open Finset
namespace Kern
variable {d k : ℕ} {c : Finset (Fin d) → Fin k} {P L H : Finset (Fin k)}
  {X Y S W Z : Finset (Fin d)} {R B i : Fin k}

def neuePaare (c : Finset (Fin d) → Fin k) (H : Finset (Fin k)) (S : Finset (Fin d)) :=
  (powersetCard 2 S).filter fun X => c X ∉ H

theorem mem_neuePaare : X ∈ neuePaare c H S ↔ X ⊆ S ∧ NeuU c H X := by
  simp only [neuePaare,mem_filter,mem_powersetCard]
  exact ⟨fun ⟨⟨s,t⟩,h⟩ => ⟨s,t,h⟩, fun ⟨s,t,h⟩ => ⟨⟨s,t⟩,h⟩⟩

private theorem lokal_zahl (g k h : ℕ) (f : 5 ≤ g + k) (le : g + k ≤ h + k * 3) :
    g * 2 ≤ 2*h + g*k := by
  rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with rfl|rfl|hk
  · simp; omega
  · rw [mul_one]; omega
  · exact (Nat.mul_le_mul_left g hk).trans (Nat.le_add_left _ _)

theorem ZweiU.lokal (a : ZweiU c P L H W R B) (sw : S ⊆ W) (s5 : S.card = 5)
    (lebt : PreisLebt c R S) :
    ∑ _ ∈ neuePaare c H S, (2 : ℕ) ≤
      ∑ X ∈ neuePaare c H S, (2 * dreiKosten c R X S + (blaue c B S).card) := by
  let A := neuePaare c H S
  let K := blaue c B S
  have dis : Disjoint A K := disjoint_left.mpr fun X hx hk => (mem_neuePaare.mp hx).2.neu
    ((mem_blaue.mp hk).2.2.symm ▸ (mem_sdiff.mp a.blau).1)
  have eq : (powersetCard 2 S).filter (fun X => c X ≠ R) = A ∪ K := by
    ext X
    rw [mem_filter,mem_powersetCard,mem_union,mem_neuePaare,mem_blaue]
    constructor
    · rintro ⟨⟨xs,x2⟩,ne⟩
      by_cases h : c X ∈ H
      · exact .inr ⟨xs,x2,(a.rein _ (xs.trans sw) (by omega) h).resolve_left ne⟩
      · exact .inl ⟨xs,x2,h⟩
    · rintro (⟨xs,x2,no⟩|⟨xs,x2,e⟩)
      · exact ⟨⟨xs,x2⟩,fun h => no (h.symm ▸ (mem_sdiff.mp a.rot).1)⟩
      · exact ⟨⟨xs,x2⟩,fun h => a.ne (h.symm.trans e)⟩
  have f : 5 ≤ A.card + K.card := by
    have le := (a.o.anker a.rot).rang lebt (by omega : 2 < S.card)
      ((powersetCard 2 S).filter fun z => c z = R)
      (fun z hz => ⟨(mem_filter.mp hz).2,mem_powersetCard.mp (mem_filter.mp hz).1⟩)
    have h := card_filter_add_card_filter_not (s := powersetCard 2 S) (fun z => c z = R)
    rw [eq,card_union_of_disjoint dis,card_powersetCard,s5,show Nat.choose 5 2 = 10 from rfl] at h
    omega
  have inc := (a.o.anker a.rot).inzidenz s5 lebt
  rw [eq,card_union_of_disjoint dis,sum_union dis] at inc
  have le : ∑ X ∈ K, dreiKosten c R X S ≤ K.card * 3 := by
    rw [← smul_eq_mul]
    refine sum_le_card_nsmul _ _ 3 ?_
    intro X hx
    obtain ⟨xs,x2,_⟩ := mem_blaue.mp hx
    refine (card_filter_le _ _).trans ?_
    rw [card_band xs (by omega),x2,s5]
    decide
  rw [sum_add_distrib,← mul_sum,sum_const,sum_const,smul_eq_mul,smul_eq_mul]
  exact lokal_zahl _ _ _ f (inc.trans (Nat.add_le_add_left le _))

theorem ZweiU.keine_116 (a : ZweiU c P L H W R B) (w : W.card = 116) : False := by
  classical
  let A := neuePaare c H W
  let Z := powersetCard 5 W
  let G := Z.filter (PreisLebt c R)
  let g (X S) := 2 * dreiKosten c R X S + (blaue c B S).card
  have pos : 0 < A.card := by
    have le := a.blau_sum (by omega) (Subset.refl W)
    obtain ⟨S,sw,s6,frei⟩ := schluss_frei (blaue c B W) (fun _ h => (mem_blaue.mp h).2.1.ge)
      5 W (by omega)
    obtain ⟨X,xs,p⟩ := a.neu sw s6 (fun X xs x2 eq =>
      frei X (mem_blaue.mpr ⟨xs.trans sw,x2,eq⟩) xs)
    exact card_pos.mpr ⟨X,mem_neuePaare.mpr ⟨xs.trans sw,p⟩⟩
  have lokal (S) (hs : S ∈ G) :
      ∑ _ ∈ A.filter (· ⊆ S), (2 : ℕ) ≤ ∑ X ∈ A.filter (· ⊆ S), g X S := by
    obtain ⟨b,l⟩ := mem_filter.mp hs
    obtain ⟨sw,s5⟩ := mem_powersetCard.mp b
    have eq : A.filter (· ⊆ S) = neuePaare c H S := by
      ext X
      rw [mem_filter,mem_neuePaare,mem_neuePaare]
      exact ⟨fun ⟨⟨_,p⟩,xs⟩ => ⟨xs,p⟩,fun ⟨xs,p⟩ => ⟨⟨xs.trans sw,p⟩,xs⟩⟩
    rw [eq]
    exact a.lokal sw s5 l
  have links (X) (hx : X ∈ A) : 266280 ≤ ∑ _ ∈ G.filter (X ⊆ ·), (2 : ℕ) := by
    obtain ⟨xw,p⟩ := mem_neuePaare.mp hx
    have eq : (band X W 5).filter (PreisLebt c R) = G.filter (X ⊆ ·) := by
      ext Y
      simp only [G,Z,mem_filter,mem_band,mem_powersetCard]
      tauto
    have x2 := p.zwei
    have all : (band X W 5).card = 240464 := by
      rw [card_band xw (by omega),w,x2,Nat.choose_eq_descFactorial_div_factorial]
      decide
    have klein := a.grenze p W (mem_band.mpr ⟨xw, Subset.refl _, w⟩)
      ((band X W 5).filter fun Y => ¬ PreisLebt c R Y) (filter_subset _ _)
      (fun _ h => (mem_filter.mp h).2)
    have h := card_filter_add_card_filter_not (s := band X W 5) (PreisLebt c R)
    rw [eq,all] at h
    rw [sum_const,smul_eq_mul]
    omega
  have rechts (X) (hx : X ∈ A) : ∑ S ∈ Z.filter (X ⊆ ·), g X S ≤ 266112 := by
    obtain ⟨xw,p⟩ := mem_neuePaare.mp hx
    have eq : Z.filter (X ⊆ ·) = band X W 5 := rfl
    unfold g
    rw [eq,sum_add_distrib,← mul_sum]
    exact (Nat.add_le_add (Nat.mul_le_mul_left 2 (a.drei_kosten p xw w))
      (a.blau_kosten p xw w)).trans (by decide)
  have s2 := sum_le_sum lokal
  have s1 := sum_le_sum links
  have s4 := sum_le_sum rechts
  have s3 : ∑ S ∈ G, ∑ X ∈ A.filter (· ⊆ S), g X S ≤
      ∑ X ∈ A, ∑ S ∈ Z.filter (X ⊆ ·), g X S := by
    refine (sum_le_sum_of_subset (filter_subset _ Z)).trans_eq ?_
    simp_rw [sum_filter]
    exact sum_comm
  have eq : ∑ X ∈ A, ∑ _ ∈ G.filter (X ⊆ ·), (2 : ℕ) =
      ∑ S ∈ G, ∑ _ ∈ A.filter (· ⊆ S), (2 : ℕ) := by
    simp_rw [sum_filter]
    exact sum_comm
  rw [eq] at s1
  have contra := s1.trans (s2.trans (s3.trans s4))
  rw [sum_const,sum_const,smul_eq_mul,smul_eq_mul] at contra
  omega

theorem preis_zwei_oben (m : KleinsterPreisfehler c P L H) (b : (H \ L).card = 2) :
    d ≤ 230 + 5 * (L ∩ H).card := by
  by_contra! h
  obtain ⟨V,v231,rein⟩ := preis_ohne_T m.oben.ganz (by omega : 231 + 5 * (L ∩ H).card ≤ d)
    (by decide)
  let f (z) := dual c {z}
  have map (z) (hz : z ∈ V) : f z ∈ H \ L := by
    have alt := m.oben.einer (card_singleton z)
    exact mem_sdiff.mpr ⟨alt,fun l => rein _ (singleton_subset_iff.mpr hz) (by simp)
      (mem_inter.mpr ⟨alt,l⟩)⟩
  have ex : ∃ R ∈ H \ L, 116 ≤ (V.filter fun z => f z = R).card := by
    by_contra! no
    have := card_le_mul_card_image_of_maps_to (f := f) map 115 (fun i hi => by
      have := no i hi
      omega)
    omega
  obtain ⟨R,hr,le⟩ := ex
  obtain ⟨W,sub,w⟩ := exists_subset_card_eq le
  obtain ⟨B,hb,ne⟩ := exists_mem_ne (s := H \ L) (by omega) R
  have eq := eq_of_subset_of_card_le (insert_subset hr (singleton_subset_iff.mpr hb))
    (by rw [card_pair ne.symm,b])
  have a : ZweiU (dual c) P L H W R B := by
    refine ⟨m.oben,hr,hb,ne.symm,?_,?_⟩
    · intro X xw pos hx
      have n := rein X (xw.trans (sub.trans (filter_subset _ _))) pos
      have mem : dual c X ∈ H \ L := mem_sdiff.mpr ⟨hx,fun l => n (mem_inter.mpr ⟨hx,l⟩)⟩
      rw [← eq,mem_insert,mem_singleton] at mem
      exact mem
    · intro X xw x1
      obtain ⟨z,rfl⟩ := card_eq_one.mp x1
      exact (mem_filter.mp (sub (singleton_subset_iff.mp xw))).2
  exact a.keine_116 w

end Kern
