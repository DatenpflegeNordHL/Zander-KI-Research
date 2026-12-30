/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLPaare

open Finset
namespace ZL.Acht
variable {d k B n : ℕ} {c : Finset (Fin d) → Fin k} {K L P : Finset (Fin k)}
  {T : Finset (Fin d)} {u : Fin k → Fin d} {f : Fin 8 → Fin d}
  {a b : Fin k} {A g R H : G} {y : X}

theorem zahlung (m : Minimal B c P L) (inj : Function.Injective f)
    (r : Paare c f R a) (bl : Paare c f H b)
    (namen : K = {a,b}) (kl : K ⊆ L) (ne : a ≠ b)
    (h : Bedingung R H y A n) :
    n ≤ n * marke c L K f y + anzahl (marke c L K f) A := by
  obtain ⟨y6,six,reine,kosten⟩ := h
  by_cases gut : n ≤ anzahl (marke c L K f) A
  · exact le_add_of_nonneg_of_le (Nat.zero_le _) gut
  have farbe : a ∈ tot c L (y.image f) := by
    refine sperre m inj (kl (by simp [namen])) six (fun e he =>
      ⟨(r _ (mem_filter.mp he).1).2,(mem_filter.mp he).2⟩) ?_
    intro e he q hq eq
    exact eq_of_subset_of_card_le eq
      ((r _ (mem_filter.mp hq).1).1.le.trans (r _ (mem_filter.mp he).1).1.ge)
  let U := A.filter (fun x => c (x.image f) ∉ L \ K)
  have aus (x) (hx : x ∈ U) : x ⊆ y ∧ x.card = 4 ∧ x.powersetCard 2 ⊆ R := reine _ (mem_filter.mp hx).1
  have anz : anzahl (marke c L K f) A + U.card = A.card := by
    simp only [anzahl,marke,sum_boole,U]
    exact card_filter_add_card_filter_not _
  have roz (e) (he : e ∈ darin H y) : e.card = 2 := (bl _ (mem_filter.mp he).1).1
  have dis : Disjoint (darin H y) U := by
    apply disjoint_left.mpr
    intro x h1 h2
    have := roz x h1
    have := (aus x h2).2.1
    omega
  have num : 6 ≤ (darin H y ∪ U).card := by
    rw [card_union_of_disjoint dis]
    omega
  have zweite : b ∈ tot c L (y.image f) := by
    refine sperre m inj (kl (by simp [namen])) num ?_ ?_
    · intro x hx
      rcases mem_union.mp hx with e|v
      · exact ⟨(bl _ (mem_filter.mp e).1).2,(mem_filter.mp e).2⟩
      · obtain ⟨xy,z,rein⟩ := aus _ v
        exact ⟨unmarkiert m inj r namen z rein (mem_filter.mp v).2,xy⟩
    · intro x hx z hz xz
      rcases mem_union.mp hx with ex|ux <;> rcases mem_union.mp hz with ez|uz
      · exact eq_of_subset_of_card_le xz ((roz _ ez).le.trans (roz _ ex).ge)
      · have xr := (aus _ uz).2.2 (mem_powersetCard.mpr ⟨xz,roz _ ex⟩)
        exact (ne ((r _ xr).2.symm.trans (bl _ (mem_filter.mp ex).1).2)).elim
      · have := card_le_card xz
        have := (aus _ ux).2.1
        have := roz _ ez
        omega
      · exact eq_of_subset_of_card_le xz ((aus _ uz).2.1.le.trans (aus _ ux).2.1.ge)
  have sub : K ⊆ tot c L (y.image f) := by rw [namen]; exact insert_subset farbe (singleton_subset_iff.mpr zweite)
  have cnt := card_le_card sub
  have k2 : K.card = 2 := card_eq_two.mpr ⟨a,b,ne,namen⟩
  have y' : (y.image f).card = 6 := (card_image_of_injective _ inj).trans y6
  have pos := card_pos.mp (by omega : 0 < (y.image f).card)
  have := m.verlust pos
  have h : c (y.image f) ∈ L \ K := by
    refine mem_sdiff.mpr ⟨m.gesaettigt pos (by omega),?_⟩
    exact fun hx => (mem_tot.mp (sub hx)).2 _ (Subset.refl _) rfl
  simp [marke,h]

def Pflicht (g : G) (v : X → ℕ) : Prop :=
  ∀ y A n, Regel g y A n → n ≤ n * v y + anzahl v A

theorem pflicht (m : Minimal B c P L) (h : Nummer K u T f a b)
    (s : Sterne c K u T) (t : T.card = 6)
    (sub : g ⊆ innen.powersetCard 2) (col : Farbe c f a b (innen.powersetCard 2) g) :
    Pflicht g (marke c L K f) := by
  have inj := (h.ganz s t).1
  obtain ⟨r,z⟩ := h.paare s sub col
  have kl : K ⊆ L := (m.sterneTot s (Subset.refl _) t.ge).trans sdiff_subset
  intro y A n reg
  rcases reg with rw|bw
  · exact zahlung m inj r z h.namen kl h.ab rw
  · exact zahlung m inj z r (by rw [h.namen,pair_comm]) kl h.ab.symm bw

end ZL.Acht
