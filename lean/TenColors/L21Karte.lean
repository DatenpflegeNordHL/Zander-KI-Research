/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.L21Paare
import TenColors.L21Zustand

open Finset
namespace Kern.ZN.L21.Test
open Neuner
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000
abbrev Karte := Fin 9 ↪ Punkt
def ab (f : Bild21) (e : Karte) : Farbung := fun U => f (U.map e)
variable {f : Bild21} {E : Finset Stelle21} {a b c : Fin 3} {X Y S T : Stelle21}
  {e : Karte} {m : ℕ} {U : Finset (Fin 9)}

theorem auf_anz (f : Bild21) (c : Fin 3) (e : Karte) (h : Test.Auf m U) :
    Neuner.zahl (ab f e) c m = anz f (U.map e) c := by
  refine card_bij (fun k _ => (Neuner.paar k).map e)
    (fun k hk => ?_) (fun k hk l hl q => ?_) fun Q hQ => ?_
  · obtain ⟨z,t,u⟩ := mem_filter.mp hk
    have le := mem_range.mp z
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨map_subset_map.mpr ((h k le).mp t),
      by rw [card_map,paar_card _ le]⟩,u⟩
  · exact paar_inj _ (mem_range.mp (mem_filter.mp hk).1) _ (mem_range.mp (mem_filter.mp hl).1)
      (map_injective e q)
  obtain ⟨z,u⟩ := mem_filter.mp hQ
  obtain ⟨s,t⟩ := mem_powersetCard.mp z
  obtain ⟨P,p,rfl⟩ := subset_map_iff.mp s
  obtain ⟨k,hk,rfl⟩ := paar_sur (by rwa [card_map] at t)
  exact ⟨k,mem_filter.mpr ⟨mem_range.mpr hk,(h k hk).mpr p,u⟩,rfl⟩

theorem voll_anz (f : Bild21) (c : Fin 3) (e : Karte) :
    Neuner.zahl (ab f e) c voll = anz f (univ.map e) c :=
  auf_anz f c e fun _ l => iff_of_true (voll_bit _ l) (subset_univ _)

theorem maximal (f : Bild21) (b : Fin 3) (x : X.card = 9) :
    ∃ e : Karte, univ.map e = X ∧ ∀ (σ : Equiv.Perm (Fin 9)) (p : ℕ),
      Hat (wirk σ (Equiv.refl _) (ab f e)) b p → ∃ z, Hat (ab f e) b z ∧ p ≤ z := by
  let R := (range (2^36)).filter fun z => ∃ e : Karte, univ.map e = X ∧ Hat (ab f e) b z
  have r : 0 ∈ R := by
    let i : Karte := (X.orderEmbOfFin x).toEmbedding
    refine mem_filter.mpr ⟨mem_range.mpr (by decide),i,?_,by intro t h;simp at h⟩
    refine eq_of_subset_of_card_le ?_ (by rw [card_map,x];simp)
    intro k s
    obtain ⟨j,_,rfl⟩ := mem_map.mp s
    exact X.orderEmbOfFin_mem x j
  obtain ⟨z,w,mx⟩ := R.exists_max_image (fun z => z) ⟨0,r⟩
  obtain ⟨e,u,h⟩ := (mem_filter.mp w).2
  refine ⟨e,u,fun σ p g => ⟨z,h,mx p ?_⟩⟩
  have lim : p ≤ voll := Nat.le_of_testBit fun i l => voll_bit i (g _ l).1
  refine mem_filter.mpr ⟨mem_range.mpr (lim.trans_lt (by decide)),σ.toEmbedding.trans e,?_,?_⟩
  · have eq : univ.map σ.toEmbedding = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by rw [card_map])
    rw [← map_map,eq,u]
  intro j hj
  obtain ⟨lt,q⟩ := g j hj
  refine ⟨lt,?_⟩
  simp only [wirk,ab,map_map] at q
  exact Option.map_eq_some_iff.mp q |>.elim fun _ v => v.2 ▸ v.1

theorem innen_rest (g : Farbung) (c : Fin 3) (m : ℕ) :
    Neuner.zahl g c m + Neuner.zahl g c (weniger m) = Neuner.zahl g c voll := by
  have eq : ((range 36).filter (fun i => m.testBit i = true ∧ g (Neuner.paar i) = some c)) ∪
      ((range 36).filter (fun i => (weniger m).testBit i = true ∧ g (Neuner.paar i) = some c)) =
      (range 36).filter (fun i => voll.testBit i = true ∧ g (Neuner.paar i) = some c) := by
    ext i
    by_cases ii : i < 36
    · have h := voll_bit i ii
      cases z : m.testBit i <;>
        simp [ii,weniger,Nat.xor_eq,Nat.land_eq,show ganz = voll from rfl,Nat.testBit_xor,
          Nat.testBit_and,h,z]
    simp [ii]
  have d : Disjoint ((range 36).filter (fun i => m.testBit i = true ∧ g (Neuner.paar i) = some c))
      ((range 36).filter (fun i => (weniger m).testBit i = true ∧ g (Neuner.paar i) = some c)) := by
    refine disjoint_left.mpr fun i h q => ?_
    have := (xor_bit (c := voll) (u := m) (mem_filter.mp q).2.1).2
    exact Bool.noConfusion (this.symm.trans (mem_filter.mp h).2.1)
  unfold Neuner.zahl
  rw [← card_union_of_disjoint d,eq]
