/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNZBaum

open Finset
namespace Kern.ZN.Z18
variable {k : ℕ} {c : Finset (Fin 18) → Fin k} {P L H : Finset (Fin k)} {f : Fin k}

structure Data (c : Finset (Fin 18) → Fin k) (P L H : Finset (Fin k)) (f : Fin k) : Prop where
  st : System c P L H
  g : Geschlossen c P L H
  cp : P.card = 10
  cl : L.card = 7
  ch : H.card = 7
  cs : (L ∩ H).card = 5
  hf : P \ (L ∪ H) = {f}
  old : ∀ X, Offen X → X.card ≤ 2 → c X ∈ L
  high : ∀ X, Offen X → X.card ≤ 2 → dual c X ∈ H
  four : Stufe 9 14 6 7 5

theorem Data.flip (h : Data c P L H f) : Data (dual c) P H L f :=
  ⟨h.st.spiegel,h.g.dual,h.cp,h.ch,h.cl,by rw [inter_comm,h.cs],
   by rw [union_comm,h.hf],h.high,by rw [dual_dual];exact h.old,h.four⟩

theorem selectPairs (D : Fam 18) (C : Finset (Fin k))
    (two : ∀ X ∈ D, 2 ≤ X.card) (col : ∀ X ∈ D, c X ∈ C)
    (thin : ∀ i ∈ C, ¬ Sechs c i (· ∈ D)) :
    ∃ E : Fam 18, (∀ e ∈ E, e.card = 2) ∧ E.card ≤ 5*C.card ∧
      ∀ X ∈ D, ∃ e ∈ E, e ⊆ X := by
  obtain ⟨K,kd,le,_,deckt⟩ := zwei8_minimal D C col thin
  have pick : ∀ X : Finset (Fin 18), ∃ e : Finset (Fin 18), X ∈ K → e ⊆ X ∧ e.card = 2 := by
    intro X
    by_cases h : X ∈ K
    · obtain ⟨e,q⟩ := exists_subset_card_eq (two X (kd h))
      exact ⟨e,fun _ => q⟩
    · exact ⟨∅,fun z => (h z).elim⟩
  choose e he using pick
  refine ⟨K.image e,?_,card_image_le.trans le,?_⟩
  · intro X hx
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
    exact (he Y hy).2
  · intro X hx
    obtain ⟨Y,hy,yx⟩ := deckt X hx
    exact ⟨e Y,mem_image_of_mem e hy,(he Y hy).1.trans yx⟩

theorem carrier (E J : Fam 18) (two : ∀ e ∈ E, e.card = 2)
    (a : E.card ≤ 25) (b : J.card ≤ 5) (V : Finset (Fin 18)) (v : V.card = 15)
    (need : ∀ W ⊆ V, 4*W.card-30 ≤ ((E ∪ J).filter fun e => e ⊆ W).card) :
    E.biUnion id ⊆ V ∧ 13 ≤ (E.biUnion id).card := by
  let U := E.biUnion id
  have le := card_union_le E J
  have req := need V (Subset.refl _)
  have bd := card_filter_le (E ∪ J) (fun e => e ⊆ V)
  have all := eq_of_subset_of_card_le (filter_subset (fun e => e ⊆ V) (E ∪ J)) (by omega)
  have uv : U ⊆ V := by
    intro x hx
    obtain ⟨e,he,xe⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp (show e ∈ (E ∪ J).filter (fun g => g ⊆ V) by
      rw [all];exact mem_union_left _ he)).2 xe
  refine ⟨uv,?_⟩
  have degree (x) (hx : x ∈ U) : (E.filter fun e => x ∈ e).card ≤ 4 := by
    have low := need (V.erase x) (erase_subset _ _)
    rw [card_erase_of_mem (uv hx),v] at low
    have size : (E.filter fun e => x ∈ e).card +
        ((E ∪ J).filter fun e => e ⊆ V.erase x).card ≤ (E ∪ J).card := by
      rw [← card_union_of_disjoint (disjoint_left.mpr fun e (he : e ∈ E.filter (fun g => x ∈ g)) (hz : e ∈ (E ∪ J).filter (fun g => g ⊆ V.erase x)) =>
        (mem_erase.mp ((mem_filter.mp hz).2 (mem_filter.mp he).2)).1 rfl)]
      exact card_le_card (union_subset ((filter_subset _ _).trans subset_union_left) (filter_subset _ _))
    omega
  have hand : (∑ x ∈ U, (E.filter fun e => x ∈ e).card) = E.card * 2 := by
    simp only [card_filter]
    rw [sum_comm]
    have eq (e) (he : e ∈ E) : (U.filter fun x => x ∈ e) = e := by
      ext x
      exact mem_filter.trans (and_iff_right_of_imp fun h => mem_biUnion.mpr ⟨e,he,h⟩)
    simp_rw [← card_filter]
    calc
      _ = ∑ _ ∈ E, 2 := sum_congr rfl fun e he => by rw [eq e he,two e he]
      _ = _ := by simp
  have bound := sum_le_sum degree
  rw [hand,sum_const,nsmul_eq_mul,Nat.cast_id] at bound
  change 13 ≤ U.card
  omega

def late (c : Finset (Fin 18) → Fin k) (L H : Finset (Fin k)) : Fam 18 :=
  univ.filter (fun V => V.card = 15 ∧ c V ∈ L \ H)

theorem Data.rare (h : Data c P L H f) : (late c L H).card ≤ 10 := by
  let D := univ.filter (fun X => 2 ≤ X.card ∧ c X ∈ L ∩ H)
  obtain ⟨E,two,le,deckt⟩ := selectPairs D (L ∩ H)
    (fun _ hx => (mem_filter.mp hx).2.1) (fun _ hx => (mem_filter.mp hx).2.2)
    (fun i hi z => h.g.beide i (mem_inter.mp hi).1 (mem_inter.mp hi).2 (z.mono fun _ _ => trivial))
  rw [h.cs] at le
  let U := E.biUnion id
  suffices ∀ V ∈ late c L H, U ⊆ V ∧ 13 ≤ U.card by
    rcases (late c L H).eq_empty_or_nonempty with z|⟨V,hV⟩
    · simp [z]
    have b : Uᶜ.card ≤ 5 := by
      rw [card_compl,Fintype.card_fin]; have := (this V hV).2; omega
    have sub : late c L H ⊆ (powersetCard 3 Uᶜ).image (fun X => Xᶜ) := by
      intro X hx
      refine mem_image.mpr ⟨Xᶜ,mem_powersetCard.mpr ⟨compl_le_compl (this X hx).1,?_⟩,compl_compl X⟩
      rw [card_compl,Fintype.card_fin,(mem_filter.mp hx).2.1]
    refine (card_le_card sub).trans (card_image_le.trans ?_)
    rw [card_powersetCard]
    exact (Nat.choose_le_choose 3 b).trans (by decide)
  intro V hv
  obtain ⟨v,hit⟩ := (mem_filter.mp hv).2
  let B := univ.filter (fun X => X ⊂ V ∧ 2 ≤ X.card ∧ c X = c V)
  obtain ⟨J,tj,lj,cov⟩ := selectPairs B {c V}
    (fun _ hx => (mem_filter.mp hx).2.2.1)
    (fun _ hx => mem_singleton.mpr (mem_filter.mp hx).2.2.2)
    (by
      intro i hi z
      rw [mem_singleton.mp hi] at z
      exact h.g.unten V trivial (mem_sdiff.mp hit).1
        (z.mono fun _ m => ⟨trivial,(mem_filter.mp m).2.1⟩))
  rw [card_singleton,mul_one] at lj
  apply carrier E J two le lj V v
  intro W wv
  by_contra! small
  have both (e) (he : e ∈ E ∪ J) : e.card = 2 :=
    (mem_union.mp he).elim (two e) (tj e)
  obtain ⟨S,sw,s4,frei⟩ := schluss_unabhaengig (E ∪ J) both 3 W small
  have sv := sw.trans wv
  let C := insert (c V) (L ∩ H)
  have no : c V ∉ L ∩ H := fun m => (mem_sdiff.mp hit).2 (mem_inter.mp m).2
  have C5 : C.card = 6 := by unfold C; rw [card_insert_of_notMem no,h.cs]
  have CL : C ⊆ L := insert_subset (mem_sdiff.mp hit).1 inter_subset_left
  have size : (L \ C).card = 1 := by rw [card_sdiff_of_subset CL,h.cl,C5]
  obtain ⟨a,eq⟩ := card_eq_one.mp size
  have ha : a ∈ L \ H := by
    obtain ⟨l,n⟩ := mem_sdiff.mp (show a ∈ L \ C by rw [eq];simp)
    exact mem_sdiff.mpr ⟨l,fun m => n (mem_insert_of_mem (mem_inter.mpr ⟨l,m⟩))⟩
  have col (X) (xs : X ⊆ S) (x2 : 2 ≤ X.card) (m : c X ∈ L) : c X = a := by
    refine mem_singleton.mp (show c X ∈ ({a} : Finset _) from eq ▸ (show c X ∈ L \ C from ?_))
    refine mem_sdiff.mpr ⟨m,fun u => ?_⟩
    have := card_le_card xs
    rcases mem_insert.mp u with cc|tt
    · obtain ⟨Y,hy,yx⟩ := cov X (mem_filter.mpr ⟨mem_univ _,echt (xs.trans sv) (by omega),x2,cc⟩)
      exact frei Y (mem_union_right _ hy) (yx.trans xs)
    · obtain ⟨Y,hy,yx⟩ := deckt X (mem_filter.mpr ⟨mem_univ _,x2,tt⟩)
      exact frei Y (mem_union_left _ hy) (yx.trans xs)
  have off : ¬ PreisLebt c a S := by
    refine h.g.sperre (mem_sdiff.mp ha).1 (Q := fun _ => True) ?_
    refine sechs_ebene (r := 2) (F := powersetCard 2 S)
      (by rw [card_powersetCard,s4];decide) ?_ (fun _ m => (mem_powersetCard.mp m).2)
    intro X hx
    obtain ⟨xs,x2⟩ := mem_powersetCard.mp hx
    exact ⟨col X xs x2.ge (h.old _ (offen_iff.mpr (by omega)) x2.le),echt xs (by omega),trivial⟩
  have l := schutz (n := 14) h.st (singleton_subset_iff.mpr ha)
    (show Offen S from offen_iff.mpr (by omega)) (by omega) (by simpa using off)
    (by rw [h.cp,h.cl,h.ch,h.cs,card_singleton]; exact h.four)
  exact off ⟨S,Subset.refl _,col S (Subset.refl _) (by omega) l⟩

abbrev O := Equiv.Perm (Fin 18)
def rev (p : O) := p.trans Fin.revPerm

theorem rev_rev (p : O) : rev (rev p) = p := by ext i; simp [rev]

theorem cut_rev (p : O) (i : ℕ) (_hi : i ≤ 18) : cut (rev p) i = (cut p (18-i))ᶜ := by
  ext j
  simp [mem_cut,rev,Fin.rev]
  omega

end Kern.ZN.Z18
