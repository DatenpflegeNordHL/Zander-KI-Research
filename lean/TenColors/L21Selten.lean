/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.L21Basis

open Finset
namespace Kern.ZN.L21
open Neuner
variable {f : Bild21} {B : Finset Stelle21} {c : Fin 3} {X Y S T : Stelle21}

def Frei (f : Bild21) (c : Fin 3) (X : Stelle21) : Prop := ∀ Q ⊆ X, Q.card = 2 → f Q ≠ some c

theorem union_inj (d : Disjoint Y X) (s : S ⊆ X) (t : T ⊆ X) (e : Y ∪ S = Y ∪ T) :
    S = T := by
  ext i
  constructor
  · intro m
    have w : i ∈ Y ∪ T := e ▸ mem_union_right Y m
    exact (mem_union.mp w).resolve_left (disjoint_right.mp d (s m))
  intro m
  have w : i ∈ Y ∪ S := e.symm ▸ mem_union_right Y m
  exact (mem_union.mp w).resolve_left (disjoint_right.mp d (t m))

theorem selten (h : Feld f B) (d : Disjoint Y X) (x : 9 ≤ X.card)
    (exc : ∀ S ⊆ X, S.card = 4 → 2 ≤ anz f S c → Y ∪ S ∈ B) :
    anz f X c ≤ 3 := by
  let E := (X.powersetCard 2).filter fun Q => f Q = some c
  have inf {P} (p : P ∈ E) : P ⊆ X ∧ P.card = 2 := mem_powersetCard.mp (mem_filter.mp p).1
  have hit {P Q} (p : P ∈ E) (q : Q ∈ E) (n : P ≠ Q)
      {S : Stelle21} (s : S ⊆ X) (k : S.card = 4) (l : P ∪ Q ⊆ S) : Y ∪ S ∈ B := by
    refine exc S s k ((card_pair_eq_two_iff.mpr n).ge.trans (card_le_card ?_))
    intro R m
    rcases mem_insert.mp m with rfl|u
    · exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_union_left.trans l,(inf p).2⟩,
        (mem_filter.mp p).2⟩
    obtain rfl := mem_singleton.mp u
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_union_right.trans l,(inf q).2⟩,
      (mem_filter.mp q).2⟩
  have mat {P Q} (p : P ∈ E) (q : Q ∈ E) (n : P ≠ Q) : Disjoint P Q := by
    by_contra no
    obtain ⟨i,m,w⟩ := not_disjoint_iff.mp no
    have t := card_pos.mpr (show (P ∩ Q).Nonempty from ⟨i,mem_inter.mpr ⟨m,w⟩⟩)
    have z := card_union_add_card_inter P Q
    rw [(inf p).2,(inf q).2] at z
    obtain ⟨R,a,b,r⟩ := exists_subsuperset_card_eq (union_subset (inf p).1 (inf q).1)
      (by omega : (P ∪ Q).card ≤ 3) (by omega)
    have g : (X \ R).image (fun j => Y ∪ insert j R) ⊆ B := by
      intro U v
      obtain ⟨j,l,rfl⟩ := mem_image.mp v
      exact hit p q n (insert_subset (mem_sdiff.mp l).1 b)
        (by rw [card_insert_of_notMem (mem_sdiff.mp l).2,r]) (a.trans (subset_insert _ _))
    have l := (card_le_card g).trans h.few
    rw [card_image_of_injOn,card_sdiff_of_subset b,r] at l
    · omega
    intro i hi j hj e
    have eq := union_inj d (insert_subset (mem_sdiff.mp hi).1 b) (insert_subset (mem_sdiff.mp hj).1 b) e
    exact (mem_insert.mp (show i ∈ insert j R by rw [← eq];simp)).resolve_right (mem_sdiff.mp hi).2
  by_contra! no
  obtain ⟨F,u,k⟩ := exists_subset_card_eq (show 4 ≤ E.card from no)
  let W := F.powersetCard 2
  let J := fun L : Finset Stelle21 => L.biUnion id
  have js {L} (l : L ∈ W) : J L ⊆ X := by
    intro i m
    obtain ⟨P,p,v⟩ := mem_biUnion.mp m
    exact (inf (u ((mem_powersetCard.mp l).1 p))).1 v
  have sub : W.image (fun L => Y ∪ J L) ⊆ B := by
    intro D m
    obtain ⟨L,l,rfl⟩ := mem_image.mp m
    obtain ⟨a,t⟩ := mem_powersetCard.mp l
    obtain ⟨P,Q,n,rfl⟩ := card_eq_two.mp t
    have p := u (a (mem_insert_self _ _))
    have q := u (a (mem_insert_of_mem (mem_singleton_self Q)))
    have eq : J {P,Q} = P ∪ Q := by simp [J]
    rw [eq]
    exact hit p q n (union_subset (inf p).1 (inf q).1)
      (by rw [card_union_of_disjoint (mat p q n),(inf p).2,(inf q).2]) (Subset.refl _)
  have incl {L R} (l : L ∈ W) (w : R ∈ W) (e : J L = J R) : L ⊆ R := by
    intro P p
    have pE := u ((mem_powersetCard.mp l).1 p)
    obtain ⟨i,m⟩ := card_pos.mp (by rw [(inf pE).2];decide : 0 < P.card)
    have v : i ∈ J R := e ▸ (show i ∈ J L from mem_biUnion.mpr ⟨P,p,m⟩)
    obtain ⟨Q,q,b⟩ := mem_biUnion.mp v
    have eq : P = Q := by
      by_contra n
      exact disjoint_left.mp (mat pE (u ((mem_powersetCard.mp w).1 q)) n) m b
    exact eq.symm ▸ q
  have z := (card_le_card sub).trans h.few
  have inj : Set.InjOn (fun L => Y ∪ J L) ↑W := by
    intro L l R w e
    have j := union_inj d (js l) (js w) e
    exact Subset.antisymm (incl l w j) (incl w l j.symm)
  rw [card_image_of_injOn inj,show W = F.powersetCard 2 from rfl,card_powersetCard,k] at z
  exact (by decide : ¬ Nat.choose 4 2 ≤ 5) z

theorem weg (f : Bild21) (X : Stelle21) (c : Fin 3) :
    ∃ V ⊆ X, X.card ≤ V.card + anz f X c ∧ Frei f c V := by
  let E := (X.powersetCard 2).filter fun Q => f Q = some c
  have pick (Q : Stelle21) : ∃ i : Punkt, Q ∈ E → i ∈ Q := by
    by_cases q : Q ∈ E
    · obtain ⟨i,m⟩ := card_pos.mp (show 0 < Q.card by
        rw [(mem_powersetCard.mp (mem_filter.mp q).1).2];decide)
      exact ⟨i,fun _ => m⟩
    exact ⟨0,fun m => False.elim (q m)⟩
  choose p hp using pick
  refine ⟨X \ E.image p,sdiff_subset,?_,fun Q m k w => ?_⟩
  · have := card_sdiff_add_card_inter X (E.image p)
    have l := (card_le_card (inter_subset_right (s₁ := X) (s₂ := E.image p))).trans card_image_le
    change X.card ≤ _ + E.card
    omega
  have q : Q ∈ E := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨m.trans sdiff_subset,k⟩,w⟩
  exact (mem_sdiff.mp (m (hp Q q))).2 (mem_image_of_mem p q)

end Kern.ZN.L21
