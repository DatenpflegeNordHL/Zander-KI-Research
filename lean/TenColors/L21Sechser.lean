/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.L21Lage
import TenColors.L21Selten

open Finset
namespace Kern.ZN.L21
open Neuner
noncomputable section
open scoped Classical
variable {f : Bild21} {B : Finset Stelle21} {a b c : Fin 3} {X Y S T : Stelle21} {x : Punkt}

theorem Lage.zwang (l : Lage f B Y a b c) (m : x ∉ Y)
    (w : 6 ≤ (treffer f a b Y).card + (neu f a b Y x).card) : f (insert x Y) = some c := by
  have z : (insert x Y).card = 6 := by rw [card_insert_of_notMem m,l.fuenf]
  have v := neue_summe (f := f) (a := a) (c := b)
    (disjoint_singleton_right.mpr m) (show Y ∪ {x} ⊆ insert x Y by simp)
    (neu f a b Y x).card (fun i s => (mem_singleton.mp s).symm ▸ le_rfl)
  rw [card_singleton,one_mul] at v
  obtain ⟨i,p,q,r⟩ := l.feld.sechs _ z a b l.ab
    (mono (subset_insert _ _) (rein_sperrt l.rein (by rw [l.fuenf];decide)))
    (sperre_t (by omega) (w.trans v))
  have := l.ab
  have := l.bc
  have := l.ac
  rwa [show c = i by omega]

theorem Lage.sechs (l : Lage f B Y a b c) (d : Disjoint Y X) (x : 9 ≤ X.card)
    (z : ∀ i ∈ X, f (insert i Y) = some c) : anz f X c ≤ 3 := by
  apply selten l.feld d x
  intro S s sc k
  by_contra v
  have ds := Disjoint.mono_right s d
  have nine : (Y ∪ S).card = 9 := by rw [card_union_of_disjoint ds,l.fuenf,sc]
  apply l.frei _ subset_union_left nine v
  obtain ⟨F,u,t⟩ := exists_subset_card_eq
    (s := (S.powersetCard 2).filter (fun Q => f Q = some c)) k
  let G := S.image fun i => insert i Y
  have g : G.card = 4 := by
    unfold G
    rw [card_image_of_injOn,sc]
    intro i p j _ e
    change insert i Y = insert j Y at e
    exact (mem_insert.mp (show i ∈ insert j Y by rw [← e];simp)).resolve_right
      (disjoint_right.mp ds p)
  have f2 {Q} (q : Q ∈ F) : Q ⊆ S ∧ Q.card = 2 := mem_powersetCard.mp (mem_filter.mp (u q)).1
  have g6 {Q} (q : Q ∈ G) : Q ⊆ Y ∪ S ∧ Q.card = 6 ∧ f Q = some c ∧ (Q ∩ S).card ≤ 1 := by
    obtain ⟨i,m,rfl⟩ := mem_image.mp q
    refine ⟨insert_subset (mem_union_right _ m) subset_union_left,?_,z _ (s m),?_⟩
    · rw [card_insert_of_notMem (disjoint_right.mp ds m),l.fuenf]
    refine le_trans (card_le_card (t := {i}) ?_) (card_singleton _).le
    intro j n
    exact mem_singleton.mpr ((mem_insert.mp (mem_inter.mp n).1).resolve_right
      (disjoint_right.mp ds (mem_inter.mp n).2))
  have dis : Disjoint G F := disjoint_left.mpr fun Q p q => by
    have := (f2 q).2
    have := (g6 p).2.1
    omega
  refine ⟨G ∪ F,by rw [card_union_of_disjoint dis,g,t],?_,?_⟩
  · intro Q m
    obtain ⟨a1,a2,a3⟩ : Q ⊆ Y ∪ S ∧ (Q.card = 2 ∨ Q.card = 6) ∧ f Q = some c := by
      rcases mem_union.mp m with p|p
      · exact ⟨(g6 p).1,Or.inr (g6 p).2.1,(g6 p).2.2.1⟩
      exact ⟨(f2 p).1.trans subset_union_right,Or.inl (f2 p).2,(mem_filter.mp (u p)).2⟩
    refine ⟨a3,fun e => ?_,Finset.ssubset_iff_subset_ne.mpr ⟨a1,fun e => ?_⟩⟩
    · rw [e,card_empty] at a2
      omega
    rw [e] at a2
    omega
  intro P p Q q n a1
  have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨a1,n⟩)
  rcases mem_union.mp p with m|m
  · rw [(g6 m).2.1] at lt
    rcases mem_union.mp q with r|r
    · rw [(g6 r).2.1] at lt;omega
    rw [(f2 r).2] at lt;omega
  rw [(f2 m).2] at lt
  rcases mem_union.mp q with r|r
  · have := (card_le_card (subset_inter a1 (f2 m).1)).trans (g6 r).2.2.2
    rw [(f2 m).2] at this
    omega
  rw [(f2 r).2] at lt
  omega

theorem Lage.unter (l : Lage f B Y a b c) (d : Disjoint Y X) (k : ℕ)
    (z : ∀ i ∈ X, k ≤ (neu f a c Y i).card) (s : X.card ≤ 3) :
    (treffer f a c Y).card + X.card*k ≤ 5 := by
  have w := neue_summe d (Subset.refl _) k z
  have t := l.fuenf
  have u := card_union_of_disjoint d
  by_contra! no
  exact l.klein (X := Y ∪ X) subset_union_left (by omega) (sperre_t (a := a) (by omega) (by omega))

theorem Lage.wenig (l : Lage f B Y a b c) (d : Disjoint Y X) (k : ℕ)
    (z : ∀ i ∈ X, k ≤ (neu f a c Y i).card)
    (v : 6 ≤ (treffer f a c Y).card + 3*k) : X.card ≤ 2 := by
  by_contra! no
  obtain ⟨S,u,s⟩ := exists_subset_card_eq (show 3 ≤ X.card from no)
  have := l.unter (Disjoint.mono_right u d) k (fun i m => z _ (u m)) s.le
  rw [s] at this
  omega

theorem Lage.fuenf_max (l : Lage f B Y a b c) (d : Disjoint Y X)
    (z : ∀ i ∈ X, 1 ≤ (neu f a c Y i).card)
    (v : 2 ≤ (treffer f a c Y).card) : X.card ≤ 5 := by
  by_contra! no
  obtain ⟨S,u,s⟩ := exists_subset_card_eq (show 6 ≤ X.card from no)
  have w : (S.powersetCard 4).image (fun T => Y ∪ T) ⊆ B := by
    intro D m
    obtain ⟨T,h,rfl⟩ := mem_image.mp m
    obtain ⟨e,t⟩ := mem_powersetCard.mp h
    have dt := Disjoint.mono_right (e.trans u) d
    have nine : (Y ∪ T).card = 9 := by rw [card_union_of_disjoint dt,l.fuenf,t]
    have g := neue_summe dt (Subset.refl _) 1 (fun i b => z _ (u (e b)))
    by_contra n
    exact l.frei _ subset_union_left nine n (sperre_t (a := a) (by omega) (by omega))
  have a1 := (card_le_card w).trans l.feld.few
  rw [card_image_of_injOn,card_powersetCard,s] at a1
  · exact (by decide : ¬ Nat.choose 6 4 ≤ 5) a1
  intro P p Q q e
  exact union_inj d ((mem_powersetCard.mp p).1.trans u) ((mem_powersetCard.mp q).1.trans u) e
end
end Kern.ZN.L21
