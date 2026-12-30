/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.L21Treffer

open Finset
namespace Kern.ZN.L21
noncomputable section
open scoped Classical
variable {f : Bild21} {B : Finset Stelle21} {a b c : Fin 3} {X Y S T : Stelle21} {x : Punkt}

theorem rein_insert (r : Rein f a X) (v : ∀ i ∈ X, f {x,i} = some a) :
    Rein f a (insert x X) := by
  intro Q s q
  by_cases m : x ∈ Q
  · obtain ⟨i,e⟩ := card_eq_one.mp
      (show (Q.erase x).card = 1 by rw [card_erase_of_mem m,q])
    have ix := singleton_subset_iff.mp (show {i} ⊆ X by rw [← e];exact subset_insert_iff.mp s)
    rw [← insert_erase m,e]
    exact v _ ix
  exact r Q ((subset_insert_iff_of_notMem m).mp s) q

theorem zuwachs (h : Feld f B) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (r : Rein f a Y) (y : Y.card = 5) (m : x ∉ Y) :
    3 ≤ (neu f a b Y x).card + (neu f a c Y x).card := by
  let G := Y.filter fun i => f {x,i} = some a
  let D := (Y \ G).image fun i => ({x,i} : Stelle21)
  let V := (G.powersetCard 3).image fun P => insert x P
  have g : G ⊆ Y := filter_subset _ _
  have pair {Q} (q : Q ∈ D) : Q ⊆ insert x Y ∧ Form f a Q ∧ x ∈ Q ∧ Q.card = 2 := by
    obtain ⟨i,u,rfl⟩ := mem_image.mp q
    obtain ⟨iy,v⟩ := mem_sdiff.mp u
    have p : ({x,i} : Stelle21).card = 2 := card_pair_eq_two_iff.mpr (fun e => m (e ▸ iy))
    exact ⟨insert_subset_insert _ (singleton_subset_iff.mpr iy),
      Or.inl ⟨p,fun b => v (mem_filter.mpr ⟨iy,b⟩)⟩,mem_insert_self _ _,p⟩
  have quad {Q} (q : Q ∈ V) : Q ⊆ insert x Y ∧ Form f a Q ∧ x ∈ Q ∧ Q.card = 4 := by
    obtain ⟨P,u,rfl⟩ := mem_image.mp q
    obtain ⟨s,t⟩ := mem_powersetCard.mp u
    have p : (insert x P).card = 4 := by rw [card_insert_of_notMem (fun n => m (g (s n))),t]
    exact ⟨insert_subset_insert _ (s.trans g),Or.inr ⟨p,rein_insert (rein_mono r (s.trans g))
      (fun i a => (mem_filter.mp (s a)).2)⟩,mem_insert_self _ _,p⟩
  have t : D ∪ V ⊆ neu f a b Y x ∪ neu f a c Y x := by
    intro Q z
    obtain ⟨u,v,w⟩ : Q ⊆ insert x Y ∧ Form f a Q ∧ x ∈ Q := by
      rcases mem_union.mp z with p|p
      · exact ⟨(pair p).1,(pair p).2.1,(pair p).2.2.1⟩
      exact ⟨(quad p).1,(quad p).2.1,(quad p).2.2.1⟩
    rw [mem_union,mem_n,mem_n]
    exact (getroffen h ab ac bc v).imp (fun e => ⟨⟨u,v,e⟩,w⟩) (fun e => ⟨⟨u,v,e⟩,w⟩)
  have dis : Disjoint D V := disjoint_left.mpr fun Q p q =>
    (by have := (pair p).2.2.2;have := (quad q).2.2.2;omega)
  have d : D.card = 5-G.card := by
    unfold D
    rw [card_image_of_injOn,card_sdiff_of_subset g,y]
    intro i p j _ e
    change ({x,i} : Stelle21) = {x,j} at e
    have z := mem_insert.mp (show i ∈ ({x,j} : Stelle21) by rw [← e];simp)
    exact mem_singleton.mp (z.resolve_left (fun w => m (w ▸ (mem_sdiff.mp p).1)))
  have v : V.card = G.card.choose 3 := by
    unfold V
    rw [card_image_of_injOn,card_powersetCard]
    intro P p R z e
    change insert x P = insert x R at e
    have l := congrArg (fun Q : Stelle21 => Q.erase x) e
    simpa only [erase_insert (show x ∉ P from fun i => m (g ((mem_powersetCard.mp p).1 i))),
      erase_insert (show x ∉ R from fun i => m (g ((mem_powersetCard.mp z).1 i)))] using l
  refine le_trans ?_ ((card_le_card t).trans (card_union_le _ _))
  rw [card_union_of_disjoint dis,d,v]
  have u := card_le_card g
  rw [y] at u
  generalize G.card = n at u ⊢
  interval_cases n <;> decide

theorem addier (d : Disjoint Y S) (u : Y ∪ S ⊆ T) (k : ℕ)
    (v : ∀ i ∈ S, k ≤ (neu f a b Y i).card + (neu f a c Y i).card) :
    (treffer f a b Y).card + (treffer f a c Y).card + S.card*k ≤
    (treffer f a b T).card + (treffer f a c T).card := by
  induction S using Finset.induction_on generalizing T with
  | empty =>
    have w (j) := neue_summe (f := f) (a := a) (c := j) d u 0 (fun _ _ => Nat.zero_le _)
    have := w b
    have := w c
    simp only [card_empty,zero_mul,add_zero] at *
    omega
  | @insert i S n ih =>
    obtain ⟨p,q⟩ := disjoint_insert_right.mp d
    have su : Y ∪ S ⊆ T.erase i := by
      rw [subset_erase]
      exact ⟨union_subset_union_right (subset_insert i S) |>.trans u,by simp [p,n]⟩
    have z := ih q su (fun j m => v j (mem_insert_of_mem m))
    have step (j) : (treffer f a j (T.erase i)).card + (neu f a j Y i).card ≤
        (treffer f a j T).card := by
      have l : Y ⊆ T.erase i := subset_union_left.trans su
      have m : (T.erase i) ∪ {i} ⊆ T := union_subset (erase_subset _ _)
        (singleton_subset_iff.mpr (u (mem_union_right _ (mem_insert_self _ _))))
      have a1 := neue_summe (f := f) (a := a) (c := j)
        (disjoint_singleton_right.mpr (notMem_erase i T)) m (neu f a j Y i).card (by
          intro r b
          obtain rfl := mem_singleton.mp b
          apply card_le_card
          intro Q b
          exact mem_n.mpr ⟨⟨(mem_n.mp b).1.1.trans (insert_subset_insert _ l),
            (mem_n.mp b).1.2⟩,(mem_n.mp b).2⟩)
      simpa only [card_singleton,one_mul] using a1
    have := step b
    have := step c
    have := v i (mem_insert_self _ _)
    rw [card_insert_of_notMem n,add_mul,one_mul]
    omega
end
end Kern.ZN.L21
