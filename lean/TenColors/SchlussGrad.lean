/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.SchlussZehn
import TenColors.SchlussFrei

open Finset
namespace Kern
variable {d k : ℕ} {c : Finset (Fin d) → Fin k} {P L H : Finset (Fin k)}
  {X Y S W Z : Finset (Fin d)} {R B i : Fin k}

theorem ZweiU.drei (a : ZweiU c P L H W R B) (p : NeuU c H X) (xw : X ⊆ W)
    (col : i = B ∨ i = c X) :
    ((band X W 3).filter fun z => c z = i).card ≤ 6 := by
  by_contra! h
  obtain ⟨F, sub, f7⟩ := exists_subset_card_eq (show 7 ≤ _ from h)
  let Y := X ∪ F.biUnion (· \ X)
  have x2 := p.zwei
  have xy : X ⊆ Y := subset_union_left
  have yw : Y ⊆ W := by
    refine union_subset xw ?_
    intro z hz
    obtain ⟨q,hq,m⟩ := mem_biUnion.mp hz
    exact (mem_band.mp (mem_filter.mp (sub hq)).1).2.1 (mem_sdiff.mp m).1
  have le : Y.card ≤ 9 := by
    refine (card_union_le _ _).trans ?_
    have : (F.biUnion (· \ X)).card ≤ F.card * 1 := card_biUnion_le_card_mul _ _ _ fun z hz => by
      obtain ⟨xz, _, z3⟩ := mem_band.mp (mem_filter.mp (sub hz)).1
      rw [card_sdiff_of_subset xz,z3,x2]
    omega
  have fs : F ⊆ band X Y 3 := by
    intro z hz
    obtain ⟨xz, _, z3⟩ := mem_band.mp (mem_filter.mp (sub hz)).1
    refine mem_band.mpr ⟨xz, ?_, z3⟩
    intro j hj
    by_cases jx : j ∈ X
    · exact mem_union_left _ jx
    · exact mem_union_right _ (mem_biUnion.mpr ⟨z,hz,mem_sdiff.mpr ⟨hj,jx⟩⟩)
  have cz : (band X Y 3).card = Y.card - 2 := by
    rw [card_band xy (by omega),x2,Nat.choose_one_right]
  have := card_le_card fs
  have y9 : Y.card = 9 := by omega
  have eq := eq_of_subset_of_card_le fs (by omega)
  have q := a.ausnahmen p xy yw y9.ge (by omega) (band X Y 8) (by
    intro S hs
    obtain ⟨xs, sy, s8⟩ := mem_band.mp hs
    refine ⟨hs, fun v => ?_⟩
    have vi : VerfU c L i S := col.elim (fun e => e.symm ▸ v.1) (fun e => e.symm ▸ v.2)
    have r := a.rang p col vi (by decide : 2 < 3) (by omega) (band X S 3) (by
      intro z hz
      obtain ⟨xz,zs,z3⟩ := mem_band.mp hz
      have zf : z ∈ F := eq.symm ▸ mem_band.mpr ⟨xz,zs.trans sy,z3⟩
      exact ⟨(mem_filter.mp (sub zf)).2, mem_band.mp hz⟩)
    rw [card_band xs (by omega),s8,x2] at r
    exact absurd r (by decide))
  rw [card_band xy (by omega),y9,x2] at q
  exact absurd q (by decide)

theorem ZweiU.dreizeile (a : ZweiU c P L H W R B) (p : NeuU c H X) (xw : X ⊆ W) :
    ((band X W 3).filter fun z => c z ≠ R).card ≤ 12 := by
  refine le_trans (card_le_card ?_) ((card_union_le _ _).trans
    (Nat.add_le_add (a.drei p xw (.inl rfl)) (a.drei p xw (.inr rfl))))
  intro z hz
  obtain ⟨b,ne⟩ := mem_filter.mp hz
  obtain ⟨xz,zw,z3⟩ := mem_band.mp b
  rcases ((a.farbe p xz zw (by omega)).1 z3).resolve_left ne with e|e
  · exact mem_union_left _ (mem_filter.mpr ⟨b,e⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨b,e⟩)

theorem ZweiU.neu (a : ZweiU c P L H W R B) (sw : S ⊆ W) (s6 : S.card = 6)
    (frei : ∀ X ⊆ S, X.card = 2 → c X ≠ B) : ∃ X ⊆ S, NeuU c H X := by
  by_contra! h
  have le := (a.o.anker a.blau).rang (a.sechs sw s6) (by omega : 4 < S.card)
    (powersetCard 4 S) (by
      intro Y hy
      obtain ⟨ys,y4⟩ := mem_powersetCard.mp hy
      have tot : ¬ PreisLebt c R Y := by
        intro l
        have q := (a.o.anker a.rot).rang l (by omega : 2 < Y.card) (powersetCard 2 Y) (by
          intro X hx
          obtain ⟨xy,x2⟩ := mem_powersetCard.mp hx
          have xs := xy.trans ys
          have old : c X ∈ H := Classical.byContradiction fun no => h X xs ⟨x2,no⟩
          exact ⟨(a.rein X (xs.trans sw) (by omega) old).resolve_right (frei X xs x2),xy,x2⟩)
        rw [card_powersetCard,y4] at q
        exact absurd q (by decide)
      have old : c Y ∈ H := by
        by_contra no
        have f : c Y ∈ preisFrueh c H Y :=
          mem_sdiff.mpr ⟨mem_image.mpr ⟨Y, mem_powerset_self _, rfl⟩, no⟩
        have r := (a.o.anker a.rot).ausfall (by omega) tot (singleton_subset_iff.mpr f)
        rw [card_singleton] at r
        omega
      exact ⟨(a.rein Y (ys.trans sw) (by omega) old).resolve_left
        (fun e => tot ⟨_, Subset.refl _, e⟩),ys,y4⟩)
  rw [card_powersetCard,s6] at le
  exact absurd le (by decide)

def blaue (c : Finset (Fin d) → Fin k) (B : Fin k) (W : Finset (Fin d)) :=
  (powersetCard 2 W).filter fun x => c x = B

theorem mem_blaue : X ∈ blaue c B W ↔ X ⊆ W ∧ X.card = 2 ∧ c X = B := by
  simp only [blaue, mem_filter, mem_powersetCard, and_assoc]

theorem ZweiU.grad (a : ZweiU c P L H W R B) (gross : 9 ≤ W.card) (v : Fin d) :
    ((blaue c B W).filter fun e => v ∈ e).card ≤ 6 := by
  by_contra! h
  obtain ⟨F, sub, f7⟩ := exists_subset_card_eq (show 7 ≤ _ from h)
  have mem (e) (he : e ∈ F) : e ⊆ W ∧ e.card = 2 ∧ c e = B ∧ v ∈ e := by
    obtain ⟨b,m⟩ := mem_filter.mp (sub he)
    obtain ⟨s,t,u⟩ := mem_blaue.mp b
    exact ⟨s,t,u,m⟩
  let D := F.biUnion (·.erase v)
  have deg : D.card ≤ 7 := by
    have h : D.card ≤ F.card * 1 := card_biUnion_le_card_mul _ _ _ fun e he => by
      rw [card_erase_of_mem (mem e he).2.2.2, (mem e he).2.1]
    omega
  have vw : v ∈ W := by
    obtain ⟨e,he⟩ := card_pos.mp (by omega : 0 < F.card)
    exact (mem e he).1 (mem e he).2.2.2
  have vD : v ∉ D := by simp [D]
  have dw : D ⊆ W := by
    intro j hj
    obtain ⟨e,he,m⟩ := mem_biUnion.mp hj
    exact (mem e he).1 (mem_of_mem_erase m)
  have stem (j) (hj : j ∈ D) : c {v,j} = B := by
    obtain ⟨e,he,m⟩ := mem_biUnion.mp hj
    have eq : ({v,j} : Finset (Fin d)) = e := eq_of_subset_of_card_le
      (insert_subset (mem e he).2.2.2 (singleton_subset_iff.mpr (mem_of_mem_erase m)))
      (by rw [card_pair (ne_of_mem_erase m).symm, (mem e he).2.1])
    rw [eq, (mem e he).2.2.1]
  have stars (T : Finset (Fin d)) (td : T ⊆ D) :
      ((blaue c B (insert v T)).filter fun e => v ∈ e).card = T.card := by
    have eq : (blaue c B (insert v T)).filter (fun e => v ∈ e) = T.image fun j => {v,j} := by
      ext e
      rw [mem_filter,mem_blaue,mem_image]
      constructor
      · rintro ⟨⟨s,e2,_⟩,ve⟩
        obtain ⟨j,hj⟩ := card_eq_one.mp (show (e.erase v).card = 1 by rw [card_erase_of_mem ve,e2])
        have m : j ∈ e.erase v := by simp [hj]
        exact ⟨j,(mem_insert.mp (s (mem_of_mem_erase m))).resolve_left (ne_of_mem_erase m),
          by rw [← hj, insert_erase ve]⟩
      · rintro ⟨j,hj,rfl⟩
        have ne : v ≠ j := fun eq => vD (eq.symm ▸ td hj)
        exact ⟨⟨insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr (mem_insert_of_mem hj)),
          card_pair ne,stem j (td hj)⟩, by simp⟩
    rw [eq,card_image_iff]
    intro i hi j _ eq
    have ne : i ≠ v := fun e => vD (e ▸ td hi)
    change ({v,i} : Finset (Fin d)) = {v,j} at eq
    have m : i ∈ ({v,j} : Finset (Fin d)) := eq ▸ (show i ∈ ({v,i} : Finset (Fin d)) by simp)
    simpa [ne] using m
  have d7 : D.card = 7 := by
    have le : F ⊆ (blaue c B (insert v D)).filter fun e => v ∈ e := by
      intro e he
      obtain ⟨_,e2,eq,ve⟩ := mem e he
      refine mem_filter.mpr ⟨mem_blaue.mpr ⟨?_,e2,eq⟩,ve⟩
      intro i hi
      by_cases iv : i = v
      · simp [iv]
      · exact mem_insert_of_mem (mem_biUnion.mpr ⟨e,he,mem_erase.mpr ⟨iv,hi⟩⟩)
    have l := card_le_card le
    rw [stars D (Subset.refl _)] at l
    omega
  have frei (X) (xd : X ⊆ D) (x2 : X.card = 2) : c X ≠ B := by
    intro eq
    obtain ⟨T,xt,td,t5⟩ := exists_subsuperset_card_eq xd (by omega : X.card ≤ 5) (by omega)
    have vT : v ∉ T := fun h => vD (td h)
    have s6 : (insert v T).card = 6 := by rw [card_insert_of_notMem vT,t5]
    have l := a.sechs (insert_subset vw (td.trans dw)) s6
    let E := blaue c B (insert v T)
    have q := (a.o.anker a.blau).rang l (by omega : 2 < (insert v T).card) E (by
      intro e he
      obtain ⟨s,t,u⟩ := mem_blaue.mp he
      exact ⟨u,s,t⟩)
    have ex : X ∈ E := mem_blaue.mpr ⟨xt.trans (subset_insert _ _),x2,eq⟩
    have strict := card_lt_card (show (E.filter fun e => v ∈ e) ⊂ E from
      ⟨filter_subset _ _,fun h => vT (xt (mem_filter.mp (h ex)).2)⟩)

    have st : (E.filter fun e => v ∈ e).card = T.card := stars T td
    omega
  obtain ⟨T,td,t6⟩ := exists_subset_card_eq (by omega : 6 ≤ D.card)
  obtain ⟨X,xt,p⟩ := a.neu (td.trans dw) t6 (fun e he => frei e (he.trans td))
  obtain ⟨Y,sy,yw,y9⟩ := exists_subsuperset_card_eq (insert_subset vw dw)
    (by rw [card_insert_of_notMem vD,d7]; decide : (insert v D).card ≤ 9) gross
  have vx : v ∉ X := fun h => vD (td (xt h))
  have xy : insert v X ⊆ Y := (insert_subset_insert v (xt.trans td)).trans sy
  have x3 : (insert v X).card = 3 := by rw [card_insert_of_notMem vx,p.zwei]
  have q := a.ausnahmen p ((subset_insert _ _).trans xy) yw y9.ge (by omega)
    (band (insert v X) Y 8) (by
      intro Z hz
      obtain ⟨xz,zy,z8⟩ := mem_band.mp hz
      refine ⟨mem_band.mpr ⟨(subset_insert _ _).trans xz,zy,z8⟩,fun l => ?_⟩
      have lebt := Or.resolve_left l.1 (mem_sdiff.mp a.blau).2
      have vz := xz (mem_insert_self _ _)
      have cnt := card_union_add_card_inter D Z
      have le := card_le_card (union_subset ((subset_insert _ _).trans sy) zy)
      have q := (a.o.anker a.blau).rang lebt (by omega : 2 < Z.card)
        ((blaue c B (insert v (D ∩ Z))).filter fun e => v ∈ e) (by
          intro e he
          obtain ⟨s,t,u⟩ := mem_blaue.mp (mem_filter.mp he).1
          exact ⟨u,s.trans (insert_subset vz inter_subset_right),t⟩)
      rw [stars _ inter_subset_left] at q
      omega)
  rw [card_band xy (by omega),x3,y9] at q
  exact absurd q (by decide)

end Kern
