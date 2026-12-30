/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.SchlussSpur

open Finset
namespace Kern
variable {d k : ℕ} {c : Finset (Fin d) → Fin k} {P L H : Finset (Fin k)}
  {X Y S W Z : Finset (Fin d)} {R B i : Fin k}

theorem preis_ein_paar (m : KleinsterPreisfehler c P L H)
    (gross : 10 ≤ (L ∩ H).card ∨ 350 ≤ preisE d P L H) :
    (neuePaare (dual c) H univ).card ≤ 1 := by
  by_contra! h
  obtain ⟨X,hx⟩ := card_pos.mp (by omega : 0 < (neuePaare (dual c) H univ).card)
  obtain ⟨Y,hy,ne⟩ := exists_mem_ne h X
  have a := (mem_neuePaare.mp hx).2
  have b := (mem_neuePaare.mp hy).2
  have t := gross.resolve_right (not_le.mpr (preis_paar_e m a))
  have x2 := a.zwei
  have y2 := b.zwei
  obtain ⟨x,xx,xy⟩ := not_subset.mp (show ¬ X ⊆ Y from
    fun s => ne (eq_of_subset_of_card_le s (by omega)).symm)
  obtain ⟨y,yy,yx⟩ := not_subset.mp (show ¬ Y ⊆ X from
    fun s => ne (eq_of_subset_of_card_le s (by omega)))
  obtain ⟨I,p,ic,spur⟩ := preis_spur m (by omega)
  have f := spur X a y yx
  have g := spur Y b x xy
  have dis : Disjoint (I.filter fun w => ∀ z ∈ X, p w z < p w y)
      (I.filter fun w => ∀ z ∈ Y, p w z < p w x) := disjoint_left.mpr fun w u v =>
    ((mem_filter.mp u).2 x xx).not_ge ((mem_filter.mp v).2 y yy).le
  have le := card_le_card (union_subset (filter_subset (fun w => ∀ z ∈ X, p w z < p w y) I)
    (filter_subset (fun w => ∀ z ∈ Y, p w z < p w x) I))
  rw [card_union_of_disjoint dis] at le
  omega

theorem preis_blatt (m : KleinsterPreisfehler c P L H) (t : (L ∩ H).card = 9)
    (pos : W.Nonempty) (le : W.card ≤ 14) :
    ∃ z ∈ W, (W.filter fun x => x ≠ z ∧ dual c {z,x} ∉ H).card ≤ 1 := by
  classical
  obtain ⟨I,p,ic,spur⟩ := preis_spur m (by omega)
  let A (z : Fin d) := I.filter fun w => ∀ x ∈ W, p w x ≤ p w z
  have all : I ⊆ W.biUnion A := by
    intro w hw
    obtain ⟨z,hz,max⟩ := exists_max_image W (p w) pos
    exact mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨hw,max⟩⟩
  by_contra! h
  have count : (W.biUnion A).card ≤ W.card * 3 := by
    refine card_biUnion_le_card_mul W A 3 ?_
    intro z hz
    obtain ⟨x,hx⟩ := card_pos.mp (lt_trans Nat.zero_lt_one (h z hz))
    obtain ⟨y,hy,yx⟩ := exists_mem_ne (h z hz) x
    obtain ⟨xw,xz,nx⟩ := mem_filter.mp hx
    obtain ⟨yw,yz,ny⟩ := mem_filter.mp hy
    let B (i j : Fin d) := I.filter fun w => ∀ u ∈ ({z,i} : Finset _), p w u < p w j
    have big (i j) (iz : i ≠ z) (ni : dual c {z,i} ∉ H) (jz : j ≠ z) (ji : j ≠ i) :
        21 ≤ (B i j).card := by
      have l := spur {z,i} ⟨card_pair iz.symm,ni⟩ j (by simp [jz,ji])
      rw [t] at l
      exact l
    have b1 := big x y xz nx yz yx
    have b2 := big y x yz ny xz yx.symm
    have dis : Disjoint (B x y) (B y x) := disjoint_left.mpr fun w u v =>
      ((mem_filter.mp u).2 x (by simp)).not_ge ((mem_filter.mp v).2 y (by simp)).le
    have dj : Disjoint (A z) (B x y ∪ B y x) := by
      refine disjoint_left.mpr ?_
      intro w hw hb
      rcases mem_union.mp hb with g | g
      · exact ((mem_filter.mp g).2 z (by simp)).not_ge ((mem_filter.mp hw).2 y yw)
      · exact ((mem_filter.mp g).2 z (by simp)).not_ge ((mem_filter.mp hw).2 x xw)
    have sub : A z ∪ (B x y ∪ B y x) ⊆ I :=
      union_subset (filter_subset _ _) (union_subset (filter_subset _ _) (filter_subset _ _))
    have q := card_le_card sub
    rw [card_union_of_disjoint dj,card_union_of_disjoint dis] at q
    omega
  have := card_le_card all
  omega

theorem preis_unabhaengig (m : KleinsterPreisfehler c P L H) (t : (L ∩ H).card = 9)
    (n : ℕ) (W : Finset (Fin d)) (le : W.card ≤ 14) (lo : 2*n ≤ W.card + 1) :
    ∃ S ⊆ W, S.card = n ∧ ∀ X ⊆ S, X.card = 2 → dual c X ∈ H := by
  induction n generalizing W with
  | zero =>
    exact ⟨∅,empty_subset _,rfl,fun _ h e => by rw [subset_empty.mp h,card_empty] at e; omega⟩
  | succ n ih =>
    obtain ⟨z,hz,h⟩ := preis_blatt m t (card_pos.mp (by omega)) le
    let N := W.filter fun x => x ≠ z ∧ dual c {z,x} ∉ H
    let V := W.erase z \ N
    have sub : V ⊆ W.erase z := sdiff_subset
    have q := le_card_sdiff N (W.erase z)
    rw [card_erase_of_mem hz] at q
    have sv := card_le_card (sub.trans (erase_subset _ _))
    obtain ⟨S,ss,sz,f⟩ := ih V (by omega) (by change N.card ≤ 1 at h; unfold V; omega)
    have sw := ss.trans (sub.trans (erase_subset _ _))
    have no : z ∉ S := fun u => notMem_erase z W (sub (ss u))
    refine ⟨insert z S,insert_subset hz sw,by rw [card_insert_of_notMem no,sz],?_⟩
    intro X xs x2
    by_cases zx : z ∈ X
    · obtain ⟨y,e⟩ := card_eq_one.mp (show (X.erase z).card = 1 by rw [card_erase_of_mem zx,x2])
      have my : y ∈ X.erase z := by simp [e]
      have yz := ne_of_mem_erase my
      have ys := (mem_insert.mp (xs (mem_of_mem_erase my))).resolve_left yz
      have eq : X = {z,y} := by rw [← e,insert_erase zx]
      rw [eq]
      exact Classical.byContradiction fun ny => (mem_sdiff.mp (ss ys)).2
        (mem_filter.mpr ⟨sw ys,yz,ny⟩)
    exact f X (fun i hi => (mem_insert.mp (xs hi)).resolve_left (fun e => zx (e ▸ hi))) x2

end Kern
