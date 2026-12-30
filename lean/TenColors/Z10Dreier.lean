/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.Z10Gemischt

open Finset
namespace Kern.ZN.Z10
variable {k : ℕ} {c : Finset (Fin 32) → Fin k} {P L H : Finset (Fin k)}
    {X Y R : Finset (Fin 32)} {a : Fin k}

theorem Paar.dreier (h : Paar c P L H R a 3) (g : Gleich c X a)
    (s : R ⊆ X) (v : X.card = 10) (two : Zwei c H (Namen c R L a) X) : False := by
  obtain ⟨b,mb,j,mj,bj,nb,nj⟩ := two
  let T (r : ℕ) := (fach R X r).filter (fun U => c U = b ∨ c U = j)
  have f (r) (u : 3 < r) (z : r < 10) : (T r).card ≤ 10 := by
    refine deckung (c := c) (a := b) (b := j) (A := T r) (j := 5) (m := 5) (fun _ m => (mem_filter.mp m).2) ?_ ?_
    · exact fach_le h.st h.off (mem_erase.mp mb).2 nb (by rw [h.r];exact u)
        (by omega) (filter_subset _ _)
    · exact fach_le h.st h.off (mem_erase.mp mj).2 nj (by rw [h.r];exact u)
        (by omega) (filter_subset _ _)
  have w (U) (q : U ⊆ X) (l : 6 ≤ U.card) : Weg c H U a :=
    weg_alt h.st h.ma ((g.sub q).sperrt l)
  have ss : ({b,j} : Finset (Fin k)) ⊆ Namen c R L a :=
    insert_subset mb (singleton_subset_iff.mpr mj)
  obtain ⟨z,zm,zn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({b,j} : Finset (Fin k)).card < (Namen c R L a).card by rw [h.drei,card_pair bj];decide)
  have e : ({z,b,j} : Finset (Fin k)) = Namen c R L a :=
    eq_of_subset_of_card_le (insert_subset zm ss)
      (by rw [h.drei,card_insert_of_notMem zn,card_pair bj])
  have dis (i) (mi : i ∈ Namen c R L a) : i = z ∨ i = b ∨ i = j := by
    rwa [← e,mem_insert,mem_insert,mem_singleton] at mi
  refine zwanzig_eins v (Subset.refl (fach R X 8))
    (by rw [fach_zahl s (by rw [h.r];decide),h.r,v];decide)
    (show T 6 ⊆ fach R X 6 from filter_subset _ _)
    (f 6 (by decide) (by decide)) (T 8) (f 8 (by decide) (by decide)) ?_ ?_
  · intro U u n
    obtain ⟨t,q,r⟩ := im.mp u
    have nz : ¬ Weg c H U z := by
      intro k
      obtain ⟨m,l⟩ := h.acht t r (w U q (by omega)) zm k
      exact n (mem_filter.mpr ⟨u,(dis _ m).resolve_left l⟩)
    have small : (farbe c (fach R U 6) z).card ≤ 5 :=
      fach_le h.st h.off (mem_erase.mp zm).2 nz (by rw [h.r];decide) (by omega) (Subset.refl _)
    have sub : fach R U 6 ⊆ farbe c (fach R U 6) z ∪ treffer (T 6) U := by
      intro V m
      obtain ⟨l,y,d⟩ := im.mp m
      have n := dis _ (h.sechs l d (w V (y.trans q) d.ge))
      exact mem_union.mpr (n.imp (fun a => mem_filter.mpr ⟨m,a⟩)
        (fun a => mem_filter.mpr ⟨mem_filter.mpr ⟨fach_sub q m,a⟩,y⟩))
    have zf := (card_le_card sub).trans (card_union_le _ _)
    rw [fach_zahl t (by rw [h.r];decide),h.r,r,show Nat.choose (8-3) (6-3) = 10 by decide] at zf
    omega
  · intro sz U u m
    exact beruehrt h.st h.off (by rw [h.r];decide) (mem_erase.mp mb).2 nb
      (mem_erase.mp mj).2 nj v (filter_subset _ _) sz
      (fun _ e => (mem_filter.mp e).2) u (mem_filter.mp m).2

theorem Start.dreier (h : Start c P L H) (g : Gleich c X a) (big : 11 ≤ X.card)
    (s : R ⊆ X) (r : R.card = 3) : c R ∈ L := by
  by_contra neu
  obtain ⟨x,m⟩ := card_pos.mp (show 0 < X.card by omega)
  have ma : a ∈ L := by rw [← g x m];exact h.ein _
  have p : Paar c P L H R a 3 := ⟨h,r,by decide,neu,ma⟩
  obtain ⟨W,t,u,n⟩ := exists_subsuperset_card_eq s (by omega : R.card ≤ 11) big
  have f : 6 ≤ (fach R W 10).card := by rw [fach_zahl t (by omega),n,r];decide
  obtain ⟨V,l,z⟩ := p.auswahl t (by omega) (Subset.refl _) f (by
    intro V hv
    obtain ⟨_,vw,sz⟩ := im.mp hv
    exact weg_alt h.st ma ((g.sub (vw.trans u)).sperrt (by omega)))
  obtain ⟨q,y,e⟩ := im.mp l
  exact p.dreier (g.sub (y.trans u)) q e z

end Kern.ZN.Z10
