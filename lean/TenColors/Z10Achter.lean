/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.Z10Wahl

open Finset
namespace Kern.ZN.Z10
variable {k : ℕ} {c : Finset (Fin 32) → Fin k} {P L H D : Finset (Fin k)}
    {X Y R : Finset (Fin 32)} {a b : Fin k} {G T : Finset (Finset (Fin 32))}

theorem inzidenz (v : X.card = 10) (g : G ⊆ fach R X 8) (t : T ⊆ fach R X 6) :
    (∑ U ∈ G, (treffer T U).card) ≤ T.card * 6 := by
  unfold treffer
  rw [count_swap G T (fun U V => V ⊆ U)]
  have l (V) (m : V ∈ T) : (G.filter fun U => V ⊆ U).card ≤ 6 := by
    obtain ⟨_,s,r⟩ := im.mp (t m)
    have sub : (G.filter fun U => V ⊆ U) ⊆ fach V X 8 := by
      intro U u
      obtain ⟨l,h⟩ := mem_filter.mp u
      exact im.mpr ⟨h,(im.mp (g l)).2⟩
    exact (card_le_card sub).trans
      (by rw [fach_zahl s (by omega),r,v];decide)
  exact (sum_le_sum l).trans (by rw [sum_const,smul_eq_mul])

theorem selten (v : X.card = 10) (g : G ⊆ fach R X 8) (many : 18 ≤ G.card)
    (t : T ⊆ fach R X 6) (few : T.card ≤ 10) :
    ∃ U ∈ G, (treffer T U).card ≤ 3 := by
  by_contra! h
  have l := sum_le_sum (show ∀ U ∈ G, 4 ≤ (treffer T U).card from h)
  rw [sum_const,smul_eq_mul] at l
  have := l.trans (inzidenz v g t)
  omega

namespace Paar
variable (h : Paar c P L H R a 2)
include h
theorem eng (s : R ⊆ X) (v : X.card = 10) (two : Zwei c H (Namen c R L a) X)
    (x : ∀ U ∈ fach R X 8, Weg c H U a) :
    ∃ U ∈ fach R X 8, (∀ t ∈ Namen c R L a, ¬ Weg c H U t) ∧
      ∀ F ⊆ fach R U 6, (∀ V ∈ F, Weg c H V a) → F.card ≤ 8 := by
  obtain ⟨G,g,many,all⟩ := h.gute s v two x
  obtain ⟨b,mb,j,mj,bj,nb,nj⟩ := two
  let S := fach R X 6
  let T := farbe c S b ∪ farbe c S j
  have l : T.card ≤ 10 := (card_union_le _ _).trans (Nat.add_le_add
    (fach_le h.st h.off (mem_erase.mp mb).2 nb (by rw [h.r];decide : R.card < 6)
      (by omega) (Subset.refl _))
    (fach_le h.st h.off (mem_erase.mp mj).2 nj (by rw [h.r];decide : R.card < 6)
      (by omega) (Subset.refl _)))
  have t : T ⊆ S := union_subset (filter_subset _ _) (filter_subset _ _)
  obtain ⟨U,u,few⟩ := selten v g many t l
  obtain ⟨_,ux,uv⟩ := im.mp (g u)
  have ss : ({b,j} : Finset (Fin k)) ⊆ Namen c R L a :=
    insert_subset mb (singleton_subset_iff.mpr mj)
  obtain ⟨z,zm,zn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({b,j} : Finset (Fin k)).card < (Namen c R L a).card by rw [h.drei,card_pair bj];decide)
  have e : ({z,b,j} : Finset (Fin k)) = Namen c R L a :=
    eq_of_subset_of_card_le (insert_subset zm ss)
      (by rw [h.drei,card_insert_of_notMem zn,card_pair bj])
  refine ⟨U,g u,all U u,?_⟩
  intro F sub w
  have zf := fach_le h.st h.off (mem_erase.mp zm).2 (all U u z zm) (by rw [h.r];decide)
    (by omega) sub
  have lim : F ⊆ farbe c F z ∪ treffer T U := by
    intro V m
    obtain ⟨r,q,y⟩ := im.mp (sub m)
    have n : c V ∈ Namen c R L a := h.sechs r y (w V m)
    rw [← e,mem_insert,mem_insert,mem_singleton] at n
    have d : V ∈ S := fach_sub ux (sub m)
    refine mem_union.mpr (n.imp (fun ne => mem_filter.mpr ⟨m,ne⟩) ?_)
    exact fun o => mem_filter.mpr ⟨mem_union.mpr (o.imp
      (fun ne => mem_filter.mpr ⟨d,ne⟩) (fun ne => mem_filter.mpr ⟨d,ne⟩)),q⟩
  exact (card_le_card lim).trans ((card_union_le _ _).trans (Nat.add_le_add zf few))

theorem eng_elf (s : R ⊆ X) (v : X.card = 11)
    (x : ∀ U ∈ fach R X 8, Weg c H U a) :
    ∃ U ∈ fach R X 8, (∀ t ∈ Namen c R L a, ¬ Weg c H U t) ∧
      ∀ F ⊆ fach R U 6, (∀ V ∈ F, Weg c H V a) → F.card ≤ 8 := by
  have f : 6 ≤ (fach R X 10).card := by
    rw [fach_zahl s (by rw [h.r];decide),h.r,v]
    decide
  obtain ⟨Y,y,two⟩ := h.auswahl s (by omega) (Subset.refl _) f (by
    intro Y m
    obtain ⟨r,q,z⟩ := im.mp m
    obtain ⟨V,a,b,c⟩ := exists_subsuperset_card_eq r
      (show R.card ≤ 8 by rw [h.r];decide) (by omega)
    exact (x V (im.mpr ⟨a,b.trans q,c⟩)).mono b)
  obtain ⟨r,q,z⟩ := im.mp y
  obtain ⟨U,u,m⟩ := h.eng r z two (fun _ m => x _ (fach_sub q m))
  exact ⟨U,fach_sub q u,m⟩
end Paar
end Kern.ZN.Z10
