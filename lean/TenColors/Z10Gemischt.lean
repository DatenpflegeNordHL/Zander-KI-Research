/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.Z10Klasse

open Finset
namespace Kern.ZN.Z10
variable {k : ℕ} {c : Finset (Fin 32) → Fin k} {P L H D : Finset (Fin k)}
    {X Y R : Finset (Fin 32)} {a b j : Fin k} {G T : Finset (Finset (Fin 32))}

theorem gemischt (st : System c P L H) (o : Offen R)
    (m : b ∈ insert (c R) L) (ns : ¬ Weg c H X b)
    (s : ∀ U ∈ T, R ⊂ U ∧ U ⊂ X)
    (anti : ∀ U ∈ T, ∀ V ∈ T, U ⊆ V → U = V) : (farbe c T b).card ≤ 5 := by
  by_contra! h
  obtain ⟨A,u,v⟩ := exists_subset_card_eq (show 6 ≤ _ from h)
  apply ns
  have sp : Sechs c b fun U => Offen U ∧ R ⊂ U ∧ U ⊂ X := by
    refine ⟨A,v,?_,?_⟩
    · intro U x
      obtain ⟨w,z⟩ := mem_filter.mp (u x)
      obtain ⟨p,q⟩ := s U w
      exact ⟨z,offen_zwischen p q,p,q⟩
    exact fun _ x _ y ne le =>
      ne (anti _ (mem_filter.mp (u x)).1 _ (mem_filter.mp (u y)).1 le)
  rcases mem_insert.mp m with rfl|a
  · exact weg_paar st o sp
  exact weg_alt st a (sp.mono fun _ u => ⟨u.1,u.2.2⟩)

theorem beruehrt (st : System c P L H) (o : Offen R) (lo : R.card < 6)
    (mb : b ∈ insert (c R) L) (nb : ¬ Weg c H X b)
    (mj : j ∈ insert (c R) L) (nj : ¬ Weg c H X j)
    (v : X.card = 10) (sub : T ⊆ fach R X 6) (n : T.card = 10)
    (f : ∀ U ∈ T, c U = b ∨ c U = j)
    (y : Y ∈ fach R X 8) (w : c Y = b ∨ c Y = j) : 1 ≤ (treffer T Y).card := by
  obtain ⟨r,q,z⟩ := im.mp y
  by_contra! lt
  have nsub (U) (u : U ∈ T) : ¬ U ⊆ Y := fun s =>
    lt.not_ge (card_pos.mpr ⟨U,mem_filter.mpr ⟨u,s⟩⟩)
  have size (U) (u : U ∈ T) : U.card = 6 := (im.mp (sub u)).2.2
  have anti : ∀ U ∈ insert Y T, ∀ V ∈ insert Y T, U ⊆ V → U = V := by
    intro U u V a s
    apply eq_of_subset_of_card_le s
    rcases mem_insert.mp u with rfl|e
    · rcases mem_insert.mp a with rfl|g
      · exact le_rfl
      rw [size _ g,z]
      decide
    rcases mem_insert.mp a with rfl|g
    · exact (nsub _ e s).elim
    rw [size _ e,size _ g]
  have dom (U) (u : U ∈ insert Y T) : R ⊂ U ∧ U ⊂ X := by
    rcases mem_insert.mp u with rfl|e
    · exact ⟨echt r (by omega),echt q (by omega)⟩
    obtain ⟨s,t,l⟩ := im.mp (sub e)
    exact ⟨echt s (by omega),echt t (by omega)⟩
  have h := deckung (A := insert Y T) (c := c) (a := b) (b := j)
    (fun U m => (mem_insert.mp m).elim (fun k => k.symm ▸ w) (f U))
    (gemischt st o mb nb dom anti) (gemischt st o mj nj dom anti)
  rw [card_insert_of_notMem (fun m => nsub _ m Subset.rfl),n] at h
  omega

theorem zwanzig_eins (v : X.card = 10) (g : G ⊆ fach R X 8) (n : G.card = 21)
    (s : T ⊆ fach R X 6) (l : T.card ≤ 10)
    (K : Finset (Finset (Fin 32))) (kn : K.card ≤ 10)
    (gegen : ∀ U ∈ G, U ∉ K → 5 ≤ (treffer T U).card)
    (mit : T.card = 10 → ∀ U ∈ G, U ∈ K → 1 ≤ (treffer T U).card) : False := by
  have upper := inzidenz v g s
  have k := abzug G K
  have all (r : ℕ) (u : ∀ U ∈ G, U ∈ K → r ≤ (treffer T U).card)
      (sm : r ≤ 5) : (G \ K).card * (5-r) + G.card * r ≤ T.card * 6 := by
    have q (U) (m : U ∈ G) :
        (if U ∉ K then 5-r else 0) + r ≤ (treffer T U).card := by
      split
      · rw [Nat.sub_add_cancel sm]
        exact gegen U m ‹_›
      · simp only [zero_add]
        exact u U m (of_not_not ‹_›)
    have h := (sum_le_sum q).trans upper
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
      show G.filter (fun U => U ∉ K) = G \ K by ext;simp] at h
    exact h
  have := all 0 (fun _ _ _ => Nat.zero_le _) (by decide)
  have := all 1 (mit (by omega)) (by decide)
  omega
end Kern.ZN.Z10
