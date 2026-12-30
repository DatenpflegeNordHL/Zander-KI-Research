/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.PreisEinU

open Finset
namespace Kern
variable {d k : ℕ} {c : Finset (Fin d) → Fin k} {P L H : Finset (Fin k)}
  {X Y S W Z : Finset (Fin d)} {R B i : Fin k}

theorem ObererPreis.anker (o : ObererPreis c P L H) (h : i ∈ H \ L) :
    EinU c P L H ∅ i := by
  refine ⟨o, h, ?_⟩
  intro X hx pos
  rw [subset_empty.mp hx, card_empty] at pos
  omega

theorem ObererPreis.einer (o : ObererPreis c P L H) (one : X.card = 1) : c X ∈ H := by
  by_contra ne
  have fr : c X ∈ preisFrueh c H X :=
    mem_sdiff.mpr ⟨mem_image.mpr ⟨X, mem_powerset_self _, rfl⟩, ne⟩
  have r := o.verlust (by omega : 0 < X.card) (singleton_subset_iff.mpr fr)
    (empty_subset _) (by simp)
  rw [card_empty, card_singleton] at r
  omega

theorem PreisLebt.klein (l : PreisLebt c i S) (xs : X ⊆ S) : PreisLebt c i X := by
  obtain ⟨Y, sy, cy⟩ := l
  exact ⟨Y, xs.trans sy, cy⟩

theorem PreisLebt.selbst (c : Finset (Fin d) → Fin k) (X : Finset (Fin d)) :
    PreisLebt c (c X) X := ⟨_, Subset.refl _, rfl⟩

structure ZweiU (c : Finset (Fin d) → Fin k) (P L H : Finset (Fin k))
    (W : Finset (Fin d)) (R B : Fin k) : Prop where
  o : ObererPreis c P L H
  rot : R ∈ H \ L
  blau : B ∈ H \ L
  ne : R ≠ B
  rein : ∀ X ⊆ W, 0 < X.card → c X ∈ H → c X = R ∨ c X = B
  eins : ∀ X ⊆ W, X.card = 1 → c X = R

structure NeuU (c : Finset (Fin d) → Fin k) (H : Finset (Fin k)) (X : Finset (Fin d)) :
    Prop where
  zwei : X.card = 2
  neu : c X ∉ H

theorem NeuU.fr (p : NeuU c H X) (xs : X ⊆ S) : c X ∈ preisFrueh c H S :=
  mem_sdiff.mpr ⟨mem_image.mpr ⟨X, mem_powerset.mpr xs, rfl⟩, p.neu⟩

theorem ZweiU.tot (a : ZweiU c P L H W R B) (sw : S ⊆ W) (s6 : 6 ≤ S.card) :
    ¬ PreisLebt c R S := by
  intro lebt
  have h := (a.o.anker a.rot).rang lebt (by omega : 1 < S.card) (powersetCard 1 S)
    (fun z hz => by
      obtain ⟨zs, e⟩ := mem_powersetCard.mp hz
      exact ⟨a.eins z (zs.trans sw) e, zs, e⟩)
  rw [card_powersetCard, Nat.choose_one_right] at h
  omega

theorem ZweiU.sechs (a : ZweiU c P L H W R B) (sw : S ⊆ W) (s6 : S.card = 6) :
    PreisLebt c B S := by
  by_contra nb
  have nr := a.tot sw s6.ge
  have neu : c S ∉ H := fun h =>
    (a.rein S sw (by omega) h).elim (fun e => nr ⟨S, Subset.refl _, e⟩)
      (fun e => nb ⟨S, Subset.refl _, e⟩)
  have f : c S ∈ preisFrueh c H S :=
    mem_sdiff.mpr ⟨mem_image.mpr ⟨S, mem_powerset_self _, rfl⟩, neu⟩
  have sub : ({R,B} : Finset (Fin k)) ⊆ H \ L :=
    insert_subset a.rot (singleton_subset_iff.mpr a.blau)
  have r := a.o.verlust (by omega : 0 < S.card) (singleton_subset_iff.mpr f)
    (sub.trans (sdiff_subset_sdiff subset_union_left (Subset.refl _))) (by
      intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl <;> assumption)
  rw [card_pair a.ne, card_singleton] at r
  omega

def VerfU (c : Finset (Fin d) → Fin k) (L : Finset (Fin k)) (i : Fin k)
    (S : Finset (Fin d)) := i ∈ L ∨ PreisLebt c i S

theorem VerfU.klein (l : VerfU c L i S) (xs : X ⊆ S) : VerfU c L i X :=
  l.imp_right fun h => h.klein xs

theorem ZweiU.farbe (a : ZweiU c P L H W R B) (p : NeuU c H X)
    (xs : X ⊆ S) (sw : S ⊆ W) (s10 : S.card ≤ 10) :
    (S.card = 3 → c S = R ∨ c S = B ∨ c S = c X) ∧
    (S.card = 5 → ¬ PreisLebt c R S → c S = B ∨ c S = c X) ∧
    (6 ≤ S.card → VerfU c L B S ∨ VerfU c L (c X) S) ∧
    (S.card = 8 → (¬ VerfU c L B S → c S = c X) ∧
      (¬ VerfU c L (c X) S → c S = B)) := by
  have x2 := p.zwei
  have le := card_le_card xs
  have pos : 0 < S.card := by omega
  by_cases alt : c S ∈ H
  · rcases a.rein S sw pos alt with eq | eq
    · have l : PreisLebt c R S := ⟨_, Subset.refl _, eq⟩
      exact ⟨fun _ => .inl eq, fun _ h => (h l).elim, fun h => (a.tot sw h l).elim,
        fun h => (a.tot sw (by omega) l).elim⟩
    · have l : VerfU c L B S := .inr ⟨_, Subset.refl _, eq⟩
      exact ⟨fun _ => .inr (.inl eq), fun _ _ => .inl eq, fun _ => .inl l,
        fun _ => ⟨fun h => (h l).elim, fun _ => eq⟩⟩
  by_cases eq : c S = c X
  · have l : VerfU c L (c X) S := .inr ⟨_, Subset.refl _, eq⟩
    exact ⟨fun _ => .inr (.inr eq), fun _ _ => .inr eq, fun _ => .inr l,
      fun _ => ⟨fun _ => eq, fun h => (h l).elim⟩⟩
  have f : ({c S,c X} : Finset (Fin k)) ⊆ preisFrueh c H S :=
    insert_subset (mem_sdiff.mpr ⟨mem_image.mpr ⟨S, mem_powerset_self _, rfl⟩, alt⟩)
      (singleton_subset_iff.mpr (p.fr xs))
  classical
  let D := ((H ∪ {c S,c X}) \ L).filter fun i => ¬ PreisLebt c i S
  have r := a.o.verlust pos f (filter_subset _ ((H ∪ {c S,c X}) \ L))
    (fun _ h => (mem_filter.mp h).2)
  change 145 * D.card + 111 * _ < _ at r
  rw [card_pair eq] at r
  have dr (h : ¬ PreisLebt c R S) : R ∈ D := mem_filter.mpr
    ⟨sdiff_subset_sdiff subset_union_left (Subset.refl _) a.rot, h⟩
  have db (h : ¬ VerfU c L B S) : B ∈ D := mem_filter.mpr
    ⟨sdiff_subset_sdiff subset_union_left (Subset.refl _) a.blau, fun l => h (.inr l)⟩
  have dx (h : ¬ VerfU c L (c X) S) : c X ∈ D := mem_filter.mpr
    ⟨mem_sdiff.mpr ⟨mem_union_right _ (by simp), fun l => h (.inl l)⟩, fun l => h (.inr l)⟩
  have xr : c X ≠ R := fun e => p.neu (e.symm ▸ (mem_sdiff.mp a.rot).1)
  have xb : c X ≠ B := fun e => p.neu (e.symm ▸ (mem_sdiff.mp a.blau).1)
  refine ⟨fun _ => by omega, ?_, ?_, ?_⟩
  · intro _ h
    have := card_pos.mpr (show D.Nonempty from ⟨R, dr h⟩)
    omega
  · intro h
    by_contra! no
    have q := card_le_card (insert_subset (dx no.2)
      (insert_subset (dr (a.tot sw h)) (singleton_subset_iff.mpr (db no.1))))
    rw [card_insert_of_notMem (by simp [xr, xb]), card_pair a.ne] at q
    omega
  · intro h
    have rd := dr (a.tot sw (by omega))
    constructor
    · intro no
      have q := card_le_card (insert_subset rd (singleton_subset_iff.mpr (db no)))
      rw [card_pair a.ne] at q
      omega
    · intro no
      have q := card_le_card (insert_subset (dx no) (singleton_subset_iff.mpr rd))
      rw [card_pair xr] at q
      omega
end Kern
