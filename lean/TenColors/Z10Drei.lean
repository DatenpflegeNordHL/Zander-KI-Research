/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.Z10Basis

open Finset
namespace Kern.ZN.Z10

def Kappe (p d u : ℕ) : Prop :=
  ∀ k (c : Finset (Fin d) → Fin k) (P L H : Finset (Fin k)),
    System c P L H → P.card = p → L.card = 2 → H.card = u → (L ∩ H).card = 1 →
    (∀ X, Offen X → c X ∈ L \ H → X.card ≤ 5) → False

def Einer (p d u : ℕ) : Prop :=
  ∀ k (c : Finset (Fin d) → Fin k) (P H : Finset (Fin k)) (b t : Fin k),
    System c P {b,t} H → P.card = p → H.card = u → b ≠ t → t ∈ H →
    (∀ X, X.card = 1 → c X = b) → False

theorem einer_kappe {p d u} (big : 6 ≤ d) (cap : Kappe p d u) : Einer p d u := by
  intro k c P H b t st cp ch bt th one
  have block (X : Finset (Fin d)) (large : 6 ≤ X.card) :
      Sechs c b fun x => Offen x ∧ x ⊂ X := by
    refine sechs_ebene (r := 1) (F := X.powersetCard 1)
      (by rw [card_powersetCard,Nat.choose_one_right];exact large) ?_
      (fun _ m => (mem_powersetCard.mp m).2)
    intro Y m
    obtain ⟨l,r⟩ := mem_powersetCard.mp m
    exact ⟨one Y r,offen_iff.mpr (by omega),echt l (by omega)⟩
  have low : b ∈ ({b,t} : Finset (Fin k)) := mem_insert_self _ _
  have no := st.gesperrt_einseitig low (block univ (by simpa using big))
  refine cap k c P _ H st cp (card_pair bt) ch (by simp [no,th]) ?_
  intro X o m
  have eq := (mem_insert.mp (mem_sdiff.mp m).1).resolve_right (fun g =>
    (mem_sdiff.mp m).2 (mem_singleton.mp g ▸ th))
  by_contra! large
  exact st.gesperrt low (block X large) o Subset.rfl eq

theorem alt_eins {d p l u k} {c : Finset (Fin (d+1)) → Fin k} {P L H : Finset (Fin k)}
    (base : ∀ s, Aus p d (l+1) u s) (st : System c P L H) (cp : P.card = p)
    (cl : L.card = l) (ch : H.card = u) (big : 0 < d) {X : Finset (Fin (d+1))}
    (x : X.card = 1) : c X ∈ L := by
  by_contra new
  have o : Offen X := offen_iff.mpr (by omega)
  obtain ⟨e,_,_,z⟩ := st.ausschnitt (L' := insert (c X) L) (H' := H)
    (n := d) (subset_univ X) (by rw [card_univ,Fintype.card_fin];omega)
    (fun s m => (mem_insert.mp m).elim (fun a => .inr ⟨X,o,a.symm,Subset.rfl⟩)
      (fun a => .inl a)) (fun _ m => .inl m)
  exact (base _) k _ _ _ _ z cp (by rw [card_insert_of_notMem new,cl]) ch rfl

theorem drei_eins (end21 : Einer 7 21 4) : Innen 10 30 4 1 := by
  intro k c P L H st cp cl ch cs old _
  have f : Stufe (P.card-1) (30-4) (L.card-1) H.card (L ∩ H).card := by
    rw [cp,cl,ch,cs]
    exact ⟨fun _ => p94 2,fun _ => p94 1⟩
  have g : Stufe (P.card-2) (30-6) (L.card-2) H.card (L ∩ H).card := by
    rw [cp,cl,ch,cs]
    exact ⟨fun _ => (p83 2).dual,fun _ => (p83 1).dual⟩
  refine lokal21 (feld21 (by decide) st cl cs old (vier st f (by decide))
    (sechs st g (by decide)) ?_)
  intro t hT X x9 sp nt ten
  obtain ⟨_,_,e,out,_,z⟩ := st.sperren (n := 21) sdiff_subset
    (offen_iff.mpr (by omega)) (by omega) sp
  have sz : (P \ (L \ H)).card = 7 := by
    rw [card_sdiff_of_subset (sdiff_subset.trans st.teilL),Diff,cp,cl,cs]
  have u : L \ (L \ H) = {t} := by rw [← hT];ext; simp
  rw [u] at z
  refine end21 _ _ _ _ _ _ z sz ch nt (Eins8.t_mem hT).2 ?_
  intro Y y
  have d : Disjoint X (Y.map e) := disjoint_right.mpr fun _ m => by
    obtain ⟨i,_,rfl⟩ := mem_map.mp m
    exact out i
  have low := alt_eins (d := 20) (l := 2) (fun s => (sieben20voll s).dual)
    z sz (card_pair nt) ch (by decide) y
  exact (mem_insert.mp low).resolve_right fun h =>
    ten (X ∪ Y.map e) subset_union_left (by rw [card_union_of_disjoint d,card_map];omega)
      (mem_singleton.mp h)

theorem drei_kappe (end21 : Kappe 7 21 4) : Innen 10 30 4 1 :=
  drei_eins (einer_kappe (by decide) end21)

end Kern.ZN.Z10
