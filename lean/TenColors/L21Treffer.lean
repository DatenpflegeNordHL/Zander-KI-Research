/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.L21Basis

open Finset
namespace Kern.ZN.L21
open Neuner
noncomputable section
open scoped Classical
variable {f : Bild21} {B : Finset Stelle21} {a b c : Fin 3} {X Y S T : Stelle21} {x : Punkt}

def Rein (f : Bild21) (a : Fin 3) (Y : Stelle21) : Prop :=
  ∀ Q ⊆ Y, Q.card = 2 → f Q = some a

def Form (f : Bild21) (a : Fin 3) (Q : Stelle21) : Prop :=
  (Q.card = 2 ∧ f Q ≠ some a) ∨ (Q.card = 4 ∧ Rein f a Q)

def treffer (f : Bild21) (a c : Fin 3) (Y : Stelle21) :=
  Y.powerset.filter fun Q => Form f a Q ∧ f Q = some c

def neu (f : Bild21) (a c : Fin 3) (Y : Stelle21) (x : Punkt) :=
  (treffer f a c (insert x Y)).filter fun Q => x ∈ Q

theorem mem_t {Q : Stelle21} : Q ∈ treffer f a c Y ↔ Q ⊆ Y ∧ Form f a Q ∧ f Q = some c := by
  simp only [treffer,mem_filter,mem_powerset]

theorem mem_n {Q : Stelle21} :
    Q ∈ neu f a c Y x ↔ (Q ⊆ insert x Y ∧ Form f a Q ∧ f Q = some c) ∧ x ∈ Q := by
  simp only [neu,mem_filter,mem_t]

theorem rein_mono (r : Rein f a Y) (s : X ⊆ Y) : Rein f a X :=
  fun Q u => r Q (u.trans s)

theorem rein_sperrt (r : Rein f a Y) (y : 4 ≤ Y.card) : GesperrtAlle f a Y := by
  apply Feld.sperrt (by omega)
  unfold anz
  rw [filter_eq_self.mpr (fun Q m => r _ (mem_powersetCard.mp m).1 (mem_powersetCard.mp m).2),
    card_powersetCard]
  exact (by decide : 6 ≤ Nat.choose 4 2).trans (Nat.choose_le_choose 2 y)

theorem getroffen (h : Feld f B) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {Q : Stelle21} (t : Form f a Q) : f Q = some b ∨ f Q = some c := by
  obtain ⟨i,u,v⟩ : ∃ i, i ≠ a ∧ f Q = some i := by
    rcases t with ⟨q,e⟩|⟨q,r⟩
    · obtain ⟨i,v⟩ := h.klein Q (by intro w;rw [w,card_empty] at q;omega) q.le
      exact ⟨i,fun w => e (w ▸ v),v⟩
    exact h.vier Q q a (rein_sperrt r q.ge)
  rcases (by omega : i = b ∨ i = c) with rfl|rfl
  · exact Or.inl v
  exact Or.inr v

theorem grund (h : Feld f B) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (r : Rein f a Y) (y : Y.card = 5) :
    (treffer f a b Y).card + (treffer f a c Y).card = 5 := by
  have eq : treffer f a b Y ∪ treffer f a c Y = Y.powersetCard 4 := by
    ext Q
    rw [mem_union,mem_t,mem_t,mem_powersetCard]
    constructor
    · rintro (⟨u,v,_⟩|⟨u,v,_⟩) <;> exact ⟨u,(v.resolve_left (fun w => w.2 (r Q u w.1))).1⟩
    rintro ⟨u,q⟩
    have t : Form f a Q := Or.inr ⟨q,rein_mono r u⟩
    exact (getroffen h ab ac bc t).imp (fun w => ⟨u,t,w⟩) (fun w => ⟨u,t,w⟩)
  have d : Disjoint (treffer f a b Y) (treffer f a c Y) := by
    refine disjoint_left.mpr fun Q p q => bc (Option.some.inj ?_)
    exact (mem_t.mp p).2.2.symm.trans (mem_t.mp q).2.2
  rw [← card_union_of_disjoint d,eq,card_powersetCard,y]
  rfl

theorem sperre_t (y : 5 ≤ Y.card) (k : 6 ≤ (treffer f a c Y).card) : GesperrtAlle f c Y := by
  obtain ⟨F,u,s⟩ := exists_subset_card_eq k
  have p {Q} (m : Q ∈ F) := mem_t.mp (u m)
  refine ⟨F,s,fun Q m => ?_,fun Q m R n ne i => ?_⟩
  · obtain ⟨v,t,w⟩ := p m
    have qt : Q.card = 2 ∨ Q.card = 4 := t.imp And.left And.left
    refine ⟨w,fun e => ?_,Finset.ssubset_iff_subset_ne.mpr ⟨v,fun e => ?_⟩⟩
    · rw [e,card_empty] at qt
      omega
    rw [e] at qt
    omega
  have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨i,ne⟩)
  have q := (p m).2.1
  have r := (p n).2.1
  rcases q with ⟨q,g⟩|⟨q,_⟩ <;> rcases r with ⟨r,_⟩|⟨r,w⟩ <;> try omega
  exact g (w _ i q)

theorem neue_summe (d : Disjoint Y S) (u : Y ∪ S ⊆ T) (k : ℕ)
    (v : ∀ i ∈ S, k ≤ (neu f a c Y i).card) :
    (treffer f a c Y).card + S.card*k ≤ (treffer f a c T).card := by
  induction S using Finset.induction_on generalizing T with
  | empty =>
    rw [card_empty,zero_mul,add_zero]
    exact card_le_card fun Q m => mem_t.mpr ⟨(mem_t.mp m).1.trans (subset_union_left.trans u),
      (mem_t.mp m).2⟩
  | @insert i S n ih =>
    obtain ⟨p,q⟩ := disjoint_insert_right.mp d
    have su : Y ∪ S ⊆ T.erase i := by
      rw [subset_erase]
      exact ⟨union_subset_union_right (subset_insert i S) |>.trans u,by simp [p,n]⟩
    have z := ih q su (fun j m => v j (mem_insert_of_mem m))
    have r : Disjoint (treffer f a c (T.erase i)) (neu f a c Y i) := by
      exact disjoint_left.mpr fun Q m e =>
        (notMem_erase i T) ((mem_t.mp m).1 (mem_n.mp e).2)
    have w : treffer f a c (T.erase i) ∪ neu f a c Y i ⊆ treffer f a c T := by
      refine union_subset (fun Q m => ?_) (fun Q m => ?_)
      · exact mem_t.mpr ⟨(mem_t.mp m).1.trans (erase_subset _ _),(mem_t.mp m).2⟩
      have l : insert i Y ⊆ T := insert_subset (u (mem_union_right _ (mem_insert_self _ _)))
        (subset_union_left.trans u)
      exact mem_t.mpr ⟨(mem_n.mp m).1.1.trans l,(mem_n.mp m).1.2⟩
    rw [card_insert_of_notMem n,add_mul,one_mul,← add_assoc]
    exact (Nat.add_le_add z (v i (mem_insert_self _ _))).trans
      (by rw [← card_union_of_disjoint r];exact card_le_card w)
end
end Kern.ZN.L21
