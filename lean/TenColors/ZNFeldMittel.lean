/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNFeldMehr

open Finset
namespace Kern.ZN.Feld
open Neuner
variable {f : Bild21} {B : Finset Stelle21} {A : Fin 3}

def rest (B : Finset Stelle21) (X : Stelle21) :=
  ((X.powersetCard 9).filter (· ∈ B)).card

theorem rest_le (h : Feld f B) (X : Stelle21) : rest B X ≤ 5 :=
  (card_le_card (show (X.powersetCard 9).filter (· ∈ B) ⊆ B from
    fun _ m => (mem_filter.mp m).2)).trans h.few

theorem sum_del (X : Stelle21) (k : ℕ) (p : Stelle21 → Prop) [DecidablePred p] :
    (∑ i ∈ X, (((X.erase i).powersetCard k).filter p).card) =
      (X.card-k) * ((X.powersetCard k).filter p).card := by
  let D := (X.powersetCard k).filter p
  have eq (i : Punkt) : ((X.erase i).powersetCard k).filter p =
      D.filter (fun Y => i ∉ Y) := by
    ext Y
    simp only [D,mem_filter,mem_powersetCard,subset_erase]
    tauto
  simp_rw [eq]
  rw [count_swap X D (fun i Y => i ∉ Y)]
  have a (Y : Stelle21) (m : Y ∈ D) : (X.filter (· ∉ Y)).card = X.card-k := by
    obtain ⟨l,r⟩ := mem_powersetCard.mp (mem_filter.mp m).1
    rw [show X.filter (· ∉ Y) = X \ Y by ext;simp,card_sdiff_of_subset l,r]
  exact (sum_congr rfl a).trans (by simp [D,mul_comm])

theorem sum_anz (f : Bild21) (A : Fin 3) (X : Stelle21) :
    (∑ i ∈ X, anz f (X.erase i) A) = (X.card-2) * anz f X A :=
  sum_del X 2 (fun Q => f Q = some A)

theorem sum_rest (B : Finset Stelle21) (X : Stelle21) :
    (∑ i ∈ X, rest B (X.erase i)) = (X.card-9) * rest B X :=
  sum_del X 9 (· ∈ B)

theorem schritt {X : Stelle21} (a : ℕ) (b : ∀ i ∈ X, a ≤ anz f (X.erase i) A) :
    X.card*a ≤ (X.card-2) * anz f X A := by
  have u := sum_le_sum (s := X) (f := fun _ => a) b
  simpa only [sum_const, smul_eq_mul, sum_anz] using u

theorem acht (h : Feld f B) (maj : ∀ X : Stelle21, X.card = 9 → X ∉ B → Mehr f X A)
    {X : Stelle21} (x : X.card = 8) : 11 ≤ anz f X A := by
  obtain ⟨i,ix,g⟩ : ∃ i ∉ X, insert i X ∉ B := by
    by_contra! no
    have e : Xᶜ.image (fun i => insert i X) ⊆ B := by
      intro Y y
      obtain ⟨i,m,rfl⟩ := mem_image.mp y
      exact no i (mem_compl.mp m)
    have b := (card_le_card e).trans h.few
    rw [card_image_of_injOn,card_compl,x,show Fintype.card Punkt = 21 by simp [Punkt]] at b
    · omega
    intro i hi j _ t
    change insert i X = insert j X at t
    exact (mem_insert.mp (show i ∈ insert j X by rw [← t];simp)).resolve_right (mem_compl.mp hi)
  have nine : (insert i X).card = 9 := by rw [card_insert_of_notMem ix,x]
  have u := (maj _ nine g).1
  have t := anz_ohne (f := f) (insert i X) A i
  rw [erase_insert ix] at t
  have sub : ((insert i X).powersetCard 2).filter (fun Q => f Q = some A ∧ i ∈ Q) ⊆
      (insert i X).powersetCard 2 \ X.powersetCard 2 := by
    intro Q m
    obtain ⟨s,_,p⟩ := mem_filter.mp m
    exact mem_sdiff.mpr ⟨s,fun v => ix ((mem_powersetCard.mp v).1 p)⟩
  have b := card_le_card sub
  rw [card_sdiff_of_subset (powersetCard_mono (subset_insert i X)),card_powersetCard,
    card_powersetCard,nine,x,show Nat.choose 9 2 = 36 by decide,show Nat.choose 8 2 = 28 by decide] at b
  have u8 : Neuner.grad f (insert i X) A i ≤ 8 := b
  clear b
  omega

theorem neun_rest (h : Feld f B) (maj : ∀ X : Stelle21, X.card = 9 → X ∉ B → Mehr f X A)
    {X : Stelle21} (x : X.card = 9) : 19 ≤ anz f X A + 4*rest B X := by
  by_cases g : X ∈ B
  · have u := schritt (f := f) (A := A) (X := X) 11
      (fun i m => h.acht maj (by rw [card_erase_of_mem m,x]))
    have v : 0 < rest B X := card_pos.mpr
      ⟨X,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨Subset.rfl,x⟩,g⟩⟩
    rw [x] at u
    omega
  exact (maj _ x g).1.trans (Nat.le_add_right _ _)

theorem kredit {X : Stelle21} (p q r : ℕ)
    (b : ∀ i ∈ X, r ≤ p*anz f (X.erase i) A + q*rest B (X.erase i)) :
    X.card*r ≤ p*((X.card-2)*anz f X A) + q*((X.card-9)*rest B X) := by
  have u := sum_le_sum (s := X) (f := fun _ => r) b
  simpa only [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum,sum_anz,sum_rest] using u

theorem zehn_rest (h : Feld f B) (maj : ∀ X : Stelle21, X.card = 9 → X ∉ B → Mehr f X A)
    {X : Stelle21} (x : X.card = 10) : 48 ≤ 2*anz f X A + 1*rest B X := by
  have u := kredit (f := f) (B := B) (A := A) (X := X) 1 4 19
    (fun i m => by rw [one_mul];exact h.neun_rest maj (by rw [card_erase_of_mem m,x]))
  rw [x] at u
  omega

theorem elf_rest (h : Feld f B) (maj : ∀ X : Stelle21, X.card = 9 → X ∉ B → Mehr f X A)
    {X : Stelle21} (x : X.card = 11) : 90 ≤ 3*anz f X A + 1*rest B X := by
  have u := kredit (f := f) (B := B) (A := A) (X := X) 2 1 48
    (fun i m => h.zehn_rest maj (by rw [card_erase_of_mem m,x]))
  rw [x] at u
  have := h.rest_le X
  omega

theorem zwoelf_rest (h : Feld f B) (maj : ∀ X : Stelle21, X.card = 9 → X ∉ B → Mehr f X A)
    {X : Stelle21} (x : X.card = 12) : 36 ≤ anz f X A := by
  have u := kredit (f := f) (B := B) (A := A) (X := X) 3 1 90
    (fun i m => h.elf_rest maj (by rw [card_erase_of_mem m,x]))
  rw [x] at u
  have := h.rest_le X
  omega

theorem mittel (h : Feld f B) :
    ∃ A, (∀ X : Stelle21, X.card = 9 → X ∉ B → Mehr f X A) ∧
      (∀ X : Stelle21, X.card = 12 → 36 ≤ anz f X A) ∧ 122 ≤ anz f univ A := by
  obtain ⟨A,m⟩ := h.mehrheit
  have a12 (X : Stelle21) (x : X.card = 12) : 36 ≤ anz f X A := h.zwoelf_rest m x
  have a13 (X : Stelle21) (x : X.card = 13) : 43 ≤ anz f X A := by
    have u := schritt (f := f) (A := A) (X := X) 36
      (fun i p => a12 _ (by rw [card_erase_of_mem p,x]))
    rw [x] at u
    omega
  have a14 (X : Stelle21) (x : X.card = 14) : 51 ≤ anz f X A := by
    have u := schritt (f := f) (A := A) (X := X) 43
      (fun i p => a13 _ (by rw [card_erase_of_mem p,x]))
    rw [x] at u
    omega
  have a15 (X : Stelle21) (x : X.card = 15) : 59 ≤ anz f X A := by
    have u := schritt (f := f) (A := A) (X := X) 51
      (fun i p => a14 _ (by rw [card_erase_of_mem p,x]))
    rw [x] at u
    omega
  have a16 (X : Stelle21) (x : X.card = 16) : 68 ≤ anz f X A := by
    have u := schritt (f := f) (A := A) (X := X) 59
      (fun i p => a15 _ (by rw [card_erase_of_mem p,x]))
    rw [x] at u
    omega
  have a17 (X : Stelle21) (x : X.card = 17) : 78 ≤ anz f X A := by
    have u := schritt (f := f) (A := A) (X := X) 68
      (fun i p => a16 _ (by rw [card_erase_of_mem p,x]))
    rw [x] at u
    omega
  have a18 (X : Stelle21) (x : X.card = 18) : 88 ≤ anz f X A := by
    have u := schritt (f := f) (A := A) (X := X) 78
      (fun i p => a17 _ (by rw [card_erase_of_mem p,x]))
    rw [x] at u
    omega
  have a19 (X : Stelle21) (x : X.card = 19) : 99 ≤ anz f X A := by
    have u := schritt (f := f) (A := A) (X := X) 88
      (fun i p => a18 _ (by rw [card_erase_of_mem p,x]))
    rw [x] at u
    omega
  have a20 (X : Stelle21) (x : X.card = 20) : 110 ≤ anz f X A := by
    have u := schritt (f := f) (A := A) (X := X) 99
      (fun i p => a19 _ (by rw [card_erase_of_mem p,x]))
    rw [x] at u
    omega
  have a21 (X : Stelle21) (x : X.card = 21) : 122 ≤ anz f X A := by
    have u := schritt (f := f) (A := A) (X := X) 110
      (fun i p => a20 _ (by rw [card_erase_of_mem p,x]))
    rw [x] at u
    omega
  exact ⟨A,m,a12,a21 _ (by simp [Punkt])⟩
end Kern.ZN.Feld
