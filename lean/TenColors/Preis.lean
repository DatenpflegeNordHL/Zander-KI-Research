/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.Dreisatz

open Finset
namespace Kern
variable {d k : ℕ} {c c' : Finset (Fin d) → Fin k} {P L H : Finset (Fin k)}

abbrev Geschlossen (c : Finset (Fin d) → Fin k) (P L H : Finset (Fin k)) :=
  Auf (fun _ => True) c P L H

/-- F = P ∖ (L ∪ H), A = L ∖ H, U = H ∖ L, T = L ∩ H. -/
def preisE (d : ℕ) (P L H : Finset (Fin k)) : ℤ :=
  64 * (d : ℤ) - 256 * ((P \ (L ∪ H)).card : ℤ) - 128 * ((L \ H).card : ℤ)
    - 145 * ((H \ L).card : ℤ) - 17 * ((L ∩ H).card : ℤ)

def Preisfehler (d : ℕ) : Prop :=
  ∃ (k : ℕ) (c : Finset (Fin d) → Fin k) (P L H : Finset (Fin k)),
    Geschlossen c P L H ∧ 333 ≤ preisE d P L H

theorem preis_geschlossen_iff :
    Geschlossen c P L H ↔ L ⊆ P ∧ H ⊆ P ∧ (∀ x, c x ∈ P) ∧ ¬ Raute 6 c ∧
      (∀ b, c b ∈ L → ¬ Sechs c (c b) fun x => x ⊂ b) ∧
      (∀ a, c a ∈ H → ¬ Sechs c (c a) fun x => a ⊂ x) ∧
      (∀ t ∈ L ∩ H, ¬ Sechs c t (fun _ => True)) := by
  constructor
  · intro st
    refine ⟨st.teilL, st.teilH, fun x => st.farben x trivial, ?_,
      fun b l s => st.unten b trivial l (s.mono fun _ h => ⟨trivial, h⟩),
      fun a h s => st.oben a trivial h (s.mono fun _ r => ⟨trivial, r⟩),
      fun t h => st.beide t (mem_inter.mp h).1 (mem_inter.mp h).2⟩
    rintro ⟨a, b, m, eq, farbe, lage, anti⟩
    have inj : Function.Injective m := fun i j e => by
      by_contra ne
      exact anti i j ne (Eq.subset e)
    refine st.frei a b trivial trivial eq ⟨univ.image m, ?_, ?_, ?_⟩
    · rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin]
    · intro x hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact ⟨farbe i, trivial, lage i⟩
    · intro x hx y hy ne
      obtain ⟨i, _, rfl⟩ := mem_image.mp (mem_coe.mp hx)
      obtain ⟨j, _, rfl⟩ := mem_image.mp (mem_coe.mp hy)
      exact anti i j (fun e => ne (congrArg m e))
  · rintro ⟨l, h, farben, frei, unten, oben, beide⟩
    exact ⟨l, h, fun x _ => farben x, (Auf.wuerfel frei).frei,
      fun b _ r s => unten b r (s.mono fun _ u => u.2),
      fun a _ r s => oben a r (s.mono fun _ u => u.2),
      fun t a b => beide t (mem_inter.mpr ⟨a, b⟩)⟩

theorem preis_listen (d : ℕ) (l : L ⊆ P) (h : H ⊆ P) :
    preisE d P L H = 64 * (d : ℤ) - 256 * (P.card : ℤ) +
      128 * (L.card : ℤ) + 111 * (H.card : ℤ) := by
  have sub := union_subset l h
  have := card_union_add_card_inter L H
  have := card_sdiff_add_card_inter L H
  have opp := card_sdiff_add_card_inter H L
  rw [inter_comm H L] at opp
  have := card_le_card sub
  unfold preisE
  rw [card_sdiff_of_subset sub]
  omega

/-- An antichain of six sets avoids both ends, also under arbitrary
further conditions. So the colours of the two ends may be changed freely. -/
theorem Sechs.innen {t : Fin k} {Q : Finset (Fin d) → Prop}
    (s : Sechs c' t Q) (eq : ∀ x, Offen x → c' x = c x) :
    Sechs c t fun x => Offen x ∧ Q x := by
  obtain ⟨B, size, mem, anti⟩ := s
  refine ⟨B, size, ?_, anti⟩
  intro x hx
  obtain ⟨y, hy, ne⟩ := exists_mem_ne (s := B) (by omega) x
  have o : Offen x := by
    constructor
    · intro e
      exact anti hx hy ne.symm (e ▸ empty_subset y)
    · intro e
      exact anti hy hx ne (e ▸ subset_univ y)
  exact ⟨(eq x o).symm.trans (mem x hx).1, o, (mem x hx).2⟩

theorem Auf.schliessen (st : System c P L H)
    (eq : ∀ x, Offen x → c' x = c x) (lo : c' ∅ ∈ L) (hi : c' univ ∈ H) :
    Geschlossen c' P L H := by
  have unten (b) (l : c' b ∈ L) :
      ¬ Sechs c' (c' b) (fun x => True ∧ x ⊂ b) := by
    intro s
    by_cases eb : b = univ
    · subst b
      exact st.beide _ l hi ((s.innen eq).mono fun _ m => m.1)
    have ob : Offen b := by
      refine ⟨?_, eb⟩
      rintro rfl
      obtain ⟨B, size, mem, _⟩ := s
      obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < B.card)
      exact not_ssubset_empty _ (mem x hx).2.2
    have r := s.innen eq
    rw [eq b ob] at l r
    exact st.unten b ob l (r.mono fun _ m => ⟨m.1, m.2.2⟩)
  have oben (a) (h : c' a ∈ H) :
      ¬ Sechs c' (c' a) (fun x => True ∧ a ⊂ x) := by
    intro s
    by_cases ea : a = ∅
    · subst a
      exact st.beide _ lo h ((s.innen eq).mono fun _ m => m.1)
    have oa : Offen a := by
      refine ⟨ea, ?_⟩
      rintro rfl
      obtain ⟨B, size, mem, _⟩ := s
      obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < B.card)
      exact (mem x hx).2.2.not_subset (subset_univ x)
    have r := s.innen eq
    rw [eq a oa] at h r
    exact st.oben a oa h (r.mono fun _ m => ⟨m.1, m.2.2⟩)
  refine ⟨st.teilL, st.teilH, ?_, ?_, fun b _ => unten b, fun a _ => oben a,
    fun t l h s => st.beide t l h ((s.innen eq).mono fun _ m => m.1)⟩
  · intro x _
    by_cases e : x = ∅
    · subst x
      exact st.teilL lo
    by_cases f : x = univ
    · subst x
      exact st.teilH hi
    rw [eq x ⟨e, f⟩]
    exact st.farben x ⟨e, f⟩
  · intro a b _ _ ab s
    by_cases ea : a = ∅
    · subst a
      rw [ab] at lo s
      exact unten b lo (s.mono fun _ m => ⟨trivial, m.2.2⟩)
    by_cases eb : b = univ
    · subst b
      rw [← ab] at hi
      exact oben a hi (s.mono fun _ m => ⟨trivial, m.2.1⟩)
    have ends : a ≠ univ ∧ b ≠ ∅ := by
      obtain ⟨B, size, mem, _⟩ := s
      obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < B.card)
      obtain ⟨ax, xb⟩ := (mem x hx).2.2
      exact ⟨fun e => ax.not_subset (e ▸ subset_univ x),
        fun e => not_ssubset_empty _ (e ▸ xb)⟩
    have r := s.innen eq
    rw [eq a ⟨ea, ends.1⟩] at ab r
    rw [eq b ⟨ends.2, eb⟩] at ab
    exact st.frei a b ⟨ea, ends.1⟩ ⟨ends.2, eb⟩ ab
      (r.mono fun _ m => ⟨m.1, m.2.2⟩)

/-- The available colours stay exactly the same. -/
theorem preis_ergaenzung {q : ℕ} {c : Finset (Fin (4*q+2)) → Fin k}
    (st : System c P L H) (p : P.card = q+2) (l : L.card = 3) (h : H.card = 3) :
    ∃ c' : Finset (Fin (4*q+2)) → Fin k, (∀ x, Offen x → c' x = c x) ∧
      Geschlossen c' P L H ∧ preisE (4*q+2) P L H = 333 := by
  obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < L.card)
  obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < H.card)
  let c' := fun x => if x = ∅ then u else if x = univ then v else c x
  have eq : ∀ x, Offen x → c' x = c x := fun x hx => by simp [c', hx.1, hx.2]
  refine ⟨c', eq, st.schliessen eq (by simpa [c'] using hu) ?_, ?_⟩
  · have ne : (univ : Finset (Fin (4*q+2))) ≠ ∅ := by simp
    simpa [c', ne] using hv
  · rw [preis_listen _ st.teilL st.teilH, p, l, h]
    omega

theorem preis_Q (kein : ∀ d, 6 ≤ d → ¬ Preisfehler d) :
    ∀ q, 4 ≤ q → ∀ s, Aus (q+2) (4*q+2) 3 3 s := by
  intro q hq s k c P L H st p l h _
  obtain ⟨c', _, g, e⟩ := preis_ergaenzung st p l h
  exact kein (4*q+2) (by omega) ⟨k, c', P, L, H, g, e.ge⟩

theorem preis_formel (kein : ∀ d, 6 ≤ d → ¬ Preisfehler d) (k : ℕ) :
    IsLeast (dimensionen k 5) (4*k) ∧ IsLeast (dimensionen k 6) (4*k) :=
  formel_drei (preis_Q kein) k

end Kern
