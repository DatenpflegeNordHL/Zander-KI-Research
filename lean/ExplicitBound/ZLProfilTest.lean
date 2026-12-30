/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLZoneZug
import ExplicitBound.ZLSteinTest

namespace ZL
structure Nummer where
  a : ℕ
  V : ℚ
  M : ℚ
  C : ℚ
  richtig : Profil a V M C

def Liste.nummer (t : Liste) (ok : t.ok) (M : ℚ) : Nummer where
  a := t.a
  V := t.V
  M := M
  C := t.L * M
  richtig := {
    g := t.g
    l := fun _ => t.L
    vp := (t.stein ok).vp
    schritt := fun i => ⟨((t.stein ok).schritt i).1,((t.stein ok).schritt i).2,le_rfl⟩
    deckt := fun i => by
      have hh : 0 ≤ t.g (i+1) := (t.stein ok).pos _
      rw [mul_comm M,add_sub_cancel_right,max_eq_right hh]
      exact (t.stein ok).deckt i
  }

structure Folge where
  a : ℕ
  v : ℕ
  m : ℕ
  c : ℕ
  werte : List ℕ
  schritte : List ℕ

namespace Folge
variable (t : Folge)
def g (i : ℕ) : ℚ := (t.werte[i]?.getD 1000000 : ℕ) / (1000000:ℚ)
def l (i : ℕ) : ℚ := (t.schritte[i]?.getD 0 : ℕ) / (1000000:ℚ)
def V : ℚ := (t.v:ℚ)/1000000
def M : ℚ := (t.m:ℚ)/1000000
def C : ℚ := (t.c:ℚ)/1000000

def test (i : ℕ) : Bool :=
  decide (0 ≤ t.g (i+1) - t.g i ∧ t.g (i+1) - t.g i ≤ t.l i ∧ t.l (i+1) ≤ t.l i ∧
    (i:ℚ) ≤ Minimal.tax t.V i + i * t.g i -
      t.a * max 0 (t.g (i+1) + t.M * t.l (i+1) - t.C))

def ok : Bool :=
  decide (t.werte.length ≤ 40 ∧ t.schritte.length ≤ 40 ∧ (t.a:ℚ) * max 0 (1-t.C) ≤ 5 + t.V) &&
    (List.range 40).all t.test

theorem geprueft (ok : t.ok) (i : ℕ) :
    0 ≤ t.g (i+1) - t.g i ∧ t.g (i+1) - t.g i ≤ t.l i ∧ t.l (i+1) ≤ t.l i ∧
    (i:ℚ) ≤ Minimal.tax t.V i + i * t.g i -
      t.a * max 0 (t.g (i+1) + t.M * t.l (i+1) - t.C) := by
  obtain ⟨aux,tab⟩ := Bool.and_eq_true _ _ |>.mp ok
  have info : t.werte.length ≤ 40 ∧ t.schritte.length ≤ 40 ∧
      (t.a:ℚ) * max 0 (1-t.C) ≤ 5 + t.V := of_decide_eq_true aux
  obtain ⟨w,s,le⟩ := info
  by_cases h : i < 40
  · exact of_decide_eq_true ((List.all_eq_true.mp tab) i (List.mem_range.mpr h))
  · have eq (j : ℕ) (hj : 40 ≤ j) : t.g j = 1 := by
      unfold g
      rw [List.getElem?_eq_none (by omega : t.werte.length ≤ j)]
      norm_num
    have eq' (j : ℕ) (hj : 40 ≤ j) : t.l j = 0 := by
      unfold l
      rw [List.getElem?_eq_none (by omega : t.schritte.length ≤ j)]
      norm_num
    rw [eq i (by omega),eq _ (by omega),eq' i (by omega),eq' _ (by omega),sub_self,Minimal.tax,
      ite_eq_left (by omega : 5 < i),min_eq_left (by omega : 5 ≤ i),mul_zero,add_zero]
    refine ⟨le_rfl,le_rfl,le_rfl,?_⟩
    push_cast
    linarith

def nummer (ok : t.ok) : Nummer where
  a := t.a
  V := t.V
  M := t.M
  C := t.C
  richtig := {
    g := t.g
    l := t.l
    vp := by unfold V; positivity
    schritt := fun i => ⟨(t.geprueft ok i).1,(t.geprueft ok i).2.1,(t.geprueft ok i).2.2.1⟩
    deckt := fun i => (t.geprueft ok i).2.2.2
  }

end Folge
end ZL
