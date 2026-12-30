/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLStein

namespace ZL
structure Liste where
  a : ℕ
  v : ℕ
  l : ℕ
  daten : List ℕ

namespace Liste
variable (t : Liste)

def g (i : ℕ) : ℚ := (t.daten[i]?.getD 1000000 : ℕ) / (1000000:ℚ)

def V : ℚ := (t.v:ℚ)/1000
def L : ℚ := (t.l:ℚ)/1000

def test (i : ℕ) : Bool :=
  decide (0 ≤ t.g (i+1) - t.g i ∧ t.g (i+1) - t.g i ≤ t.L ∧
    (i:ℚ) ≤ Minimal.tax t.V i + i * t.g i - t.a * t.g (i+1))

def ok : Bool :=
  decide (t.daten.length = 38) && decide ((t.a:ℚ) ≤ 5 + t.V) && (List.range 38).all t.test

theorem geprueft (ok : t.ok) (i : ℕ) :
    0 ≤ t.g (i+1) - t.g i ∧ t.g (i+1) - t.g i ≤ t.L ∧
    (i:ℚ) ≤ Minimal.tax t.V i + i * t.g i - t.a * t.g (i+1) := by
  obtain ⟨aux,tab⟩ := Bool.and_eq_true _ _ |>.mp ok
  obtain ⟨size,le⟩ := Bool.and_eq_true _ _ |>.mp aux
  have n : t.daten.length = 38 := of_decide_eq_true size
  have bd : (t.a:ℚ) ≤ 5 + t.V := of_decide_eq_true le
  by_cases h : i < 38
  · exact of_decide_eq_true ((List.all_eq_true.mp tab) i (List.mem_range.mpr h))
  · have eq (j : ℕ) (hj : 38 ≤ j) : t.g j = 1 := by
      unfold g
      rw [List.getElem?_eq_none (by omega : t.daten.length ≤ j)]
      norm_num
    rw [eq i (by omega),eq _ (by omega),sub_self,Minimal.tax,
      ite_eq_left (by omega : 5 < i),min_eq_left (by omega : 5 ≤ i)]
    refine ⟨le_rfl,by unfold L; positivity,?_⟩
    push_cast
    linarith

def stein (ok : t.ok) : Stein t.a t.V t.L where
  g := t.g
  vp := by unfold V; positivity
  lp := by unfold L; positivity
  pos := fun i => by unfold g; positivity
  schritt := fun i => ⟨(t.geprueft ok i).1,(t.geprueft ok i).2.1⟩
  deckt := fun i => (t.geprueft ok i).2.2

end Liste
end ZL
