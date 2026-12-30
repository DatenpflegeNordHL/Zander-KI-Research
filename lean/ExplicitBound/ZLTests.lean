/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLGebiet

open Finset
namespace ZL.Zahl
variable {d k B K m n D F : ℕ} {c : Finset (Fin d) → Fin k} {P L H : Finset (Fin k)}
  {U W X Y : Finset (Fin d)} {E : Finset (Finset (Fin d))} {j ρ : ℚ}

def Paar (K n D : ℕ) (j ρ : ℚ) : Prop := ∃ t r, TestP K n D t j r ρ
def Rechteck (K m n D F : ℕ) (j ρ : ℚ) : Prop :=
  ∃ t r, TestQ K m n D F t j r ρ ∨ TestQ K n m F D t j r ρ

theorem Paar.pos (h : Paar K n D j ρ) : 0 ≤ ρ := by
  obtain ⟨_,_,_,_,hp,_⟩ := h
  exact hp

theorem Rechteck.pos (h : Rechteck K m n D F j ρ) : 0 ≤ ρ := by
  obtain ⟨_,_,h|h⟩ := h <;> exact h.2.2.1

theorem Paar.wert (h : Paar K n D j ρ) (mi : Minimal B c P L)
    (sub : E ⊆ fremd c H W) (z : Zone K c L H W j)
    (grad : Deckel c E W D) (wn : n ≤ W.card) :
    2 * (E.card:ℚ) ≤ ρ * W.card^2 := by
  obtain ⟨_,_,test⟩ := h
  exact mi.p_profil sub z (fun a _ => grad.fach_grad a) wn test

theorem Rechteck.wert (h : Rechteck K m n D F j ρ) (mi : Minimal B c P L)
    (dis : Disjoint X Y) (q : Quer X Y E) (sub : E ⊆ fremd c H (X ∪ Y))
    (z : Zone K c L H (X ∪ Y) j)
    (ein : Deckel c E Y D) (aus : Deckel c E X F) (mx : m ≤ X.card) (ny : n ≤ Y.card) :
    (E.card:ℚ) ≤ ρ * X.card * Y.card := by
  obtain ⟨t,r,h|h⟩ := h
  · exact mi.q_profil dis q sub z (fun a _ => ⟨ein.fach_grad a,aus.fach_grad a⟩) mx ny h
  · rw [union_comm] at z sub
    rw [mul_right_comm]
    exact mi.q_profil dis.symm q.symm sub z (fun a _ => ⟨aus.fach_grad a,ein.fach_grad a⟩) ny mx h

def Innen (p : Parameter) (n D b e : ℕ) : Prop :=
  (b = D ∧ e = 0) ∨ (n * p.H ≤ b^2 ∧ e = D)

variable {p : Parameter} {x : Fin d} {a : Fin k} {b e : ℕ}

theorem Innen.kosten (t : Innen p n D b e) (g : Gebiet p c L U)
    (red : Kontakt c U x a W) (grad : Deckel c (fremd c {a} W) W D) (wn : W.card ≤ n) :
    ∃ G ⊆ fremd c {a} W, Deckel c G W b ∧
      2 * ((fremd c {a} W).card:ℚ) ≤ 2 * (G.card:ℚ) + W.card * (e:ℚ) := by
  rcases t with ⟨rfl,rfl⟩|⟨cut,rfl⟩
  · exact ⟨_,Subset.rfl,grad,by simp⟩
  obtain ⟨G,sub,cap,loss⟩ := Kuerz.innen g.drei red Subset.rfl grad
    ((Nat.mul_le_mul_right _ wn).trans cut)
  refine ⟨G,sub,cap,?_⟩
  exact_mod_cast (show 2 * (fremd c {a} W).card ≤ 2 * G.card + W.card * e by omega)

theorem innenpreis (mi : Minimal B c P L) (g : Gebiet p c L U) (red : Kontakt c U x a W)
    (grad : Deckel c (fremd c {a} W) W D) (mx : m ≤ W.card) (wn : W.card ≤ n)
    (t : Innen p n D b e) (ok : Paar p.K m b p.i ρ) :
    2 * ((fremd c {a} W).card:ℚ) ≤ ρ * W.card^2 + W.card * (e:ℚ) := by
  obtain ⟨G,sub,cap,loss⟩ := t.kosten g red grad wn
  exact loss.trans (add_le_add (ok.wert mi sub (g.eins red) cap mx) le_rfl)

end ZL.Zahl
