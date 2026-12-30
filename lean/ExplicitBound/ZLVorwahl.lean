/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLTests
import ExplicitBound.ZLSchicht

open Finset
namespace ZL.Zahl
variable {d k B i j n r D : ℕ} {c : Finset (Fin d) → Fin k} {a b : Fin k} {P L : Finset (Fin k)}
  {X Y W U : Finset (Fin d)} {x y : Fin d} {p : Parameter} {ρ : ℚ}

theorem vorwahl (m : Minimal B c P L) (g : Gebiet p c L U)
    (red : Kontakt c U x a W) (blue : Kontakt c U y b W)
    (ab : a ≠ b) (xy : x ≠ y)
    (grad : ∀ z ∈ W, grad c (W.powersetCard 2) z a ≤ 2)
    (ok : Paar p.K n p.H p.w ρ)
    (preis : (r:ℚ) + 2 + ρ * n < n) :
    ∀ X ⊆ W, X.card = n → Erfolg c b X r := by
  intro X xw xn
  by_contra fail
  obtain ⟨u,s,su⟩ := (blue.teil xw).zwei (red.teil xw) ab.symm xy.symm
  have n2 : ({b,a} : Finset (Fin k)).card = 2 := by simp [ab.symm]
  have z := g.zwei n2 s su
  have dcap := g.drei.innen s su (by omega)
  have pay := ok.wert m Subset.rfl z dcap xn.ge
  have sub : fremd c {b} X ⊆ W.powersetCard 2 :=
    (fremd_mono c xw Subset.rfl).trans (fremd_sub _ _ _)
  have sum := bilanz (union_empty X) (disjoint_empty_right X) (keinErfolg fail)
    (fun z hz => (grad_mono sub z a).trans (grad z (xw hz)))
  rw [zwischen_leer,card_empty,add_zero] at sum
  have s' : (X.card:ℚ) * X.card ≤ X.card * ((r:ℚ)+2) + 2 * (fremd c {b,a} X).card := by
    exact_mod_cast sum
  rw [xn] at pay s'
  have np : 0 < (n:ℚ) := by
    have := mul_nonneg ok.pos (Nat.cast_nonneg n : (0:ℚ) ≤ n)
    linarith [Nat.cast_nonneg (α := ℚ) r]
  linarith only [s',pay,mul_lt_mul_of_pos_left preis np]

def GrenzeVor (c : Finset (Fin d) → Fin k) (U : Finset (Fin d)) (r D : ℕ) : Prop :=
  ∀ {x y a b W T}, Kontakt c U x a W → y ∈ W → a ≠ b → T ⊆ W → Kontakt c U y b T →
    (¬ Erfolg c a W r) → T.card ≤ D

theorem standard (dach : Dach 2 D c U) (r : ℕ) : GrenzeVor c U r D := by
  intro x y a b W T red _ ab tw blue _
  exact dach.paar (red.teil tw) blue ab

theorem davor (ex : Ausschluss c U 18 3)
    (aufbau : ∀ {x y a b W}, Kontakt c U x a W → Kontakt c U y b W →
      a ≠ b → x ≠ y → (∀ z ∈ W, grad c (W.powersetCard 2) z a ≤ 2) →
      Schicht c b W (D+1) 17 3) : GrenzeVor c U 3 D := by
  intro x y a b W T red hy ab tw blue fail
  have xy : x ≠ y := fun e => red.aussen (e.symm ▸ hy)
  have cap (z) (hz : z ∈ T) : grad c (T.powersetCard 2) z a ≤ 2 := by
    have sub : T.powersetCard 2 ⊆ W.powersetCard 2 := by
      intro e he
      obtain ⟨et,s⟩ := mem_powersetCard.mp he
      exact mem_powersetCard.mpr ⟨et.trans tw,s⟩
    have := keinErfolg fail z (tw hz)
    exact (grad_mono sub z a).trans (by omega)
  have := (aufbau (red.teil tw) blue ab xy cap).grenze blue ex
  omega
end ZL.Zahl
