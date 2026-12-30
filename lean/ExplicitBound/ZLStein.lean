/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLKopplung

open Finset
open scoped BigOperators
namespace ZL
variable {d k B K : ℕ} {W T e : Finset (Fin d)} {E : Finset (Finset (Fin d))}
  {p : Fin d → ℚ} {q a v l M z : ℚ} {c : Finset (Fin d) → Fin k} {P L : Finset (Fin k)}

def Randwert (W : Finset (Fin d)) (p : Fin d → ℚ) (E : Finset (Finset (Fin d))) (M : ℚ) : Prop :=
  ∀ e ∈ E, ∃ x y, e = {x,y} ∧
    zug W p (fun T => ((strahl E x T).card : ℚ)) +
    zug W p (fun T => ((strahl E y T).card : ℚ)) ≤ M

theorem zug_mal (sub : E ⊆ W.powersetCard 2) (p : Fin d → ℚ)
    (ein : ∀ e ∈ E, ∏ x ∈ e, p x = q) (f : Finset (Fin d) → ℚ) :
    zug W p (fun T => (auf E T).card * f T) = ∑ e ∈ E, q * zug W p (fun T => f (e ∪ T)) := by
  have eq (T) : (auf E T).card * f T =
      ∑ e ∈ E, if e ⊆ T then f T else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    rfl
  simp_rw [eq]
  rw [zug_sum]
  apply sum_congr rfl
  intro e he
  rw [zug_ein (mem_powersetCard.mp (sub he)).1,ein e he]

theorem Stein.farbe (s : Stein a v l) (sub : E ⊆ W.powersetCard 2) (hp : Zul W p)
    (ein : ∀ e ∈ E, ∏ x ∈ e, p x = q) (qp : 0 ≤ q)
    (mu : E.card * q ≤ a) (rand : Randwert W p E M) :
    E.card * q * (1-l*M) ≤ zug W p (fun T => Minimal.tax v (auf E T).card) := by
  let N (T : Finset (Fin d)) := (auf E T).card
  let f (T : Finset (Fin d)) := s.g (N T + 1)
  have wert : zug W p (fun T => (N T:ℚ)) = E.card * q := by
    have eq := zug_mal sub p ein (fun _ => 1)
    simpa [N, zug_const, nsmul_eq_mul] using eq
  have einsetz (e) (he : e ∈ E) :
      zug W p (fun T => s.g (N (e ∪ T))) ≤ zug W p f + l*M := by
    obtain ⟨x,y,rfl,h⟩ := rand e he
    have einst (T) :
        s.g (N ({x,y} ∪ T)) ≤ f T + l * (((strahl E x T).card:ℚ) + (strahl E y T).card) := by
      simpa only [Nat.cast_add] using s.abstand (strahl_plus sub x y T)
    apply (hp.mono (fun T _ => einst T)).trans
    rw [zug_add,zug_mul,zug_add]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h s.lp)
  have hilf : zug W p (fun T => N T * s.g (N T)) ≤ E.card * q * (zug W p f + l*M) := by
    rw [show zug W p (fun T => N T * s.g (N T)) =
          ∑ e ∈ E, q * zug W p (fun T => s.g (N (e ∪ T))) from
          zug_mal sub p ein (fun T => s.g (N T)),mul_assoc, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun e he => mul_le_mul_of_nonneg_left (einsetz e he) qp
  have fp : 0 ≤ zug W p f := by
    rw [← zug_const W p 0]
    exact hp.mono fun _ _ => s.pos _
  have re := hp.mono (fun T _ => s.deckt (N T))
  rw [wert,zug_sub,zug_add,zug_mul] at re
  change _ ≤ zug W p (fun T => Minimal.tax v (N T))
  change E.card * q ≤ _ + zug W p (fun T => N T * s.g (N T)) - a * zug W p f at re
  linarith only [re,hilf,mul_le_mul_of_nonneg_right mu fp]

theorem Minimal.stein (m : Minimal B c P L) (s : Stein a v l) (sub : E ⊆ W.powersetCard 2)
    (arm : Karg K c L W) (kh : 18 ≤ K) (kl : K ≤ 65)
    (hp : Zul W p) (zp : 0 < z) (zl : z ≤ 1) (qp : 0 ≤ q)
    (ein : ∀ e ∈ E, ∏ x ∈ e, (p x*z) = q)
    (mu : ∀ b ∈ L, (fach c E b).card * q ≤ a)
    (rand : ∀ b ∈ L, Randwert W (fun x => p x*z) (fach c E b) M) :
    E.card * q * (1-l*M) ≤
      K * (∑ x ∈ W, p x) * z^2 + (10+v) * (19/50) * (∑ x ∈ W, p x) * z + (5+v)*5 := by
  apply le_trans _ (m.zug_tax sub arm kh kl hp zp zl s.vp)
  have eq : E.card = ∑ b ∈ L, (fach c E b).card :=
    card_eq_sum_card_fiberwise (f := c) fun e he => m.paar (mem_powersetCard.mp (sub he)).2
  rw [eq,Nat.cast_sum,sum_mul,sum_mul]
  exact sum_le_sum fun b hb => s.farbe (Subset.trans (filter_subset _ _) sub) (hp.skal zp.le zl)
    (fun e he => ein e (mem_filter.mp he).1) qp (mu b hb) (rand b hb)

end ZL
