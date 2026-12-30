/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLProfil

open Finset
namespace ZL
variable {d k B : ℕ} {W : Finset (Fin d)} {E : Finset (Finset (Fin d))}
  {p : Fin d → ℚ} {q a v C M : ℚ} {c : Finset (Fin d) → Fin k} {P L : Finset (Fin k)}

theorem Profil.farbe (s : Profil a v M C) (sub : E ⊆ W.powersetCard 2) (hp : Zul W p)
    (ein : ∀ e ∈ E, ∏ x ∈ e, p x = q) (qp : 0 ≤ q)
    (mu : E.card * q ≤ a) (rand : Randwert W p E M) :
    E.card * q * (1-C) ≤ zug W p (fun T => Minimal.tax v (auf E T).card) := by
  let N (T : Finset (Fin d)) := (auf E T).card
  let f (T : Finset (Fin d)) := max 0 (s.g (N T + 1)+M*s.l (N T + 1)-C)
  have wert : zug W p (fun T => (N T:ℚ)) = E.card * q := by
    have eq := zug_mal sub p ein (fun _ => 1)
    simpa [N, zug_const, nsmul_eq_mul] using eq
  have hilf : zug W p (fun T => N T * s.g (N T)) ≤ E.card * q * (C + zug W p f) := by
    rw [show zug W p (fun T => N T * s.g (N T)) =
          ∑ e ∈ E, q * zug W p (fun T => s.g (N (e ∪ T))) from
          zug_mal sub p ein (fun T => s.g (N T)),mul_assoc, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun e he => mul_le_mul_of_nonneg_left (s.einsetzen sub hp rand he) qp
  have fp : 0 ≤ zug W p f := by
    rw [← zug_const W p 0]
    exact hp.mono fun _ _ => le_max_left _ _
  have re := hp.mono (fun T _ => s.deckt (N T))
  rw [wert,zug_sub,zug_add,zug_mul] at re
  change _ ≤ zug W p (fun T => Minimal.tax v (N T))
  change E.card * q ≤ _ + zug W p (fun T => N T * s.g (N T)) - a * zug W p f at re
  linarith only [re,hilf,mul_le_mul_of_nonneg_right mu fp]

theorem Minimal.profil_summe (m : Minimal B c P L) (s : Profil a v M C)
    (sub : E ⊆ W.powersetCard 2) (hp : Zul W p) (qp : 0 ≤ q)
    (ein : ∀ e ∈ E, ∏ x ∈ e, p x = q)
    (mu : ∀ b ∈ L, (fach c E b).card * q ≤ a)
    (rand : ∀ b ∈ L, Randwert W p (fach c E b) M) :
    E.card * q * (1-C) ≤ ∑ b ∈ L, zug W p (fun T => Minimal.tax v (auf (fach c E b) T).card) := by
  have eq : E.card = ∑ b ∈ L, (fach c E b).card :=
    card_eq_sum_card_fiberwise (f := c) fun e he => m.paar (mem_powersetCard.mp (sub he)).2
  rw [eq,Nat.cast_sum,sum_mul,sum_mul]
  exact sum_le_sum fun b hb => s.farbe (Subset.trans (filter_subset _ _) sub) hp
    (fun e he => ein e (mem_filter.mp he).1) qp (mu b hb) (rand b hb)

end ZL
