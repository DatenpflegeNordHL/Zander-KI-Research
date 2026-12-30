/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.PreisAchter

open Finset
namespace Kern
variable {d k n b : ℕ} {c : Finset (Fin d) → Fin k} {P L H : Finset (Fin k)}
  {X W : Finset (Fin d)} {t : Fin k}

def AusfallGrenze (c : Finset (Fin d) → Fin k) (t : Fin k) (X W : Finset (Fin d))
    (n b : ℕ) : Prop :=
  ∀ S ∈ band X W n, ∀ F ⊆ band X S 5, (∀ Y ∈ F, ¬ PreisLebt c t Y) → F.card ≤ b

theorem EinU.ausfall_acht (a : EinU c P L H W t) (x2 : X.card = 2) (nx : c X ≠ t) :
    AusfallGrenze c t X W 8 5 := by
  intro S hs F sub tot
  obtain ⟨xs, sw, s8⟩ := mem_band.mp hs
  refine a.acht_rang sw s8 xs x2 nx (by decide : 2 < 5) (by decide) F ?_
  intro Y hy
  obtain ⟨xy, ys, y5⟩ := mem_band.mp (sub hy)
  exact ⟨a.fuenfer (ys.trans sw) y5 xy x2 nx (tot Y hy), xy, ys, y5⟩

theorem AusfallGrenze.schritt (h : AusfallGrenze c t X W n b) (x2 : X.card = 2)
    (gross : 5 ≤ n) (b' : ℕ) (rund : (n - 1) * b < (b' + 1) * (n - 4)) :
    AusfallGrenze c t X W (n+1) b' := by
  intro S hs F sub tot
  obtain ⟨xs, sw, size⟩ := mem_band.mp hs
  have zahl {Y : Finset (Fin d)} (ys : Y ⊆ S) (le : Y.card ≤ n) :
      (band Y S n).card = n + 1 - Y.card := by
    rw [card_band ys le, size, show n+1-Y.card = (n-Y.card)+1 by omega,
      Nat.choose_succ_self_right]
  have oben : ∑ T ∈ band X S n, (F.filter (· ⊆ T)).card ≤ (n-1) * b := by
    have e : (band X S n).card = n-1 := (zahl xs (by omega)).trans (by omega)
    rw [← e, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ b ?_
    intro T ht
    obtain ⟨xt, ts, tn⟩ := mem_band.mp ht
    refine h T (mem_band.mpr ⟨xt, ts.trans sw, tn⟩) _ ?_ (fun _ hy => tot _ (mem_filter.mp hy).1)
    intro Y hy
    obtain ⟨yf, yt⟩ := mem_filter.mp hy
    obtain ⟨xy, _, y5⟩ := mem_band.mp (sub yf)
    exact mem_band.mpr ⟨xy, yt, y5⟩
  have unten : ∑ T ∈ band X S n, (F.filter (· ⊆ T)).card = F.card * (n-4) := by
    rw [count_swap (band X S n) F (fun T Y => Y ⊆ T), ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl ?_
    intro Y hy
    obtain ⟨xy, ys, y5⟩ := mem_band.mp (sub hy)
    have e : (band X S n).filter (Y ⊆ ·) = band Y S n := by
      ext T
      rw [mem_filter, mem_band, mem_band]
      exact ⟨fun ⟨⟨_, a⟩, r⟩ => ⟨r, a⟩, fun ⟨r, a⟩ => ⟨⟨xy.trans r, a⟩, r⟩⟩
    rw [e, zahl ys (by omega)]
    omega
  rw [unten] at oben
  by_contra! zu
  exact rund.not_ge ((Nat.mul_le_mul_right (n-4) (show b'+1 ≤ F.card from zu)).trans oben)

theorem EinU.ausfall_21 (a : EinU c P L H W t) (x2 : X.card = 2) (nx : c X ≠ t) :
    AusfallGrenze c t X W 21 193 := by
  have h8 := a.ausfall_acht x2 nx
  have h9 := h8.schritt x2 (by decide) 8 (by decide)
  have h10 := h9.schritt x2 (by decide) 12 (by decide)
  have h11 := h10.schritt x2 (by decide) 18 (by decide)
  have h12 := h11.schritt x2 (by decide) 25 (by decide)
  have h13 := h12.schritt x2 (by decide) 34 (by decide)
  have h14 := h13.schritt x2 (by decide) 45 (by decide)
  have h15 := h14.schritt x2 (by decide) 58 (by decide)
  have h16 := h15.schritt x2 (by decide) 73 (by decide)
  have h17 := h16.schritt x2 (by decide) 91 (by decide)
  have h18 := h17.schritt x2 (by decide) 112 (by decide)
  have h19 := h18.schritt x2 (by decide) 136 (by decide)
  have h20 := h19.schritt x2 (by decide) 163 (by decide)
  exact h20.schritt x2 (by decide) 193 (by decide)

end Kern
