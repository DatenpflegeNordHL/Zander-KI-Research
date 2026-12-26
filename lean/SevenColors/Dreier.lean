/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Formel

/-! # The inheritable rules

`Regeln25b` keeps those rules of `Regeln25` that pass to every subset of the points: `sperre`,
`klein`, `drei_vier`, `fuenf_sechs`, and width bounds in place of the hits demanded by `neun` and
`zwei_darueber`.  Hence `Regeln25 → Regeln25b`, so `Lokal25b` implies `Lokal25`
(`Lokal25b.lokal25`).  The rules of `Regeln25b` pass to subsets of the points
(`Regeln25b.einschraenken`) and include those of `Lokal17` (`Regeln25b.regeln17`). -/

open Finset
namespace Kern
variable {n k : ℕ}

/-- The rules of `Regeln25` that pass to every subset of the points. -/
structure Regeln25b (f : Finset (Fin n) → Option (Fin 3)) : Prop where
  sperre : ∀ X t, GesperrtAlle f t X → f X ≠ some t
  klein : ∀ X, X ≠ ∅ → X.card ≤ 2 → ∃ t, f X = some t
  drei_vier : ∀ X, X.card ≤ 4 → ∀ t, GesperrtAlle f t X → ∃ s, s ≠ t ∧ f X = some s
  fuenf_sechs : ∀ X, X.card ≤ 6 → ∀ s t, s ≠ t → GesperrtAlle f s X → GesperrtAlle f t X →
    ∃ r, r ≠ s ∧ r ≠ t ∧ f X = some r
  /-- On every nine-set one colour has width at most five. -/
  neun : ∀ X, X.card ≤ 9 → ∃ t, ¬ GesperrtAlle f t X
  /-- On every five-set two colours have width at most five. -/
  zwei : ∀ X, X.card ≤ 5 → ∀ s, ∃ t, t ≠ s ∧ ¬ GesperrtAlle f t X

/-- The exclusion of the system with the inheritable rules on 25 points.  Not proved here. -/
def Lokal25b : Prop := ¬ ∃ f : Finset (Fin 25) → Option (Fin 3), Regeln25b f

/-- A colour blocked under `X` is blocked under every superset. -/
theorem GesperrtAlle.mono {f : Finset (Fin n) → Option (Fin 3)} {t : Fin 3} {X Y : Finset (Fin n)}
    (h : GesperrtAlle f t X) (XY : X ⊆ Y) : GesperrtAlle f t Y := by
  obtain ⟨F, six, hF, anti⟩ := h
  exact ⟨F, six, fun x hx => ⟨(hF x hx).1, (hF x hx).2.1, (hF x hx).2.2.trans_subset XY⟩, anti⟩

theorem Regeln25.vererbbar {f : Finset (Fin n) → Option (Fin 3)} (R : Regeln25 f) :
    Regeln25b f where
  sperre := R.sperre
  klein := R.klein
  drei_vier := R.drei_vier
  fuenf_sechs := R.fuenf_sechs
  neun X kl := by
    obtain ⟨t, Y, XY, ft⟩ := R.neun X kl
    exact ⟨t, fun g => R.sperre Y t (g.mono XY) ft⟩
  zwei X kl s := by
    obtain ⟨t, Y, ne, XY, ft⟩ := R.zwei_darueber X kl s
    exact ⟨t, ne, fun g => R.sperre Y t (g.mono XY) ft⟩

theorem Lokal25b.lokal25 (h : Lokal25b) : Lokal25 := fun ⟨f, R⟩ => h ⟨f, R.vererbbar⟩

/-- Six sets move along an embedding of the points. -/
theorem GesperrtAlle.heben {m : ℕ} (e : Fin m ↪ Fin n) {f : Finset (Fin n) → Option (Fin 3)}
    {t : Fin 3} {X : Finset (Fin m)} (h : GesperrtAlle (fun z => f (z.map e)) t X) :
    GesperrtAlle f t (X.map e) := by
  obtain ⟨F, six, hF, anti⟩ := h
  refine ⟨F.image (·.map e), by rw [card_image_of_injective _ (map_injective e), six], ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    obtain ⟨a, b, c⟩ := hF y hy
    exact ⟨a, fun e' => b (map_eq_empty.mp e'), map_ssubset_map.mpr c⟩
  · intro x hx y hy ne sub
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    exact anti a ha b hb (fun e' => ne (by rw [e'])) (map_subset_map.mp sub)

/-- **Restriction.**  The rules pass to any subset of the points. -/
theorem Regeln25b.einschraenken {m : ℕ} (e : Fin m ↪ Fin n) {f : Finset (Fin n) → Option (Fin 3)}
    (R : Regeln25b f) : Regeln25b fun z : Finset (Fin m) => f (z.map e) where
  sperre X t g := R.sperre _ t (g.heben e)
  klein X ne kl := R.klein _ (fun e' => ne (map_eq_empty.mp e')) (by rwa [card_map])
  drei_vier X kl t g := R.drei_vier _ (by rwa [card_map]) t (g.heben e)
  fuenf_sechs X kl s t ne a b := R.fuenf_sechs _ (by rwa [card_map]) s t ne (a.heben e) (b.heben e)
  neun X kl := by
    obtain ⟨t, h⟩ := R.neun (X.map e) (by rwa [card_map])
    exact ⟨t, fun g => h (g.heben e)⟩
  zwei X kl s := by
    obtain ⟨t, ne, h⟩ := R.zwei (X.map e) (by rwa [card_map]) s
    exact ⟨t, ne, fun g => h (g.heben e)⟩

/-- The inheritable rules contain those of `Lokal17`. -/
theorem Regeln25b.regeln17 {f : Finset (Fin n) → Option (Fin 3)} (R : Regeln25b f) :
    Regeln17 f := by
  have alle {t X} (h : Gesperrt246 f t X) : GesperrtAlle f t X := by
    obtain ⟨F, six, hF, anti⟩ := h
    refine ⟨F, six, fun x hx => ⟨(hF x hx).1, fun e => ?_, (hF x hx).2.1⟩, anti⟩
    have := (hF x hx).2.2
    rw [e, card_empty] at this
    omega
  refine ⟨fun X two => R.klein X (fun e => by rw [e, card_empty] at two; omega) (by omega),
    fun X four t all => R.drei_vier X (by omega) t (alle ⟨powersetCard 2 X,
      by rw [card_powersetCard, four]; rfl, fun x hx => ?_, fun x hx y hy ne sub => ?_⟩),
    fun X six s t ne a b => R.fuenf_sechs X (by omega) s t ne (alle a) (alle b), fun X nine => ?_⟩
  · obtain ⟨xX, cx⟩ := mem_powersetCard.mp hx
    exact ⟨all x xX cx, Finset.ssubset_iff_subset_ne.mpr ⟨xX, fun e => by rw [e] at cx; omega⟩,
      .inl cx⟩
  · exact ne (eq_of_subset_of_card_le sub
      (by rw [(mem_powersetCard.mp hx).2, (mem_powersetCard.mp hy).2]))
  · obtain ⟨t, h⟩ := R.neun X (by omega)
    exact ⟨t, fun g => h (alle g)⟩

end Kern
