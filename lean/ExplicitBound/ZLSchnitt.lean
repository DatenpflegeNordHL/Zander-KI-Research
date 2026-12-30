/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLGradUnten

open Finset
namespace ZL.Zahl
variable {d k B r n t b : ℕ} {c : Finset (Fin d) → Fin k} {a : Fin k} {P L : Finset (Fin k)}
  {W U : Finset (Fin d)} {x : Fin d} {p : Parameter} {ρ : ℚ}

def Schnitt (p : Parameter) (n t : ℕ) : Prop :=
  ∃ (u v b l : ℕ) (ρ σ : ℚ), u ≤ t ∧ t ≤ v ∧ v*p.H ≤ b^2 ∧ (n-u)^2*p.H ≤ l^3 ∧
    Paar p.K u b p.i ρ ∧ Rechteck p.K u (n-v) b l p.j σ ∧
    Vergleich (1 + p.D + (l:ℚ)) (2 * (p.D:ℚ)) ρ σ u v (n-v)

theorem schnitt (m : Minimal B c P L) (g : Gebiet p c L U)
    (dach : Dach 2 p.D c U) (red : Kontakt c U x a W)
    (cap : Deckel c (U.powersetCard 2) U W.card) (test : Schnitt p U.card W.card) : False := by
  obtain ⟨u,v,b,l,ρ,σ,uw,wv,sq,cube,pair,rect,cmp⟩ := test
  let Y := U \ W
  have dis : Disjoint W Y := disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp hy).2 hx)
  have w : W ∪ Y = U := union_sdiff_of_subset red.sub
  have xy : W.card + Y.card = U.card :=
    (card_union_of_disjoint dis).symm.trans (congrArg card w)
  have yu : Y ⊆ U := sdiff_subset
  have vy : U.card - v ≤ Y.card := by omega
  have yu' : Y.card ≤ U.card - u := by omega
  have deck := dach.innen red.stern red.gebiet (by simp)
  have pay := innenpreis m g red deck uw wv (Or.inr ⟨sq,rfl⟩) pair
  let E := zwischen c {a} W Y
  have q : Quer W Y E := zwischen_quer
  have sub : E ⊆ fremd c {a} U := zwischen_sub.trans (fremd_mono c w.subset Subset.rfl)
  have ein := dach.deckel red.stern red.gebiet (by simp) sub yu (q.symm.gegenueber dis.symm)
  obtain ⟨F,fe,aus,loss⟩ := Kuerz.frei g.drei (sub.trans (fremd_sub _ _ _)) red.sub
    (q.gegenueber dis) ein ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left yu' 2)).trans cube)
  obtain ⟨G,gf,ein',loss'⟩ := Kuerz.aussen g.drei red (fe.trans sub) yu
    ((q.mono fe).symm.gegenueber dis.symm) aus ((Nat.mul_le_mul_right _ wv).trans sq)
  have ge := gf.trans fe
  have pay' := rect.wert m dis (q.mono ge) (ge.trans zwischen_sub)
    (g.null.teil w.subset (empty_subset _) le_rfl) ein' (aus.mono gf) uw vy
  have bound : (E.card:ℚ) ≤ G.card + 2*(Y.card:ℚ)*p.D + W.card*(l:ℚ) := by
    exact_mod_cast (show E.card ≤ G.card + 2*Y.card*p.D + W.card*l by omega)
  have sum := bilanz_rot w dis (fun z hz => Nat.add_le_add_left (cap z (red.sub hz) a) 1)
  have lo : (W.card:ℚ) * U.card ≤ W.card * (1+(W.card:ℚ)) +
      2 * (fremd c {a} W).card + E.card := by exact_mod_cast sum
  rw [← xy, Nat.cast_add] at lo
  apply cmp.unmoeglich (by positivity) (by positivity) pair.pos uw wv vy
  linarith only [lo,pay,pay',bound]

theorem keinVorrat (m : Minimal B c P L) (g : Gebiet p c L U) (dach : Dach 2 p.D c U)
    (un : U.card = n) (np : 0 < n) (sq : n^2*p.H ≤ b^3) (test : Paar p.K n b p.j ρ)
    (preis : 4*(r:ℚ) ≤ n - (1:ℚ) - ρ*n)
    (ob : ∀ {x a W}, Kontakt c U x a W → W.card < t)
    (blocks : ∀ z, r ≤ z → z < t → Schnitt p n z) : False := by
  subst n
  obtain ⟨x,hx,a,cap⟩ := maximal c (card_pos.mp np) (Subset.refl (U.powersetCard 2))
  have red := kontakt_blatt (c := c) (Subset.refl (U.powersetCard 2)) hx a U
  have low := gradUnten m g np cap sq test preis
  exact schnitt m g dach red cap (blocks _ low (ob red))

end ZL.Zahl
