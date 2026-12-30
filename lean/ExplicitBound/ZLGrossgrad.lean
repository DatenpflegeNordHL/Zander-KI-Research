/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLVorwahl
import ExplicitBound.ZLVergleich

open Finset
namespace ZL.Zahl
variable {d k B r n t D l : ℕ} {c : Finset (Fin d) → Fin k} {a b : Fin k} {P L : Finset (Fin k)}
  {X Y W U : Finset (Fin d)} {x y : Fin d} {p : Parameter} {ρ : ℚ}

def Grossgrad (p : Parameter) (n r t : ℕ) : Prop :=
  ∃ (u v l : ℕ) (ρ σ : ℚ), u ≤ t ∧ t ≤ v ∧ (n-u)*p.H ≤ l^2 ∧
    Paar p.K u p.H p.w ρ ∧ Rechteck p.K u (n-v) p.H l p.i σ ∧
    Vergleich r p.H ρ σ u v (n-v)

theorem grossgrad (m : Minimal B c P L) (g : Gebiet p c L U)
    (red : Kontakt c U x a W) (hy : y ∈ W) (ab : a ≠ b) (xw : X ⊆ W)
    (blue : Kontakt c U y b X) (cap : Deckel c (fremd c {a} W) W X.card)
    (fail : ¬ Erfolg c a W r) (block : Grossgrad p W.card r X.card) : False := by
  obtain ⟨u,v,l,ρ,σ,ux,xv,cut,pair,rect,cmp⟩ := block
  let Y := W \ X
  have dis : Disjoint X Y := disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp hy).2 hx)
  have w : X ∪ Y = W := union_sdiff_of_subset xw
  have xy : X.card + Y.card = W.card :=
    (card_union_of_disjoint dis).symm.trans (congrArg card w)
  have yw : Y ⊆ W := sdiff_subset
  have wy : W.card - v ≤ Y.card := by omega
  obtain ⟨f,s,su⟩ := (red.teil xw).zwei blue ab (fun eq => red.aussen (eq.symm ▸ hy))
  have n2 : ({a,b} : Finset (Fin k)).card = 2 := by simp [ab]
  have pay := pair.wert m Subset.rfl (g.zwei n2 s su) (g.drei.innen s su (by omega)) ux
  let E := zwischen c {a,b} X Y
  have q : Quer X Y E := zwischen_quer
  have sub : E ⊆ fremd c {a,b} U :=
    zwischen_sub.trans (fremd_mono c (w.subset.trans red.sub) Subset.rfl)
  have ein := g.drei.deckel s su (by omega) sub (yw.trans red.sub)
    (q.symm.gegenueber dis.symm)
  have incl : ({a} : Finset (Fin k)) ⊆ {a,b} := by simp
  obtain ⟨G,ge,aus,loss⟩ := Kuerz.aussen g.drei (red.teil yw)
    (sub.trans (fremd_mono _ Subset.rfl incl)) blue.sub (q.gegenueber dis) ein
    ((Nat.mul_le_mul_right _ (show Y.card ≤ W.card-u by omega)).trans cut)
  have pay' := rect.wert m dis (q.mono ge) (ge.trans zwischen_sub)
    ((g.eins red).teil w.subset incl le_rfl) (ein.mono ge) aus ux wy
  have bound : (E.card:ℚ) ≤ G.card + Y.card * (p.H:ℚ) := by
    exact_mod_cast (show E.card ≤ G.card + Y.card*p.H by omega)
  have sum := bilanz w dis (fun z hz => keinErfolg fail z (xw hz))
    (fun z hz => cap z (xw hz) b)
  have lo : (X.card:ℚ) * W.card ≤ X.card * ((r:ℚ)+X.card) +
      2 * (fremd c {a,b} X).card + E.card := by exact_mod_cast sum
  rw [← xy, Nat.cast_add] at lo
  apply cmp.unmoeglich (by positivity) (by positivity) pair.pos ux xv wy
  linarith only [lo,pay,pay',bound]

theorem haupt (m : Minimal B c P L) (g : Gebiet p c L U)
    (red : Kontakt c U x a W) (vor : GrenzeVor c U r t)
    (npos : 0 < n) (sq : n*p.H ≤ l^2) (test : Paar p.K n l p.i ρ)
    (preis : (r:ℚ) + ρ*n + D < n)
    (blocks : ∀ t', D < t' → t' ≤ t → Grossgrad p n r t') :
    ∀ V ⊆ W, V.card = n → Erfolg c a V r := by
  intro V vw vn
  subst n
  have rot := red.teil vw
  have klein (cap : Deckel c (fremd c {a} V) V D) : Erfolg c a V r :=
    Deckel_erfolg npos (innenpreis m g rot cap le_rfl le_rfl (Or.inr ⟨sq,rfl⟩) test) preis
  rcases maximal_fremd c a (card_pos.mp npos) rot.sub with cap|⟨y,hy,b,T,tv,ne,blue,cap⟩
  · exact klein (fun z hz i => (cap z hz i).trans (Nat.zero_le _))
  by_cases td : T.card ≤ D
  · exact klein (fun z hz i => (cap z hz i).trans td)
  by_contra fail
  exact grossgrad m g rot hy ne tv blue cap fail
    (blocks T.card (Nat.lt_of_not_ge td) (vor rot hy ne tv blue fail))

end ZL.Zahl
