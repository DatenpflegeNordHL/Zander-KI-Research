/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import Mathlib.Algebra.Group.Action.Basic
import TenColors.Z10Deckt
import TenColors.Z10Richtig
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset
namespace Kern.ZN.Z10.Tafel

theorem zeile (w) (m : w ∈ zeugen) :
    (∀ e ∈ w.1, e ∈ kanten) ∧ (∃ e ∈ w.1, ∃ d ∈ w.1, Disjoint e d) ∧
    10 * w.2 + (dreier.map (fun T => gewicht w.1 T - w.2)).sum < 5 * w.1.length := by
  have z := List.all_eq_true.mp richtig _ m
  simpa only [korrekt,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,
    decide_eq_true_eq,and_assoc] using z

theorem auswahl {G : Finset Teil} (sub : G ⊆ sechs.powersetCard 2) (many : 7 ≤ G.card) :
    ∃ w ∈ zeugen, ∀ e ∈ w.1, e ∈ G := by
  let f (e : Teil) := decide (e ∈ G)
  have z : (kanten.filter f).toFinset = G := by
    rw [List.toFinset_filter,kanten_ok.2]
    ext e
    simp only [mem_filter,f,decide_eq_true_eq]
    exact ⟨And.right,fun m => ⟨sub m,m⟩⟩
  have t : 7 ≤ (kanten.filter f).length := by
    rw [← List.toFinset_card_of_nodup (List.Nodup.filter f kanten_ok.1),z]
    exact many
  simpa only [f,decide_eq_true_eq] using deckt beleg (fun w h => (zeile w h).1) f t

theorem getrennt {G : Finset Teil} (sub : G ⊆ sechs.powersetCard 2) (many : 7 ≤ G.card) :
    ∃ e ∈ G, ∃ d ∈ G, Disjoint e d := by
  obtain ⟨w,m,s⟩ := auswahl sub many
  obtain ⟨e,a,d,b,r⟩ := (zeile w m).2.1
  exact ⟨e,s e a,d,s d b,r⟩

theorem untere (E : Finset Teil) (es : List Teil)
    (h : ∀ e ∈ es, 5 ≤ (E.filter (fun T => Disjoint T e)).card) :
    5 * es.length ≤ ∑ T ∈ E, gewicht es T := by
  induction es with
  | nil => simp [gewicht]
  | cons e es ih =>
    have q := h e List.mem_cons_self
    have i := ih (fun _ m => h _ (List.mem_cons_of_mem _ m))
    have r (T : Teil) : gewicht (e::es) T =
        gewicht es T + if Disjoint T e then 1 else 0 := by
      by_cases d : Disjoint T e <;> simp [gewicht,d]
    simp only [r,sum_add_distrib,List.length_cons,Nat.mul_succ]
    rw [← sum_filter (fun T => Disjoint T e) (fun _ => 1),sum_const,smul_eq_mul,mul_one]
    exact Nat.add_le_add i q

theorem obere (E : Finset Teil) (sub : E ⊆ (univ : Teil).powersetCard 3)
    (few : E.card ≤ 10) (es : List Teil) (t : ℕ) :
    (∑ T ∈ E, gewicht es T) ≤ 10 * t + (dreier.map (fun T => gewicht es T - t)).sum := by
  rw [← List.sum_toFinset (fun T => gewicht es T - t) dreier_ok.1,dreier_ok.2]
  have z : (∑ T ∈ E, gewicht es T) ≤ ∑ T ∈ E, (t + (gewicht es T - t)) :=
    sum_le_sum (fun T _ => by omega)
  rw [sum_add_distrib,sum_const,smul_eq_mul] at z
  exact z.trans (Nat.add_le_add (Nat.mul_le_mul_right _ few) (sum_le_sum_of_subset sub))

theorem schnitt {G E : Finset Teil} (g : G ⊆ sechs.powersetCard 2) (many : 7 ≤ G.card)
    (s : E ⊆ (univ : Teil).powersetCard 3) (few : E.card ≤ 10)
    (h : ∀ e ∈ G, 5 ≤ (E.filter (fun T => Disjoint T e)).card) : False := by
  obtain ⟨w,m,u⟩ := auswahl g many
  exact (not_le.mpr (zeile w m).2.2)
    ((untere _ _ (fun e l => h _ (u e l))).trans (obere _ s few _ _))

end Kern.ZN.Z10.Tafel
