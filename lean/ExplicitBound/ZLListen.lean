/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLDirekt

open Finset
namespace ZL.Acht
variable {n w i : ℕ} {m : X → ℕ} {g : G}

def wert (m : X → ℕ) (l : List X) := (l.map m).sum
def block (m : X → ℕ) : List (List X) → ℕ
  | [] => 0
  | l::ls => wert m l + block m ls

theorem wert_eq (l : List X) (h : l.Nodup) : wert m l = anzahl m l.toFinset := by
  simp [wert,anzahl,List.sum_toFinset _ h]

theorem block_eq (l : List (List X)) : block m l = wert m l.flatten := by
  induction l with
  | nil => simp [block,wert]
  | cons a t ih => simp [block,ih,wert]

theorem deckel (h : ∀ x, m x ≤ 1) (l : List X) : wert m l ≤ l.length := by
  induction l with
  | nil => simp [wert]
  | cons a l ih =>
    have : wert m (a::l) = m a + wert m l := by simp [wert]
    rw [this,List.length_cons]
    have := h a
    omega

def Schnitt (i : ℕ) (ls : List (List X)) := ls.flatten.Nodup ∧ gut i ls.flatten.toFinset
instance schnittEntsch (i : ℕ) (ls : List (List X)) : Decidable (Schnitt i ls) := by
  unfold Schnitt; infer_instance

theorem breite (h : Grenze m i w) (ls : List (List X)) (test : Schnitt i ls) :
    block m ls ≤ w := by
  rw [block_eq,wert_eq _ test.1]
  exact h.2 _ test.2

abbrev Reihe := List (X × List X)
def Zeile (g : G) (n : ℕ) (r : Reihe) (ls : List (List X)) : Prop :=
  (∀ a ∈ r, a.2.Nodup ∧ Regel g a.1 a.2.toFinset n) ∧
  (r.flatMap Prod.snd).Perm ls.flatten
instance zeileEntsch (g : G) (n : ℕ) (r : Reihe) (ls : List (List X)) :
    Decidable (Zeile g n r ls) := by unfold Zeile; infer_instance

theorem sperren (h : Pflicht g m) (n : ℕ) (r : Reihe) (ls : List (List X))
    (ok : Zeile g n r ls) :
    r.length * n ≤ n * wert m (r.map Prod.fst) + block m ls := by
  obtain ⟨alle,p⟩ := ok
  rw [block_eq,show wert m ls.flatten = wert m (r.flatMap Prod.snd) from (p.map m).sum_eq.symm]
  clear p
  induction r with
  | nil => simp [wert]
  | cons a t ih =>
    obtain ⟨nd,reg⟩ := alle a (by simp)
    have step := h _ _ _ reg
    rw [← wert_eq _ nd] at step
    have old := ih (fun z hz => alle z (List.mem_cons_of_mem _ hz))
    simp only [wert,List.length_cons,List.map_cons,List.sum_cons,List.flatMap_cons,
      List.map_append,List.sum_append,Nat.add_mul,Nat.one_mul,Nat.mul_add] at step old ⊢
    omega

end ZL.Acht
