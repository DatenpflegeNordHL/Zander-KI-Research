/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNZBaum

open Finset
namespace Kern.ZN.M22
variable {k : ℕ} {c : Finset (Fin 22) → Fin k} {P L H : Finset (Fin k)} {f : Fin k}

structure Data (c : Finset (Fin 22) → Fin k) (P L H : Finset (Fin k)) (f : Fin k) : Prop where
  st : System c P L H
  cp : P.card = 10
  cl : L.card = 6
  ch : H.card = 6
  cs : (L ∩ H).card = 3
  hf : P \ (L ∪ H) = {f}
  old : ∀ X, Offen X → X.card ≤ 2 → c X ∈ L
  high : ∀ X, Offen X → X.card ≤ 2 → dual c X ∈ H

theorem Data.flip (h : Data c P L H f) : Data (dual c) P H L f :=
  ⟨h.st.spiegel,h.cp,h.ch,h.cl,by rw [inter_comm,h.cs],
   by rw [union_comm,h.hf],h.high,by rw [dual_dual];exact h.old⟩

abbrev O := Equiv.Perm (Fin 22)
def rev (p : O) := p.trans Fin.revPerm

theorem rev_rev (p : O) : rev (rev p) = p := by ext i; simp [rev]

theorem cut_rev (p : O) (i : ℕ) (_hi : i ≤ 22) : cut (rev p) i = (cut p (22-i))ᶜ := by
  ext j
  simp [mem_cut,rev,Fin.rev]
  omega

end Kern.ZN.M22
