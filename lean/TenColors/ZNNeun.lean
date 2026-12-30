/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNFolgen
import TenColors.SchlussMarken

open Finset
namespace Kern.ZN
variable {k d p l h s : ℕ} {c : Finset (Fin d) → Fin k} {P L H : Finset (Fin k)}

theorem schliesse (st : System c P L H) (dim : 0 < d)
    (lo : 0 < L.card) (hi : 0 < H.card) :
    ∃ c' : Finset (Fin d) → Fin k, Geschlossen c' P L H ∧ System c' P L H := by
  obtain ⟨u,hu⟩ := card_pos.mp lo
  obtain ⟨v,hv⟩ := card_pos.mp hi
  let c' := fun x => if x = ∅ then u else if x = univ then v else c x
  have eq : ∀ x, Offen x → c' x = c x := fun x hx => by simp [c', hx.1, hx.2]
  have ne : (univ : Finset (Fin d)) ≠ ∅ :=
    ne_empty_iff_nonempty.mpr ⟨⟨0,dim⟩,mem_univ _⟩
  have g : Geschlossen c' P L H :=
    st.schliessen eq (by simpa [c'] using hu) (by simpa [c', ne] using hv)
  exact ⟨c',g,g.teilL,g.teilH,fun x _ => g.farben x trivial,
    fun x y _ _ e b => g.frei x y trivial trivial e (b.mono fun _ a => ⟨trivial,a.2⟩),
    fun x _ a b => g.unten x trivial a (b.mono fun _ z => ⟨trivial,z.2⟩),
    fun x _ a b => g.oben x trivial a (b.mono fun _ z => ⟨trivial,z.2⟩),
    fun i a b z => g.beide i a b (z.mono fun _ _ => trivial)⟩

theorem D0 (dim : 0 < d) (lo : 0 < s) (hi : 0 < h) (few : 5*s < 4*(d+2)-10)
    (pair : Stufe p d s h s) : Aus p (d+2) s h s := by
  intro k c P L H st cp cl ch cs
  obtain ⟨f,g,a⟩ := schliesse st (by omega) (by omega) (by omega)
  obtain ⟨X,x2,clean,_⟩ := g.marken (n := 1) ∅ (by simp) (by rw [cs,card_empty]; omega)
  have old := a.schutz (by rw [cp,cl,ch,cs]; exact pair) X (offen_iff.mpr (by omega)) x2.le
  have e : L ∩ H = L := eq_of_subset_of_card_le inter_subset_left (by omega)
  exact clean X (Subset.refl _) x2.ge (e.symm ▸ old)

theorem p94_vier (child : Aus 9 24 4 5 4) : Aus 9 26 4 4 4 :=
  D0 (d := 24) (by decide) (by decide) (by decide) (by decide)
    ⟨fun h => by omega,fun _ => child.dual⟩

theorem q9_von_p94 (four : ∀ i, Aus 9 26 4 4 i) (s : ℕ) : Aus 9 30 3 3 s := by
  have b := lokalB_vierundzwanzig
  have p83 := paar_drei (r := 3) b le_rfl acht22 sieben20voll sechs18 anker64 anker54
  have p72 := paar_zwei (q := 3) le_rfl sieben20voll sechs18 anker54
  have p93 := paar_drei (r := 4) b (by omega) four p83 p72 anker74voll anker64
  obtain ⟨b7,a7,a6⟩ := dreisatz (q := 5) (by omega) (fun r a z => basis r a (by omega))
  exact Aus.drei_oben (p := 6) (m := 21) (b.mono (by omega))
    (fun i => (p93 i).dual) q_acht b7 a7 a6 s

theorem q9_baum (old : ∀ i, i ≤ 3 → Aus 9 26 4 4 i) (child : Aus 9 24 4 5 4) :
    ∀ s, Aus 9 30 3 3 s := by
  apply q9_von_p94
  intro i
  rcases (by omega : i ≤ 3 ∨ i = 4 ∨ 4 < i) with small | rfl | big
  · exact old i small
  · exact p94_vier child
  · exact .leer (by omega)
end Kern.ZN
