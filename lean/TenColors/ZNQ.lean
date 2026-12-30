/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNAcht
import TenColors.Qfaelle

open Finset
namespace Kern.ZN

theorem acht22 (s : ℕ) : Aus 8 22 4 4 s := by
  rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ 4 < s) with
    rfl | rfl | rfl | rfl | rfl | b
  · exact acht22_null
  · exact acht22_eins
  · exact acht22_zwei
  · exact acht22_drei
  · exact acht22_vier
  · exact .leer (by omega)

theorem pad {p d l u s : ℕ} (a : Aus (p+1) d (l+1) (u+1) (s+1)) :
    Aus p d l u s := by
  intro k c P L H st cp cl ch cs
  let e : Fin k ↪ Fin (k+1) := ⟨Fin.succ, Fin.succ_injective _⟩
  let add := fun A : Finset (Fin k) => insert 0 (A.map e)
  have no (x) : e x ≠ 0 := Fin.succ_ne_zero x
  have fresh (A : Finset (Fin k)) : (0 : Fin (k+1)) ∉ A.map e :=
    fun h => by obtain ⟨x,_,eq⟩ := mem_map.mp h; exact no x eq
  have size (A : Finset (Fin k)) : (add A).card = A.card+1 := by
    rw [show add A = insert 0 (A.map e) from rfl, card_insert_of_notMem (fresh _), card_map]
  have mem {A : Finset (Fin k)} {x} : e x ∈ add A ↔ x ∈ A := by
    simp [add,no]
  have sub {A B : Finset (Fin k)} (h : A ⊆ B) : add A ⊆ add B :=
    insert_subset_insert 0 (map_subset_map.mpr h)
  have back {t Q} (b : Sechs (fun x => e (c x)) (e t) Q) : Sechs c t Q := by
    obtain ⟨F,z,m,i⟩ := b
    exact ⟨F,z,fun x hx => ⟨e.injective (m x hx).1, (m x hx).2⟩,i⟩
  have both : add L ∩ add H = add (L ∩ H) := by
    ext x
    simp only [add,mem_inter,mem_insert,map_inter]
    grind
  refine a (k+1) (fun x => e (c x)) (add P) (add L) (add H) ?_
    (by rw [size,cp]) (by rw [size,cl]) (by rw [size,ch]) (by rw [both,size,cs])
  refine ⟨sub st.teilL,sub st.teilH,fun x hx => mem.mpr (st.farben x hx),
    fun x y hx hy eq b => st.frei x y hx hy (e.injective eq) (back b),
    fun y hy l b => st.unten y hy (mem.mp l) (back b),
    fun x hx r b => st.oben x hx (mem.mp r) (back b), ?_⟩
  intro t l r b
  rcases mem_insert.mp l with rfl | m
  · obtain ⟨F,z,q,_⟩ := b
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < F.card by omega)
    exact no _ (q x hx).1
  obtain ⟨x,hx,rfl⟩ := mem_map.mp m
  exact st.beide x hx (mem.mp r) (back b)

theorem q_sieben (s : ℕ) : Aus 7 22 3 3 s := pad (acht22 (s+1))

theorem q_acht (s : ℕ) : Aus 8 26 3 3 s := by
  have b24 := lokalB_vierundzwanzig
  have p83 := paar_drei (r := 3) b24 le_rfl acht22 sieben20voll sechs18 anker64 anker54
  exact Aus.drei_oben (p := 5) (m := 17) (b24.mono (by omega))
    (fun i => (p83 i).dual) q_sieben
    (schritt_QB (r := 3) le_rfl q_sechs fuenf16 anker43) anker63voll anker53 s

end Kern.ZN
