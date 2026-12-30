/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLTrio
import ExplicitBound.ZLVier

open Finset
open scoped BigOperators
namespace ZL
variable {B d k C i j : ℕ} {c : Finset (Fin d) → Fin k} {P L : Finset (Fin k)}
  {T V W U : Finset (Fin d)} {b : Fin k} {t : Tafel}

def Rot (c : Finset (Fin d) → Fin k) (b : Fin k) (T W : Finset (Fin d)) : Prop :=
  ∀ x ∈ T, ∀ y ∈ W, x ≠ y → c {x,y} = b

def Ausschluss (c : Finset (Fin d) → Fin k) (U : Finset (Fin d)) (i j : ℕ) : Prop :=
  ∀ b : Fin k, ∀ T V : Finset (Fin d), Disjoint T V → T ∪ V ⊆ U →
    T.card = i → V.card = j → Rot c b T (T ∪ V) → False

theorem Minimal.reine_vierer (m : Minimal B c P L) (dis : Disjoint T V)
    (red : Rot c b T (T ∪ V)) :
    ((T.card.choose 4 + V.card * T.card.choose 3 : ℕ) : ℚ) ≤
      ∑ X ∈ (T ∪ V).powersetCard 4, voll c L ∅ X := by
  let G := V ×ˢ T.powersetCard 3
  let f (z : Fin d × Finset (Fin d)) := insert z.1 z.2
  have ort (z) (hz : z ∈ G) : z.1 ∈ V ∧ z.2 ⊆ T ∧ z.2.card = 3 :=
    ⟨(mem_product.mp hz).1, mem_powersetCard.mp (mem_product.mp hz).2⟩
  have out (z) (hz : z ∈ G) : z.1 ∉ T :=
    fun ht => disjoint_left.mp dis ht (ort z hz).1
  have inj : Set.InjOn f ↑G := by
    intro z hz y hy e
    have eq : z.1 = y.1 := by
      have h : z.1 ∈ f y := e ▸ (show z.1 ∈ f z from mem_insert_self _ _)
      exact (mem_insert.mp h).resolve_right (fun a => out z hz ((ort y hy).2.1 a))
    have cl (z) (h : z ∈ G) : (f z).erase z.1 = z.2 :=
      erase_insert (fun e => out z h ((ort z h).2.1 e))
    exact Prod.ext eq (by rw [← cl _ hz, ← cl _ hy, eq, e])
  have dj : Disjoint (T.powersetCard 4) (G.image f) := by
    apply disjoint_left.mpr
    intro X hx h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact out z hz ((mem_powersetCard.mp hx).1 (mem_insert_self _ _))
  let A := T.powersetCard 4 ∪ G.image f
  have size : A.card = T.card.choose 4 + V.card * T.card.choose 3 := by
    rw [card_union_of_disjoint dj, card_image_iff.mpr inj, card_powersetCard]
    simp [G]
  have info (X) (hx : X ∈ A) :
      X ∈ (T ∪ V).powersetCard 4 ∧ ∀ x ∈ X, ∀ y ∈ X, x ≠ y → x ∈ T ∨ y ∈ T := by
    rcases mem_union.mp hx with h|h
    · obtain ⟨xt,eq⟩ := mem_powersetCard.mp h
      exact ⟨mem_powersetCard.mpr ⟨xt.trans subset_union_left,eq⟩,
        fun _ a _ _ _ => Or.inl (xt a)⟩
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    obtain ⟨zv,zt,zs⟩ := ort z hz
    refine ⟨mem_powersetCard.mpr ⟨insert_subset (mem_union_right _ zv) (zt.trans subset_union_left),
      ?_⟩, ?_⟩
    · unfold f
      rw [card_insert_of_notMem (fun a => out z hz (zt a)), zs]
    · intro x hx y hy ne
      rcases mem_insert.mp hx with e|h
      · exact Or.inr (zt ((mem_insert.mp hy).resolve_left (fun h => ne (e.trans h.symm))))
      · exact Or.inl (zt h)
  rw [← size, ← mul_one (A.card:ℚ), ← nsmul_eq_mul, ← sum_const]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := voll c L ∅)
    (show A ⊆ (T ∪ V).powersetCard 4 from fun X hx => (info X hx).1)
    (fun X _ _ => by unfold voll; split <;> norm_num))
  apply sum_le_sum
  intro X hx
  obtain ⟨h,ex⟩ := info X hx
  obtain ⟨sub,eq⟩ := mem_powersetCard.mp h
  have col (e) (he : e ∈ X.powersetCard 2) : c e = b := by
    obtain ⟨es,ee⟩ := mem_powersetCard.mp he
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp ee
    have xx := es (mem_insert_self _ _)
    have yy := es (mem_insert_of_mem (mem_singleton_self _))
    rcases ex x xx y yy ne with xt|yt
    · exact red x xt y (sub yy) ne
    · rw [pair_comm]
      exact red y yt x (sub xx) ne.symm
  have raw := (m.rein eq col).1
  simp [voll, raw, eq]

theorem Minimal.ausschluss (m : Minimal B c P L) (arm : Karg C c L U)
    (tp : t.p = 0) (tn : i+j = t.n) (big : 18 ≤ t.n) (tc : t.cap = t.n)
    (ok : t.alle C) (lt : t.b 4 * t.n.choose 4 < skala * (i.choose 4 + j * i.choose 3)) :
    Ausschluss c U i j := by
  intro b T V dis sub it jv red
  have vn : (T ∪ V).card = t.n := by rw [card_union_of_disjoint dis, it, jv, tn]
  have a : Raum C B c P L ∅ (T ∪ V) t := by
    refine ⟨m, ?_, by simp, tp.symm, vn, tc.le, ok⟩
    rw [empty_union]
    exact arm _ sub (by omega)
  have sat := a.satt (le_refl 4) (by omega)
  unfold Satz at sat
  rw [expect_eq_sum_div_card, card_powersetCard, vn,
    div_le_div_iff₀ (by exact_mod_cast Nat.choose_pos (by omega : 4 ≤ t.n))
      (by exact_mod_cast (by decide : 0 < skala))] at sat
  have pay := m.reine_vierer dis red
  rw [it,jv] at pay
  have bad : skala * (i.choose 4 + j * i.choose 3 : ℕ) ≤ t.b 4 * t.n.choose 4 := by
    have l := mul_le_mul_of_nonneg_right pay (Nat.cast_nonneg (α := ℚ) skala)
    rw [mul_comm] at l
    exact_mod_cast l.trans sat
  exact lt.not_ge bad

theorem Minimal.rot_klein (m : Minimal B c P L) (arm : Karg 32 c L U) : Ausschluss c U 20 0 :=
  m.ausschluss (t := Tafel.rotKlein) arm rfl rfl (by decide) rfl Tafel.rotKleinOk.1 (by decide +kernel)

theorem Minimal.rot_gross (m : Minimal B c P L) (arm : Karg 65 c L U) : Ausschluss c U 22 0 :=
  m.ausschluss (t := Tafel.rotGross) arm rfl rfl (by decide) rfl Tafel.rotGrossOk.1 (by decide +kernel)

theorem Minimal.rot_extra (m : Minimal B c P L) (arm : Karg 32 c L U) : Ausschluss c U 18 3 :=
  m.ausschluss (t := Tafel.rotExtra) arm rfl rfl (by decide) rfl Tafel.rotExtraOk.1 (by decide +kernel)

end ZL
