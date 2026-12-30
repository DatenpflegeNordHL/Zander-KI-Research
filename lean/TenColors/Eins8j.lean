/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.Eins8g
import TenColors.Eins8i

open Finset
namespace Kern

set_option maxRecDepth 8192

section
variable {k : ℕ} {c : Finset (Fin 22) → Fin k} {P L H : Finset (Fin k)} {t : Fin k}

def eins8Kl (c : Finset (Fin 22) → Fin k) (s : Fin k) : Finset (Finset (Fin 22)) :=
  (univ.powersetCard 2).filter fun e => c e = s

theorem eins8_mem_kl {e : Finset (Fin 22)} {s : Fin k} : e ∈ eins8Kl c s ↔ e.card = 2 ∧ c e = s := by
  simp [eins8Kl, mem_powersetCard]

theorem eins8_kl_graph (s : Fin k) : Eins8Graph univ (eins8Kl c s) := fun e he =>
  ⟨(eins8_mem_kl.mp he).1, subset_univ e⟩

def eins8Rang (c : Finset (Fin 22) → Fin k) (s : Fin k) (i : ℕ) : Finset (Finset (Fin 22)) :=
  (treffer c s).filter fun x => x.card = i

theorem Eins8.fast (h : Eins8 c P L H) {s : Fin k} (sL : s ∈ L) (i : ℕ) :
    Eins8Fast univ (eins8Kl (dual c) s) i (eins8Rang c s i) where
  sub x hx := mem_powersetCard.mpr ⟨subset_univ x, (mem_filter.mp hx).2⟩
  fehlt e he := by
    obtain ⟨e2, ce⟩ := eins8_mem_kl.mp he
    change c eᶜ = s at ce
    have ec : eᶜ.card = 20 := by rw [card_compl, Fintype.card_fin, e2]
    have info {x} (hx : x ∈ (eins8Rang c s i).filter fun x => Disjoint e x) :
        (Offen x ∧ c x = s) ∧ x.card = i ∧ x ⊆ eᶜ := by
      obtain ⟨hx, d⟩ := mem_filter.mp hx
      obtain ⟨hx, xi⟩ := mem_filter.mp hx
      exact ⟨mem_treffer.mp hx, xi, fun a ax => mem_compl.mpr fun ae => disjoint_left.mp d ae ax⟩
    by_cases i20 : i < 20
    · have no := h.st.unten eᶜ (offen_iff.mpr (by omega)) (by rw [ce]; exact sL)
      rw [ce] at no
      refine eins8_fuenf no (r := i) (fun x hx => ?_) fun x hx => (info hx).2.1
      obtain ⟨⟨ox, cx⟩, xi, xe⟩ := info hx
      exact ⟨cx, ox, Finset.ssubset_iff_subset_ne.mpr ⟨xe, fun r => by rw [r] at xi; omega⟩⟩
    · refine le_trans (card_le_one.mpr fun x hx y hy => ?_) (by decide : 1 ≤ 5)
      obtain ⟨_, xi, xe⟩ := info hx
      obtain ⟨_, yi, ye⟩ := info hy
      rw [eq_of_subset_of_card_le xe (by omega), eq_of_subset_of_card_le ye (by omega)]

def Eins8Grenze (c : Finset (Fin 22) → Fin k) (s : Fin k) (m : ℕ → ℕ) : Prop :=
  ∀ i ≤ 22, (eins8Rang c s i).card ≤ m i

theorem Eins8Grenze.dual {s : Fin k} {m : ℕ → ℕ} (g : Eins8Grenze (dual c) s m) :
    Eins8Grenze c s fun i => m (22 - i) := fun i i22 => by
  refine le_trans (card_le_card_of_injOn (fun x => xᶜ) (fun x hx => ?_)
    fun x _ y _ e => compl_injective e) (g (22 - i) (by omega))
  obtain ⟨hx, xi⟩ := mem_filter.mp (mem_coe.mp hx)
  obtain ⟨ox, cx⟩ := mem_treffer.mp hx
  refine mem_coe.mpr (mem_filter.mpr ⟨mem_treffer.mpr ⟨ox.compl, ?_⟩, by
    rw [card_compl, Fintype.card_fin, xi]⟩)
  change c xᶜᶜ = s
  rwa [compl_compl]

def Eins8Hat (c : Finset (Fin 22) → Fin k) (s : Fin k) (p : ℕ) : Prop :=
  ∃ M ⊆ eins8Kl c s, M.card = p ∧ Eins8Disj M

def Eins8Dreieck (c : Finset (Fin 22) → Fin k) (s : Fin k) : Prop :=
  ∃ x y z : Fin 22, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ {x, y} ∈ eins8Kl c s ∧ {x, z} ∈ eins8Kl c s ∧
    {y, z} ∈ eins8Kl c s

def Eins8Zaeh (c : Finset (Fin 22) → Fin k) (s : Fin k) : Prop :=
  ∀ B : Finset (Fin 22), 6 ≤ ((eins8Kl c s).filter fun x => Disjoint x B).card + 2 * B.card

theorem Eins8.hat (h : Eins8 c P L H) {s : Fin k} (sL : s ∈ L) {p : ℕ}
    (a : Eins8Hat (dual c) s p) : Eins8Grenze c s (eins8Match 22 p) := fun i _ => by
  obtain ⟨M, MG, rfl, d⟩ := a
  have := (h.fast sL i).matching (eins8_kl_graph s) MG d
  rwa [card_univ, Fintype.card_fin] at this

theorem Eins8.dreieck (h : Eins8 c P L H) {s : Fin k} (sL : s ∈ L)
    (a : Eins8Dreieck (dual c) s) : Eins8Grenze c s (eins8Drei 22) := fun i _ => by
  obtain ⟨x, y, z, xy, xz, yz, p, q, r⟩ := a
  have := (h.fast sL i).dreieck (eins8_kl_graph s) xy xz yz p q r
  rwa [card_univ, Fintype.card_fin] at this

theorem Eins8Zaeh.zwei {s : Fin k} (z : Eins8Zaeh c s) : Eins8Hat c s 2 := by
  have a := z ∅
  obtain ⟨e, he⟩ := card_pos.mp (show 0 < ((eins8Kl c s).filter fun x => Disjoint x ∅).card by
    rw [card_empty] at a; omega)
  have eG := (mem_filter.mp he).1
  have e2 := (eins8_mem_kl.mp eG).1
  have b := z e
  obtain ⟨f, hf⟩ := card_pos.mp (show 0 < ((eins8Kl c s).filter fun x => Disjoint x e).card by omega)
  obtain ⟨fG, d⟩ := mem_filter.mp hf
  have ne : e ≠ f := fun r => by
    subst r
    have := disjoint_self.mp d
    rw [this] at e2; simp at e2
  refine ⟨{e, f}, insert_subset eG (singleton_subset_iff.mpr fG), card_pair ne, ?_⟩
  intro a ha b hb nab
  simp only [mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact (nab rfl).elim
  · exact d.symm
  · exact d
  · exact (nab rfl).elim

theorem Eins8.zaeh (h : Eins8 c P L H) {s : Fin k} (sL : s ∈ L) (z : Eins8Zaeh (dual c) s) :
    Eins8Grenze c s fun i => min (eins8B6 i) (eins8Match 22 2 i) := fun i i22 => by
  refine le_min ?_ (h.hat sL z.zwei i i22)
  have mono (B : Finset (Fin 22)) (E : Finset (Finset (Fin 22)))
      (s : ((eins8Kl (dual c) s).filter fun x => Disjoint x B) ⊆ E) : 6 ≤ E.card + 2 * B.card :=
    (z B).trans (Nat.add_le_add_right (card_le_card s) _)
  refine (h.fast sL i).b6 (eins8_kl_graph s) (by simp) ?_ (fun a => ?_) fun a b => ?_
  · simpa using mono ∅ _ (filter_subset _ _)
  · have := mono {a} (eins8Ohne (eins8Kl (dual c) s) a) fun x hx => by
      obtain ⟨p, d⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨p, fun m => disjoint_left.mp d m (by simp)⟩
    rw [card_singleton] at this
    omega
  · have := mono {a, b} (eins8Ohne (eins8Ohne (eins8Kl (dual c) s) a) b) fun x hx => by
      obtain ⟨p, d⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨p, fun m => disjoint_left.mp d m (by simp)⟩,
        fun m => disjoint_left.mp d m (by simp)⟩
    have := card_le_two (a := a) (b := b)
    omega

/-! ### Prices -/

def eins8P (u : ℕ) (w : List ℕ) (c : Finset (Fin 22) → Fin k) (s : Fin k) : ℕ :=
  (u * masse (treffer c s) (gew w) + (univ : Finset (Equiv.Perm (Fin 22))).card - 1) /
    (univ : Finset (Equiv.Perm (Fin 22))).card

theorem eins8_ordnungen : 0 < (univ : Finset (Equiv.Perm (Fin 22))).card :=
  card_pos.mpr ⟨Equiv.refl _, mem_univ _⟩

theorem eins8_P_genug (u : ℕ) (w : List ℕ) (s : Fin k) : u * masse (treffer c s) (gew w) ≤
    eins8P u w c s * (univ : Finset (Equiv.Perm (Fin 22))).card := by
  have pos := eins8_ordnungen
  unfold eins8P
  generalize (univ : Finset (Equiv.Perm (Fin 22))).card = N at *
  have := Nat.lt_mul_div_succ (u * masse (treffer c s) (gew w) + N - 1) pos
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm N] at this
  omega

theorem eins8_P_le {u : ℕ} {w : List ℕ} {s : Fin k} {b : ℕ} (le : u * masse (treffer c s) (gew w) ≤
    b * (univ : Finset (Equiv.Perm (Fin 22))).card) : eins8P u w c s ≤ b := by
  have pos := eins8_ordnungen
  unfold eins8P
  generalize (univ : Finset (Equiv.Perm (Fin 22))).card = N at *
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul pos, Nat.succ_mul]
  omega

def eins8Geteilt (u : ℕ) (v r : List ℕ) (m : ℕ → ℕ) (lo hi : Bool) : ℕ :=
  eins8Direkt u 22 v m + rolle u 22 false false r lo hi

theorem Eins8.geteilt (h : Eins8 c P L H) {s : Fin k} {m : ℕ → ℕ} (g : Eins8Grenze c s m)
    (u : ℕ) {w v r : List ℕ} (sum : ∀ q < 23, gew w q = gew v q + gew r q) {lo hi : Bool}
    (l : decide (s ∈ L) = lo) (j : decide (s ∈ H) = hi) :
    eins8P u w c s ≤ eins8Geteilt u v r m lo hi := by
  refine eins8_P_le ?_
  have a := eins8_masse u v (treffer c s) m g
  have b := rolle_le h.st u r (g₁ := false) (g₂ := false) s (by simp) (by simp)
  rw [l, j] at b
  have e : masse (treffer c s) (gew w) = masse (treffer c s) (gew v) + masse (treffer c s) (gew r) := by
    unfold masse
    rw [← sum_add_distrib]
    refine sum_congr rfl fun q hq => ?_
    rw [sum q (mem_range.mp hq), Nat.add_mul]
  unfold eins8Geteilt
  rw [e, Nat.mul_add, Nat.add_mul]
  exact Nat.add_le_add a b

theorem Eins8.preisL (h : Eins8 c P L H) {s : Fin k} {m : ℕ → ℕ} (sL : s ∈ L \ H)
    (g : Eins8Grenze c s m) (u : ℕ) {w v r : List ℕ}
    (sum : ∀ q < 23, gew w q = gew v q + gew r q) :
    eins8P u w c s ≤ eins8Geteilt u v r m true false :=
  h.geteilt g u sum (by simpa using (mem_sdiff.mp sL).1) (by simpa using (mem_sdiff.mp sL).2)

theorem Eins8.preisH (h : Eins8 c P L H) {s : Fin k} {m : ℕ → ℕ} (sH : s ∈ H \ L)
    (g : Eins8Grenze (dual c) s m) (u : ℕ) {w v r : List ℕ}
    (sum : ∀ q < 23, gew w q = gew v q + gew r q) :
    eins8P u w c s ≤ eins8Geteilt u v r (fun i => m (22 - i)) false true :=
  h.geteilt g.dual u sum (by simpa using (mem_sdiff.mp sH).2) (by simpa using (mem_sdiff.mp sH).1)

theorem Eins8.zeile (h : Eins8 c P L H) (hT : L ∩ H = {t}) {A B : Finset (Fin k)} (AL : A ⊆ L \ H)
    (BH : B ⊆ H \ L) {a b : ℕ} (cA : A.card = a) (cB : B.card = b) {u : ℕ} {w : List ℕ}
    {VA VB : ℕ} (hA : ∑ s ∈ A, eins8P u w c s ≤ VA) (hB : ∑ s ∈ B, eins8P u w c s ≤ VB)
    (z : (decide (w.length + 1 = 22 ∧ kosten u (8 - (a + b)) 22 (4 - a) (4 - b) 1 false false w +
      (VA + VB) < u * w.sum)) = true) : False := by
  obtain ⟨tL, tH⟩ := Eins8.t_mem hT
  have dis : Disjoint A B := disjoint_left.mpr fun s x y =>
    (mem_sdiff.mp (AL x)).2 (mem_sdiff.mp (BH y)).1
  have AL' : A ⊆ L := AL.trans sdiff_subset
  have BH' : B ⊆ H := BH.trans sdiff_subset
  have eL : L \ (A ∪ B) = L \ A := by
    ext s
    simp only [mem_sdiff, mem_union, not_or]
    exact ⟨fun ⟨x, y, _⟩ => ⟨x, y⟩, fun ⟨x, y⟩ => ⟨x, y, fun m => (mem_sdiff.mp (BH m)).2 x⟩⟩
  have eH : H \ (A ∪ B) = H \ B := by
    ext s
    simp only [mem_sdiff, mem_union, not_or]
    exact ⟨fun ⟨x, _, y⟩ => ⟨x, y⟩, fun ⟨x, y⟩ => ⟨x, fun m => (mem_sdiff.mp (AL m)).2 x, y⟩⟩
  refine h.st.eins8_rest (R := A ∪ B) (union_subset (AL'.trans h.st.teilL) (BH'.trans h.st.teilH))
    (g₁ := false) (g₂ := false) (by simp) (by simp) (eins8P u w c)
    (fun s _ => eins8_P_genug u w s) ?_ ?_ ?_ ?_ ?_ z
  · rw [card_sdiff_of_subset (union_subset (AL'.trans h.st.teilL) (BH'.trans h.st.teilH)),
      card_union_of_disjoint dis, h.p8, cA, cB]
  · rw [eL, card_sdiff_of_subset AL', h.l4, cA]
  · rw [eH, card_sdiff_of_subset BH', h.h4, cB]
  · rw [eL, eH, ← card_singleton t, ← hT]
    congr 1
    ext s
    simp only [mem_inter, mem_sdiff]
    exact ⟨fun ⟨⟨x, _⟩, y, _⟩ => ⟨x, y⟩, fun ⟨x, y⟩ => ⟨⟨x, fun m => (mem_sdiff.mp (AL m)).2 y⟩, y,
      fun m => (mem_sdiff.mp (BH m)).2 x⟩⟩
  · rw [sum_union dis]; exact Nat.add_le_add hA hB

theorem eins8_paar_summe {f : Fin k → ℕ} {a b : Fin k} (ab : a ≠ b) {x y : ℕ} (hx : f a ≤ x)
    (hy : f b ≤ y) : ∑ s ∈ {a, b}, f s ≤ x + y := by
  rw [sum_pair ab]; exact Nat.add_le_add hx hy

theorem eins8_teilpaar {S : Finset (Fin k)} {a b : Fin k} (ha : a ∈ S) (hb : b ∈ S) : {a, b} ⊆ S :=
  insert_subset ha (singleton_subset_iff.mpr hb)

end
end Kern
