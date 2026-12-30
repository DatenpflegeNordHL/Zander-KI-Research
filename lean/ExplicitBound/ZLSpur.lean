/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLRechnung
import ExplicitBound.ZLTabellen

open Finset
open scoped BigOperators
namespace ZL
variable {B d k r q s i M y l : ℕ} {c : Finset (Fin d) → Fin k} {P L : Finset (Fin k)}
  {S W X : Finset (Fin d)} {t : Tafel} {H : Finset (Fin d) → Finset (Fin k)}
  {g : Finset (Fin d) → ℚ} {f : Finset (Fin d) → Fin k → ℚ}

structure Rahmen (B : ℕ) (c : Finset (Fin d) → Fin k) (P L : Finset (Fin k))
    (S W : Finset (Fin d)) (t : Tafel) : Prop where
  m : Minimal B c P L
  arm : Arm 600 c L (S ∪ W)
  dis : Disjoint S W
  sp : S.card = t.p
  wn : W.card = t.n
  cn : t.cap ≤ t.n
  ok : t.geprueft

def voll (c : Finset (Fin d) → Fin k) (L : Finset (Fin k)) (S T : Finset (Fin d)) : ℚ :=
  if (tot c L (S ∪ T)).card = ((S ∪ T).card - 1)/2 then 1 else 0

def Satz (c : Finset (Fin d) → Fin k) (L : Finset (Fin k)) (S W : Finset (Fin d))
    (t : Tafel) (q : ℕ) : Prop :=
  (𝔼 T ∈ W.powersetCard q, voll c L S T) ≤ (t.b q : ℚ) / skala

def spur (c : Finset (Fin d) → Fin k) (F : Finset (Fin d) → Finset (Fin d))
    (T : Finset (Fin d)) (b : Fin k) : ℚ := if c (F T) = b then 1 else 0

theorem spurmittel {F : Finset (Fin d) → Finset (Fin d)} (dis : Disjoint S W)
    (ir : 2 ≤ r) (sub : X ⊆ W)
    (h : ∀ T ∈ W.powersetCard r, T ⊆ F T ∧ F T ⊆ S ∪ T) (b : Fin k) :
    (𝔼 T ∈ X.powersetCard r, spur c F T b) ≤ (beste c (S ∪ X) b : ℚ) / X.card.choose r := by
  let G := (X.powersetCard r).filter (fun T => c (F T) = b)
  have ex (T) (ht : T ∈ G) : T ⊆ X ∧ T.card = r ∧ T ⊆ F T ∧ F T ⊆ S ∪ T := by
    obtain ⟨tx, eq⟩ := mem_powersetCard.mp (mem_filter.mp ht).1
    exact ⟨tx, eq, h T (mem_powersetCard.mpr ⟨tx.trans sub,eq⟩)⟩
  have cmp (T) (ht : T ∈ G) (U) (hu : U ∈ G) (tu : F T ⊆ F U) : T = U := by
    obtain ⟨tx, e, tt, _⟩ := ex T ht
    obtain ⟨_, e', _, su⟩ := ex U hu
    apply eq_of_subset_of_card_le _ (by omega)
    exact fun x hx => (mem_union.mp (su (tu (tt hx)))).resolve_left
      (fun a => disjoint_left.mp dis a (sub (tx hx)))
  have good : Treffer c (S ∪ X) b (G.image F) := by
    constructor
    · intro Z hz
      obtain ⟨T, ht, rfl⟩ := mem_image.mp hz
      obtain ⟨tx, _, _, ft⟩ := ex T ht
      exact ⟨(mem_filter.mp ht).2, ft.trans (union_subset_union (Subset.refl _) tx)⟩
    · intro Z hz
      obtain ⟨T, ht, rfl⟩ := mem_image.mp hz
      exact (ir.trans (ex T ht).2.1.ge).trans (card_le_card (ex T ht).2.2.1)
    · intro Z hz Y hy zy
      obtain ⟨T, ht, rfl⟩ := mem_image.mp hz
      obtain ⟨U, hu, rfl⟩ := mem_image.mp hy
      exact congrArg F (cmp T ht U hu zy)
  have e : (G.image F).card = G.card :=
    card_image_iff.mpr (fun x hx z hz eq => cmp x hx z hz eq.subset)
  have le := good.le
  rw [e] at le
  unfold spur
  rw [expect_eq_sum_div_card, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, card_powersetCard]
  exact div_le_div_of_nonneg_right (by exact_mod_cast le) (by positivity)

namespace Rahmen
variable (a : Rahmen B c P L S W t)
include a

theorem ausfaelle (s : ℕ) (qc : q < t.cap) (sat : Satz c L S W t (q+1))
    (eq : ∀ X ⊆ W, X.card = q+1 → H X = tot c L (S ∪ X)) :
    (𝔼 X ∈ W.powersetCard (q+1), ausfall H s X) ≤ (t.aus s q : ℚ) / skala := by
  have ne := powersetCard_nonempty.mpr (qc.trans_le (a.cn.trans a.wn.ge))
  let j := (t.p+q)/2
  have pre (X) (hx : X ∈ W.powersetCard (q+1)) :
      ausfall H s X ≤ (if s < j then ((j-1-s:ℕ):ℚ) + voll c L S X else 0) := by
    obtain ⟨xw, e⟩ := mem_powersetCard.mp hx
    have size : (S ∪ X).card = t.p + (q+1) := by
      rw [card_union_of_disjoint (a.dis.mono_right xw), a.sp, e]
    have h := a.m.verlust (S := S ∪ X) (card_pos.mp (by omega))
    have top : ((S ∪ X).card - 1) / 2 = j := by unfold j; omega
    unfold ausfall voll
    rw [eq X xw e, top]
    split_ifs <;> norm_cast <;> omega
  apply (expect_le_expect pre).trans
  unfold Tafel.aus
  change _ ≤ (↑(if s < j then (j-1-s)*skala + t.b (q+1) else 0) : ℚ) / skala
  split_ifs with h
  · have sc : (0:ℚ) < skala := by exact_mod_cast (by decide : 0 < skala)
    simp only [expect_add_distrib, expect_const ne, Nat.cast_add, Nat.cast_mul,
      add_div, mul_div_cancel_right₀ _ sc.ne']
    exact add_le_add_right sat _
  · simp

theorem halbe (xw : X ⊆ W) (ne : 0 < X.card) :
    2 * (tot c L (S ∪ X)).card ≤ X.card + t.p := by
  have eq := card_union_of_disjoint (a.dis.mono_right xw)
  rw [a.sp] at eq
  have := a.m.verlust (S := S ∪ X) (card_pos.mp (by omega))
  omega

theorem mittel (ir : 4 ≤ r) (rc : r < t.cap)
    (test : t.test r r s 600 1 l)
    (sat : ∀ q, r < q → q ≤ t.cap → Satz c L S W t q)
    (sub : ∀ X, H X ⊆ L)
    (mono : ∀ {X Y}, r ≤ X.card → X ⊆ Y → Y ⊆ W → H X ⊆ H Y)
    (halb : ∀ X ⊆ W, X.card = r → 2 * (H X).card ≤ X.card + t.p)
    (eq : ∀ X ⊆ W, r < X.card → H X = tot c L (S ∪ X))
    {F : Finset (Fin d) → Finset (Fin d)}
    (z : ∀ T ∈ W.powersetCard r, T ⊆ F T ∧ F T ⊆ S ∪ T)
    (basis : ∀ T ∈ W.powersetCard r, ∀ D, erlaubt L H s T D →
      g T ≤ ∑ b ∈ L \ D, spur c F T b) :
    (𝔼 T ∈ W.powersetCard r, g T) ≤ (l:ℚ) / skala := by
  have rw' := rc.trans_le (a.cn.trans a.wn.ge)
  have ic : 5 ≤ t.cap.choose r :=
    (show 5 ≤ r+1 by omega).trans ((Nat.choose_succ_self_right r).ge.trans
      (Nat.choose_le_choose r rc))
  apply t.auswertung (H := H) (f := spur c F) (by omega : 2 ≤ r) le_rfl rc.le a.cn a.wn ic test
  · refine ⟨sub, mono, fun _ _ _ => by unfold w; positivity, ?_⟩
    intro X xw rx b hb
    have one : (𝔼 T ∈ X.powersetCard r, spur c F T b) ≤ 1 := by
      apply expect_le (powersetCard_nonempty.mpr rx)
      intro T _
      unfold spur
      split <;> norm_num
    rw [Nat.cast_one, one_mul]
    apply le_min one
    rcases rx.eq_or_lt with he|hl
    · rw [← he, Nat.choose_self]
      simpa using one.trans (by norm_num : (1:ℚ) ≤ 5)
    · rw [eq X xw hl] at hb
      exact (spurmittel a.dis (by omega : 2 ≤ r) xw z b).trans
        (div_le_div_of_nonneg_right (by exact_mod_cast a.m.beste_le hb) (by positivity))
  · exact basis
  · intro X xw rx
    rcases rx.eq_or_lt with he|hl
    · exact halb X xw he.symm
    · rw [eq X xw hl]
      exact a.halbe xw (by omega)
  · intro q rq qc
    exact a.ausfaelle s qc (sat _ (by omega) qc) (fun X xw e => eq X xw (by omega))
  · have mass := a.arm _ (Subset.refl _)
    rw [card_union_of_disjoint a.dis, a.sp, a.wn] at mass
    rw [eq W (Subset.refl _) rw', Nat.cast_one, one_mul]
    apply (sum_le_sum (s := L \ tot c L (S ∪ W)) (fun b _ =>
      spurmittel (c := c) a.dis (by omega : 2 ≤ r) (Subset.refl _) z b)).trans
    conv_lhs => simp only [div_eq_mul_inv, ← sum_mul]
    rw [← div_eq_mul_inv, a.wn]
    exact div_le_div_of_nonneg_right (by unfold masse at mass; exact_mod_cast mass) (by positivity)

end Rahmen
end ZL
