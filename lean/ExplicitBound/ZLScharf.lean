/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLVorratZahl
import ExplicitBound.ZLDrei

open Finset
open scoped BigOperators
namespace ZL
namespace Tafel
def regel (t : Tafel) (K i : ℕ) : Bool :=
  decide (i < 4) || decide (skala ≤ t.b i) ||
  (decide (i < t.cap) && t.test i i ((t.p+i-1)/2) K 1 (t.b i))
def alle (t : Tafel) (K : ℕ) := (List.range (t.cap+1)).all (t.regel K)
end Tafel

variable {K B d k r q s i M y l : ℕ} {c : Finset (Fin d) → Fin k} {P L : Finset (Fin k)}
  {S W X : Finset (Fin d)} {t : Tafel} {H : Finset (Fin d) → Finset (Fin k)}
  {g : Finset (Fin d) → ℚ} {f : Finset (Fin d) → Fin k → ℚ}

structure Raum (K B : ℕ) (c : Finset (Fin d) → Fin k) (P L : Finset (Fin k))
    (S W : Finset (Fin d)) (t : Tafel) : Prop where
  m : Minimal B c P L
  arm : masse c L (S ∪ W) ≤ K * (S ∪ W).card
  dis : Disjoint S W
  sp : S.card = t.p
  wn : W.card = t.n
  cn : t.cap ≤ t.n
  ok : t.alle K

namespace Raum
variable (a : Raum K B c P L S W t)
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
    (test : t.test r r s K 1 l)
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
  · have mass := a.arm
    rw [card_union_of_disjoint a.dis, a.sp, a.wn] at mass
    rw [eq W (Subset.refl _) rw', Nat.cast_one, one_mul]
    apply (sum_le_sum (s := L \ tot c L (S ∪ W)) (fun b _ =>
      spurmittel (c := c) a.dis (by omega : 2 ≤ r) (Subset.refl _) z b)).trans
    conv_lhs => simp only [div_eq_mul_inv, ← sum_mul]
    rw [← div_eq_mul_inv, a.wn]
    exact div_le_div_of_nonneg_right (by unfold masse at mass; exact_mod_cast mass) (by positivity)

end Raum

theorem Raum.satt (a : Raum K B c P L S W t) (ii : 4 ≤ i) (ic : i ≤ t.cap) :
    Satz c L S W t i := by
  induction h : t.cap - i using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    have ok : t.regel K i := List.all_eq_true.mp a.ok i (List.mem_range.mpr (by omega))
    simp only [Tafel.regel, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
    rcases ok with (small|big)|⟨lt,test⟩
    · omega
    · apply expect_le (powersetCard_nonempty.mpr (ic.trans (a.cn.trans a.wn.ge)))
      intro X _
      have le : (1:ℚ) ≤ (t.b i : ℚ) / skala := by
        rw [le_div_iff₀ (by exact_mod_cast (by decide : 0 < skala) : (0:ℚ) < skala), one_mul]
        exact_mod_cast big
      apply le_trans _ le
      unfold voll
      split <;> norm_num
    · have sat (q : ℕ) (iq : i < q) (qc : q ≤ t.cap) : Satz c L S W t q :=
        ih (t.cap-q) (by omega) (by omega) qc rfl
      apply a.mittel (H := fun X => tot c L (S ∪ X)) (F := fun T => S ∪ T)
        ii lt test sat (fun _ => sdiff_subset)
        (fun _ xy _ => tot_mono (union_subset_union (Subset.refl _) xy))
        (fun _ xw card => a.halbe xw (by omega)) (fun _ _ _ => rfl)
        (fun _ _ => ⟨subset_union_right, Subset.rfl⟩)
      intro T ht D hd
      obtain ⟨tw, e⟩ := mem_powersetCard.mp ht
      have size := card_union_of_disjoint (a.dis.mono_right tw)
      rw [a.sp, e] at size
      unfold voll
      split_ifs with top
      · have eq : tot c L (S ∪ T) = D := by
          apply eq_of_subset_of_card_le hd.1
          have le := hd.2.2
          dsimp at le
          rw [size] at top
          rw [← top, max_self] at le
          exact le
        have hit : c (S ∪ T) ∈ L \ D := by
          rw [← eq]
          refine mem_sdiff.mpr ⟨a.m.gesaettigt (card_pos.mp (by omega)) top, ?_⟩
          exact fun h => (mem_tot.mp h).2 _ (Subset.refl _) rfl
        exact (spur_eins (F := fun T => S ∪ T) (T := T) hit).ge
      · apply sum_nonneg
        intro b _
        unfold spur
        split <;> norm_num

end ZL
