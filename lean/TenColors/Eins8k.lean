/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.Eins8j

open Finset
namespace Kern

set_option maxRecDepth 16384

section
variable {k : ℕ} {c : Finset (Fin 22) → Fin k} {P L H : Finset (Fin k)} {t : Fin k}

theorem eins8_eine_summe {f : Fin k → ℕ} {a : Fin k} {x : ℕ} (hx : f a ≤ x) : ∑ s ∈ {a}, f s ≤ x := by
  rwa [sum_singleton]

theorem eins8_drei_summe {f : Fin k → ℕ} {a b d : Fin k} (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d)
    {x y z : ℕ} (hx : f a ≤ x) (hy : f b ≤ y) (hz : f d ≤ z) :
    ∑ s ∈ {a, b, d}, f s ≤ x + (y + z) := by
  rw [sum_insert (by simp [ab, ad]), sum_pair bd]
  exact Nat.add_le_add hx (Nat.add_le_add hy hz)

theorem Eins8.zeile31_31 (h : Eins8 c P L H) (hT : L ∩ H = {t}) {a₁ a₂ b₁ b₂ : Fin k} (na : a₁ ≠ a₂) (nb : b₁ ≠ b₂)
    (ma₁ : a₁ ∈ L \ H) (ma₂ : a₂ ∈ L \ H) (mb₁ : b₁ ∈ H \ L) (mb₂ : b₂ ∈ H \ L)
    (ga₁ : Eins8Grenze c a₁ (eins8Match 22 3))
    (ga₂ : Eins8Grenze c a₂ (eins8Match 22 1))
    (gb₁ : Eins8Grenze (dual c) b₁ (eins8Match 22 3))
    (gb₂ : Eins8Grenze (dual c) b₂ (eins8Match 22 1)) :
    False := by
  have pa₁ := h.preisL ma₁ ga₁ einheit
    (w := [0,55,80,9,58,45,62,53,59,51,54,51,59,53,62,45,58,9,80,55,0])
    (v := [0,55,80,9,11,0,21,7,11,0,0,0,0,0,0,0,0,0,0,0,0])
    (r := [0,0,0,0,47,45,41,46,48,51,54,51,59,53,62,45,58,9,80,55,0])
    (by decide +kernel)
  have pa₂ := h.preisL ma₂ ga₂ einheit
    (w := [0,55,80,9,58,45,62,53,59,51,54,51,59,53,62,45,58,9,80,55,0])
    (v := [0,55,0,0,0,9,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0])
    (r := [0,0,80,9,58,36,55,53,59,51,54,51,59,53,62,45,58,9,80,55,0])
    (by decide +kernel)
  have pb₁ := h.preisH mb₁ gb₁ einheit
    (w := [0,55,80,9,58,45,62,53,59,51,54,51,59,53,62,45,58,9,80,55,0])
    (v := [0,0,0,0,0,0,0,0,0,0,0,0,11,7,21,0,11,9,80,55,0])
    (r := [0,55,80,9,58,45,62,53,59,51,54,51,48,46,41,45,47,0,0,0,0])
    (by decide +kernel)
  have pb₂ := h.preisH mb₂ gb₂ einheit
    (w := [0,55,80,9,58,45,62,53,59,51,54,51,59,53,62,45,58,9,80,55,0])
    (v := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,9,0,0,0,55,0])
    (r := [0,55,80,9,58,45,62,53,59,51,54,51,59,53,55,36,58,9,80,0,0])
    (by decide +kernel)
  exact h.zeile hT (eins8_teilpaar ma₁ ma₂) (eins8_teilpaar mb₁ mb₂)
    (card_pair na) (card_pair nb)
    (eins8_paar_summe na pa₁ pa₂) (eins8_paar_summe nb pb₁ pb₂) (by decide +kernel)

theorem Eins8.zeile31_22 (h : Eins8 c P L H) (hT : L ∩ H = {t}) {a₁ a₂ b₁ b₂ : Fin k} (na : a₁ ≠ a₂) (nb : b₁ ≠ b₂)
    (ma₁ : a₁ ∈ L \ H) (ma₂ : a₂ ∈ L \ H) (mb₁ : b₁ ∈ H \ L) (mb₂ : b₂ ∈ H \ L)
    (ga₁ : Eins8Grenze c a₁ (eins8Match 22 3))
    (ga₂ : Eins8Grenze c a₂ (eins8Match 22 1))
    (gb₁ : Eins8Grenze (dual c) b₁ (eins8Match 22 2))
    (gb₂ : Eins8Grenze (dual c) b₂ (eins8Match 22 2)) :
    False := by
  have pa₁ := h.preisL ma₁ ga₁ einheit
    (w := [0,11,17,2,12,9,11,11,12,11,11,11,10,11,12,9,12,2,15,12,0])
    (v := [0,11,17,2,4,0,4,2,3,1,1,0,0,0,0,0,0,0,0,0,0])
    (r := [0,0,0,0,8,9,7,9,9,10,10,11,10,11,12,9,12,2,15,12,0])
    (by decide +kernel)
  have pa₂ := h.preisL ma₂ ga₂ einheit
    (w := [0,11,17,2,12,9,11,11,12,11,11,11,10,11,12,9,12,2,15,12,0])
    (v := [0,11,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])
    (r := [0,0,17,2,12,7,11,11,12,11,11,11,10,11,12,9,12,2,15,12,0])
    (by decide +kernel)
  have pb₁ := h.preisH mb₁ gb₁ einheit
    (w := [0,11,17,2,12,9,11,11,12,11,11,11,10,11,12,9,12,2,15,12,0])
    (v := [0,0,0,0,0,0,0,0,0,0,0,0,0,2,2,2,0,0,15,12,0])
    (r := [0,11,17,2,12,9,11,11,12,11,11,11,10,9,10,7,12,2,0,0,0])
    (by decide +kernel)
  have pb₂ := h.preisH mb₂ gb₂ einheit
    (w := [0,11,17,2,12,9,11,11,12,11,11,11,10,11,12,9,12,2,15,12,0])
    (v := [0,0,0,0,0,0,0,0,0,0,0,0,0,2,2,2,0,0,15,12,0])
    (r := [0,11,17,2,12,9,11,11,12,11,11,11,10,9,10,7,12,2,0,0,0])
    (by decide +kernel)
  exact h.zeile hT (eins8_teilpaar ma₁ ma₂) (eins8_teilpaar mb₁ mb₂)
    (card_pair na) (card_pair nb)
    (eins8_paar_summe na pa₁ pa₂) (eins8_paar_summe nb pb₁ pb₂) (by decide +kernel)

theorem Eins8.zeile22_22 (h : Eins8 c P L H) (hT : L ∩ H = {t}) {a₁ a₂ b₁ b₂ : Fin k} (na : a₁ ≠ a₂) (nb : b₁ ≠ b₂)
    (ma₁ : a₁ ∈ L \ H) (ma₂ : a₂ ∈ L \ H) (mb₁ : b₁ ∈ H \ L) (mb₂ : b₂ ∈ H \ L)
    (ga₁ : Eins8Grenze c a₁ (eins8Match 22 2))
    (ga₂ : Eins8Grenze c a₂ (eins8Match 22 2))
    (gb₁ : Eins8Grenze (dual c) b₁ (eins8Match 22 2))
    (gb₂ : Eins8Grenze (dual c) b₂ (eins8Match 22 2)) :
    False := by
  have pa₁ := h.preisL ma₁ ga₁ einheit
    (w := [0,12,16,2,12,9,10,13,10,10,11,10,10,13,10,9,12,2,16,12,0])
    (v := [0,12,16,0,0,3,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0])
    (r := [0,0,0,2,12,6,10,9,10,10,11,10,10,13,10,9,12,2,16,12,0])
    (by decide +kernel)
  have pa₂ := h.preisL ma₂ ga₂ einheit
    (w := [0,12,16,2,12,9,10,13,10,10,11,10,10,13,10,9,12,2,16,12,0])
    (v := [0,12,16,0,0,3,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0])
    (r := [0,0,0,2,12,6,10,9,10,10,11,10,10,13,10,9,12,2,16,12,0])
    (by decide +kernel)
  have pb₁ := h.preisH mb₁ gb₁ einheit
    (w := [0,12,16,2,12,9,10,13,10,10,11,10,10,13,10,9,12,2,16,12,0])
    (v := [0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,3,0,0,16,12,0])
    (r := [0,12,16,2,12,9,10,13,10,10,11,10,10,9,10,6,12,2,0,0,0])
    (by decide +kernel)
  have pb₂ := h.preisH mb₂ gb₂ einheit
    (w := [0,12,16,2,12,9,10,13,10,10,11,10,10,13,10,9,12,2,16,12,0])
    (v := [0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,3,0,0,16,12,0])
    (r := [0,12,16,2,12,9,10,13,10,10,11,10,10,9,10,6,12,2,0,0,0])
    (by decide +kernel)
  exact h.zeile hT (eins8_teilpaar ma₁ ma₂) (eins8_teilpaar mb₁ mb₂)
    (card_pair na) (card_pair nb)
    (eins8_paar_summe na pa₁ pa₂) (eins8_paar_summe nb pb₁ pb₂) (by decide +kernel)

theorem Eins8.zeile5_21 (h : Eins8 c P L H) (hT : L ∩ H = {t}) {a₁ b₁ b₂ : Fin k} (nb : b₁ ≠ b₂)
    (ma₁ : a₁ ∈ L \ H) (mb₁ : b₁ ∈ H \ L) (mb₂ : b₂ ∈ H \ L)
    (ga₁ : Eins8Grenze c a₁ (eins8Match 22 5))
    (gb₁ : Eins8Grenze (dual c) b₁ (eins8Match 22 2))
    (gb₂ : Eins8Grenze (dual c) b₂ (eins8Match 22 1)) :
    False := by
  have pa₁ := h.preisL ma₁ ga₁ einheit
    (w := [0,621,2000,103,1207,874,1261,1272,1409,1393,1271,1166,1193,1159,1285,997,1273,222,1657,1335,0])
    (v := [0,0,2000,103,1207,874,0,393,380,348,164,15,0,0,0,0,0,0,0,0,0])
    (r := [0,621,0,0,0,0,1261,879,1029,1045,1107,1151,1193,1159,1285,997,1273,222,1657,1335,0])
    (by decide +kernel)
  have pb₁ := h.preisH mb₁ gb₁ einheit
    (w := [0,621,2000,103,1207,874,1261,1272,1409,1393,1271,1166,1193,1159,1285,997,1273,222,1657,1335,0])
    (v := [0,0,0,0,0,0,0,0,0,0,0,0,0,52,217,61,0,0,1657,1335,0])
    (r := [0,621,2000,103,1207,874,1261,1272,1409,1393,1271,1166,1193,1107,1068,936,1273,222,0,0,0])
    (by decide +kernel)
  have pb₂ := h.preisH mb₂ gb₂ einheit
    (w := [0,621,2000,103,1207,874,1261,1272,1409,1393,1271,1166,1193,1159,1285,997,1273,222,1657,1335,0])
    (v := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,86,222,0,0,0,1335,0])
    (r := [0,621,2000,103,1207,874,1261,1272,1409,1393,1271,1166,1193,1159,1199,775,1273,222,1657,0,0])
    (by decide +kernel)
  exact h.zeile hT (singleton_subset_iff.mpr ma₁) (eins8_teilpaar mb₁ mb₂)
    (card_singleton _) (card_pair nb)
    (eins8_eine_summe pa₁) (eins8_paar_summe nb pb₁ pb₂) (by decide +kernel)

theorem Eins8.zeile5_drei (h : Eins8 c P L H) (hT : L ∩ H = {t}) {a₁ b₁ b₂ : Fin k} (nb : b₁ ≠ b₂)
    (ma₁ : a₁ ∈ L \ H) (mb₁ : b₁ ∈ H \ L) (mb₂ : b₂ ∈ H \ L)
    (ga₁ : Eins8Grenze c a₁ (eins8Match 22 5))
    (gb₁ : Eins8Grenze (dual c) b₁ (eins8Drei 22))
    (gb₂ : Eins8Grenze (dual c) b₂ (eins8Drei 22)) :
    False := by
  have pa₁ := h.preisL ma₁ ga₁ einheit
    (w := [0,4,8,1,6,4,6,6,6,6,5,5,5,6,6,5,6,2,7,6,0])
    (v := [0,0,8,1,6,4,0,2,1,1,0,0,0,0,0,0,0,0,0,0,0])
    (r := [0,4,0,0,0,0,6,4,5,5,5,5,5,6,6,5,6,2,7,6,0])
    (by decide +kernel)
  have pb₁ := h.preisH mb₁ gb₁ einheit
    (w := [0,4,8,1,6,4,6,6,6,6,5,5,5,6,6,5,6,2,7,6,0])
    (v := [0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,2,0,0,7,6,0])
    (r := [0,4,8,1,6,4,6,6,6,6,5,5,5,5,5,3,6,2,0,0,0])
    (by decide +kernel)
  have pb₂ := h.preisH mb₂ gb₂ einheit
    (w := [0,4,8,1,6,4,6,6,6,6,5,5,5,6,6,5,6,2,7,6,0])
    (v := [0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,2,0,0,7,6,0])
    (r := [0,4,8,1,6,4,6,6,6,6,5,5,5,5,5,3,6,2,0,0,0])
    (by decide +kernel)
  exact h.zeile hT (singleton_subset_iff.mpr ma₁) (eins8_teilpaar mb₁ mb₂)
    (card_singleton _) (card_pair nb)
    (eins8_eine_summe pa₁) (eins8_paar_summe nb pb₁ pb₂) (by decide +kernel)

theorem Eins8.zeile5_111 (h : Eins8 c P L H) (hT : L ∩ H = {t}) {a₁ b₁ b₂ b₃ : Fin k} (nb : b₁ ≠ b₂) (nb₁ : b₁ ≠ b₃) (nb₂ : b₂ ≠ b₃)
    (ma₁ : a₁ ∈ L \ H) (mb₁ : b₁ ∈ H \ L) (mb₂ : b₂ ∈ H \ L) (mb₃ : b₃ ∈ H \ L)
    (ga₁ : Eins8Grenze c a₁ (eins8Match 22 5))
    (gb₁ : Eins8Grenze (dual c) b₁ (eins8Match 22 1))
    (gb₂ : Eins8Grenze (dual c) b₂ (eins8Match 22 1))
    (gb₃ : Eins8Grenze (dual c) b₃ (eins8Match 22 1)) :
    False := by
  have pa₁ := h.preisL ma₁ ga₁ einheit
    (w := [0,11,50,2,28,20,29,29,33,34,32,28,29,26,24,22,19,13,38,33,0])
    (v := [0,0,50,2,28,20,0,7,8,8,5,0,0,0,0,0,0,0,0,0,0])
    (r := [0,11,0,0,0,0,29,22,25,26,27,28,29,26,24,22,19,13,38,33,0])
    (by decide +kernel)
  have pb₁ := h.preisH mb₁ gb₁ einheit
    (w := [0,11,50,2,28,20,29,29,33,34,32,28,29,26,24,22,19,13,38,33,0])
    (v := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,33,0])
    (r := [0,11,50,2,28,20,29,29,33,34,32,28,29,26,24,22,19,13,38,0,0])
    (by decide +kernel)
  have pb₂ := h.preisH mb₂ gb₂ einheit
    (w := [0,11,50,2,28,20,29,29,33,34,32,28,29,26,24,22,19,13,38,33,0])
    (v := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,33,0])
    (r := [0,11,50,2,28,20,29,29,33,34,32,28,29,26,24,22,19,13,38,0,0])
    (by decide +kernel)
  have pb₃ := h.preisH mb₃ gb₃ einheit
    (w := [0,11,50,2,28,20,29,29,33,34,32,28,29,26,24,22,19,13,38,33,0])
    (v := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,33,0])
    (r := [0,11,50,2,28,20,29,29,33,34,32,28,29,26,24,22,19,13,38,0,0])
    (by decide +kernel)
  exact h.zeile hT (singleton_subset_iff.mpr ma₁) (insert_subset mb₁ (eins8_teilpaar mb₂ mb₃))
    (card_singleton _) (card_eq_three.mpr ⟨_, _, _, nb, nb₁, nb₂, rfl⟩)
    (eins8_eine_summe pa₁) (eins8_drei_summe nb nb₁ nb₂ pb₁ pb₂ pb₃) (by decide +kernel)

theorem Eins8.zeile_rest (h : Eins8 c P L H) (hT : L ∩ H = {t}) {a₁ b₁ : Fin k}
    (ma₁ : a₁ ∈ L \ H) (mb₁ : b₁ ∈ H \ L)
    (ga₁ : Eins8Grenze c a₁ (fun i => min (eins8B6 i) (eins8Match 22 2 i)))
    (gb₁ : Eins8Grenze (dual c) b₁ (fun i => min (eins8B6 i) (eins8Match 22 2 i))) :
    False := by
  have pa₁ := h.preisL ma₁ ga₁ einheit
    (w := [0,613,1000,102,704,538,758,737,728,671,669,671,728,737,758,538,704,102,1000,613,0])
    (v := [0,613,1000,102,87,0,237,162,124,31,0,0,0,0,0,0,0,0,0,0,0])
    (r := [0,0,0,0,617,538,521,575,604,640,669,671,728,737,758,538,704,102,1000,613,0])
    (by decide +kernel)
  have pb₁ := h.preisH mb₁ gb₁ einheit
    (w := [0,613,1000,102,704,538,758,737,728,671,669,671,728,737,758,538,704,102,1000,613,0])
    (v := [0,0,0,0,0,0,0,0,0,0,0,31,124,162,237,0,87,102,1000,613,0])
    (r := [0,613,1000,102,704,538,758,737,728,671,669,640,604,575,521,538,617,0,0,0,0])
    (by decide +kernel)
  exact h.zeile hT (singleton_subset_iff.mpr ma₁) (singleton_subset_iff.mpr mb₁)
    (card_singleton _) (card_singleton _)
    (eins8_eine_summe pa₁) (eins8_eine_summe pb₁) (by decide +kernel)

end
end Kern
