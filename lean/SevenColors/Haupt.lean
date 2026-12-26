/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.System
import Mathlib.Data.List.GetD

/-! Main theorem: integer weights on the inner ranks and one finite check exclude a system. -/

open Finset
namespace Kern
variable {d n k : ℕ}

/-- The hits of colour `t` in the open cube. -/
def treffer (c : Finset (Fin d) → Fin k) (t : Fin k) : Finset (Finset (Fin d)) :=
  univ.filter (fun x => Offen x ∧ c x = t)

theorem mem_treffer {c : Finset (Fin d) → Fin k} {t : Fin k} {x : Finset (Fin d)} :
    x ∈ treffer c t ↔ Offen x ∧ c x = t := by simp [treffer]

/-- Weights on all ranks from the list of the inner ones. -/
def gew (w : List ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => w.getD r 0

theorem gew_summe (w : List ℕ) : ∑ r ∈ range (w.length+1+1), gew w r = w.sum := by
  rw [sum_range_succ']
  simp only [gew, add_zero]
  rw [sum_range_succ, List.getD_eq_default _ _ le_rfl, add_zero]
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.length_cons, sum_range_succ', List.sum_cons, Nat.add_comm a]
    simpa using ih

theorem Offen.card_pos {x : Finset (Fin d)} (h : Offen x) : 0 < x.card :=
  Finset.card_pos.mpr (ne_empty_iff_nonempty.mp h.1)

theorem Offen.card_lt {x : Finset (Fin d)} (h : Offen x) : x.card < d := by
  have := card_lt_card (ssubset_univ_iff.mpr h.2)
  rwa [card_univ, Fintype.card_fin] at this

theorem offen_iff {x : Finset (Fin d)} : Offen x ↔ 0 < x.card ∧ x.card < d :=
  ⟨fun h => ⟨h.card_pos, h.card_lt⟩, fun ⟨a, b⟩ =>
    ⟨fun e => by simp [e] at a, fun e => by simp [e] at b⟩⟩

/-- **The marks satisfy the width condition.**  A lower anchor needs no actual hit at the
bottom: the last mark then is a hit, or the colour is common and has total width five. -/
theorem Auf.schmal {c : Finset (Fin d) → Fin k} {P L H : Finset (Fin k)} (h : System c P L H)
    (t : Fin k) : Schmal (treffer c t) (decide (t ∈ L)) (decide (t ∈ H)) := by
  intro a b _ ha hb r ar rb
  by_contra! big
  obtain ⟨F, sub, six⟩ := exists_subset_card_eq (show 6 ≤ _ from big)
  have inf (x) (hx : x ∈ F) : c x = t ∧ Offen x ∧ a ⊂ x ∧ x ⊂ b ∧ x.card = r := by
    obtain ⟨m, hit⟩ := mem_filter.mp (sub hx)
    obtain ⟨ax, xb, cx⟩ := mem_band.mp m
    obtain ⟨ox, e⟩ := mem_treffer.mp hit
    exact ⟨e, ox, Finset.ssubset_iff_subset_ne.mpr ⟨ax, fun e => by rw [e] at ar; omega⟩,
      Finset.ssubset_iff_subset_ne.mpr ⟨xb, fun e => by rw [← e] at rb; omega⟩, cx⟩
  have anti : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin d))) := fun x hx y hy ne s =>
    ne (eq_of_subset_of_card_le s
      (by rw [(inf x hx).2.2.2.2, (inf y hy).2.2.2.2]))
  have mk (Q : Finset (Fin d) → Prop) (q : ∀ x, Offen x → a ⊂ x → x ⊂ b → Q x) : Sechs c t Q :=
    ⟨F, six, fun x hx => ⟨(inf x hx).1, q x (inf x hx).2.1 (inf x hx).2.2.1 (inf x hx).2.2.2.1⟩,
      anti⟩
  simp only [mem_treffer, decide_eq_true_eq] at ha hb
  rcases ha with ⟨oa, rfl⟩ | ⟨_, tL⟩ <;> rcases hb with ⟨ob, eb⟩ | ⟨_, tH⟩
  · exact h.frei a b oa ob eb.symm (mk _ fun x o p q => ⟨o, p, q⟩)
  · exact h.oben a oa tH (mk _ fun x o p _ => ⟨o, p⟩)
  · subst eb
    exact h.unten b ob tL (mk _ fun x o _ q => ⟨o, q⟩)
  · exact h.beide t tL tH (mk _ fun x o _ _ => o)

/-- **Ledger.**  If on every weighted rank only colours of `Q` occur and colour `t` costs at
most `b t`, the costs of `Q` cover the weight.  Individual colours may be paid differently. -/
theorem bilanz {c : Finset (Fin d) → Fin k} {Q : Finset (Fin k)} (u : ℕ) (w : List ℕ)
    (len : w.length + 1 = d) (used : ∀ x, Offen x → gew w x.card ≠ 0 → c x ∈ Q) (b : Fin k → ℕ)
    (cost : ∀ t ∈ Q, u * masse (treffer c t) (gew w) ≤
      b t * (univ : Finset (Equiv.Perm (Fin d))).card) : u * w.sum ≤ ∑ t ∈ Q, b t := by
  set N := (univ : Finset (Equiv.Perm (Fin d))).card with hN
  have pos : 0 < N := Finset.card_pos.mpr ⟨Equiv.refl _, mem_univ _⟩
  have total : ∑ t ∈ Q, masse (treffer c t) (gew w) = w.sum * N := by
    rw [← gew_summe w, len]
    unfold masse
    rw [sum_comm, sum_mul]
    refine sum_congr rfl fun r hr => ?_
    rw [← mul_sum]
    by_cases zero : gew w r = 0
    · simp [zero]
    have r0 : 0 < r := Nat.pos_of_ne_zero fun e => zero (by rw [e]; rfl)
    have rd : r < d := by
      by_contra ge
      have : r = w.length + 1 := by have := mem_range.mp hr; omega
      exact zero (by rw [this]; exact List.getD_eq_default _ _ le_rfl)
    congr 1
    have off (p : Equiv.Perm (Fin d)) : Offen (cut p r) := by
      rw [offen_iff, cut_size p r rd.le]; exact ⟨r0, rd⟩
    rw [hN, card_eq_sum_card_fiberwise (f := fun p => c (cut p r)) (t := Q) (fun p _ =>
      used _ (off p) (by rwa [cut_size p r rd.le]))]
    refine sum_congr rfl fun t _ => ?_
    unfold freq
    exact congrArg card (filter_congr fun p _ => by simp [mem_treffer, off p])
  have := sum_le_sum cost
  rw [← mul_sum, total, ← sum_mul, ← Nat.mul_assoc] at this
  exact Nat.le_of_mul_le_mul_right this pos

/-! ### The numerical check -/

def mal : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => (n+1) * x

theorem mal_eq (a x : ℕ) : mal a x = a * x := by cases a <;> simp [mal]

/-- Possible first ranks of a colour without lower anchor; with guard at least three. -/
def erste (d : ℕ) (g : Bool) : List ℕ := (List.range d).filter fun i => (if g then 3 else 1) ≤ i

/-- Possible last ranks of a colour without upper anchor. -/
def letzte (d : ℕ) (g : Bool) : List ℕ :=
  (List.range d).filter fun i => 1 ≤ i ∧ i + (if g then 3 else 1) ≤ d

/-- Total cost (times `u`, rounded up) for palette size `p`, `l` lower and `h` upper
anchors, `s` common ones and guards `g₁`, `g₂`. -/
def kosten (u p d l h s : ℕ) (g₁ g₂ : Bool) (w : List ℕ) : ℕ :=
  mal (l-s) (hoechst u (gew w) [0] (letzte d g₂)) +
  mal (h-s) (hoechst u (gew w) (erste d g₁) [d]) +
  mal s (hoechst u (gew w) [0] [d]) +
  mal (p+s-(l+h)) (hoechst u (gew w) (erste d g₁) (letzte d g₂))

def pruef (u p d l h s : ℕ) (g₁ g₂ : Bool) (w : List ℕ) : Bool :=
  decide (w.length + 1 = d ∧ kosten u p d l h s g₁ g₂ w < u * w.sum)

/-- Cost of a single colour by its role. -/
def rolle (u d : ℕ) (g₁ g₂ : Bool) (w : List ℕ) (lo hi : Bool) : ℕ :=
  hoechst u (gew w) (if lo then [0] else erste d g₁) (if hi then [d] else letzte d g₂)

theorem rolle_le {c : Finset (Fin d) → Fin k} {P L H : Finset (Fin k)} (h : System c P L H)
    (u : ℕ) (w : List ℕ) {g₁ g₂ : Bool} (t : Fin k)
    (schutz₁ : g₁ = true → ∀ x, Offen x → x.card ≤ 2 → c x = t → t ∈ L)
    (schutz₂ : g₂ = true → ∀ x, Offen x → d ≤ x.card + 2 → c x = t → t ∈ H) :
    u * masse (treffer c t) (gew w) ≤
      rolle u d g₁ g₂ w (decide (t ∈ L)) (decide (t ∈ H)) *
        (univ : Finset (Equiv.Perm (Fin d))).card := by
  refine masse_le u (gew w) (h.schmal t) ?_ ?_ ?_ ?_
  · intro e; simp [e]
  · intro e x hx
    obtain ⟨ox, cx⟩ := mem_treffer.mp hx
    have := ox.card_pos
    have := ox.card_lt
    simp only [e, Bool.false_eq_true, ite_false, erste, List.mem_filter, List.mem_range,
      decide_eq_true_eq]
    refine ⟨by omega, ?_⟩
    split
    · rename_i g
      by_contra lt
      exact (decide_eq_false_iff_not.mp e) (schutz₁ g x ox (by omega) cx)
    · omega
  · intro e; simp [e]
  · intro e x hx
    obtain ⟨ox, cx⟩ := mem_treffer.mp hx
    have := ox.card_pos
    have := ox.card_lt
    simp only [e, Bool.false_eq_true, ite_false, letzte, List.mem_filter, List.mem_range,
      decide_eq_true_eq]
    refine ⟨by omega, by omega, ?_⟩
    split
    · rename_i g
      by_contra lt
      exact (decide_eq_false_iff_not.mp e) (schutz₂ g x ox (by omega) cx)
    · omega

theorem rollen_summe {L H Q : Finset (Fin k)} (LQ : L ⊆ Q) (HQ : H ⊆ Q) (f : Bool → Bool → ℕ) :
    ∑ t ∈ Q, f (decide (t ∈ L)) (decide (t ∈ H)) =
      (L.card - (L ∩ H).card) * f true false + (H.card - (L ∩ H).card) * f false true +
      (L ∩ H).card * f true true + (Q.card + (L ∩ H).card - (L.card + H.card)) * f false false := by
  have cls (C : Finset (Fin k)) (a b : Bool) (e : ∀ t ∈ C, decide (t ∈ L) = a ∧ decide (t ∈ H) = b) :
      ∑ t ∈ C, f (decide (t ∈ L)) (decide (t ∈ H)) = C.card * f a b := by
    rw [sum_congr rfl (fun t ht => by rw [(e t ht).1, (e t ht).2]), sum_const, nsmul_eq_mul,
      Nat.cast_id]
  rw [← sum_sdiff (union_subset LQ HQ), ← sum_sdiff (subset_union_left : L ⊆ L ∪ H),
    ← sum_inter_add_sum_sdiff L H, union_sdiff_left,
    cls (Q \ (L ∪ H)) false false (by simp),
    cls (H \ L) false true (by simp +contextual),
    cls (L ∩ H) true true (by simp +contextual),
    cls (L \ H) true false (by simp +contextual)]
  have a := card_union_add_card_inter L H
  have b := card_sdiff_of_subset (union_subset LQ HQ)
  have e1 := card_sdiff (s := H) (t := L)
  have e2 := card_sdiff (s := L) (t := H)
  rw [inter_comm] at e1
  rw [b, show Q.card - (L ∪ H).card = Q.card + (L ∩ H).card - (L.card + H.card) by omega]
  rw [e1, e2]
  ring

/-- **Main theorem.**  `Q` contains the colours that occur on ranks of positive weight;
colours outside `Q` cost nothing.  The guards concern only colours of `Q`. -/
theorem Auf.ausschluss {c : Finset (Fin d) → Fin k} {P L H Q : Finset (Fin k)}
    (h : System c P L H) (LQ : L ⊆ Q) (HQ : H ⊆ Q) {u : ℕ} {w : List ℕ} {g₁ g₂ : Bool}
    (used : ∀ x, Offen x → gew w x.card ≠ 0 → c x ∈ Q)
    (schutz₁ : g₁ = true → ∀ x, Offen x → x.card ≤ 2 → c x ∈ Q → c x ∈ L)
    (schutz₂ : g₂ = true → ∀ x, Offen x → d ≤ x.card + 2 → c x ∈ Q → c x ∈ H)
    (z : pruef u Q.card d L.card H.card (L ∩ H).card g₁ g₂ w = true) : False := by
  obtain ⟨len, lt⟩ := of_decide_eq_true z
  have := bilanz u w len used (fun t => rolle u d g₁ g₂ w (decide (t ∈ L)) (decide (t ∈ H)))
    (fun t ht => rolle_le h u w t (fun g x o s e => e ▸ schutz₁ g x o s (e ▸ ht))
      (fun g x o s e => e ▸ schutz₂ g x o s (e ▸ ht)))
  rw [rollen_summe LQ HQ (rolle u d g₁ g₂ w)] at this
  simp only [kosten, mal_eq] at lt
  simp only [rolle, ite_true, Bool.false_eq_true, ite_false] at this
  omega

/-! ### Exclusion statements -/

/-- No system in dimension `d` with `p` colours, `l` lower and `h` upper anchors, `s` of them
common.  The ambient number of colours is arbitrary, so blocked colours need no renaming. -/
def Aus (p d l h s : ℕ) : Prop :=
  ∀ (k : ℕ) (c : Finset (Fin d) → Fin k) (P L H : Finset (Fin k)), System c P L H →
    P.card = p → L.card = l → H.card = h → (L ∩ H).card = s → False

theorem Aus.dual {p d l h s : ℕ} (a : Aus p d l h s) : Aus p d h l s :=
  fun k c P L H st e1 e2 e3 e4 =>
    a k (Kern.dual c) P H L st.spiegel e1 e3 e2 (by rw [inter_comm]; exact e4)

/-- Larger dimensions are excluded as well. -/
theorem Aus.dimension {p d l h s : ℕ} (a : Aus p d l h s) (m : ℕ) : Aus p (d+m) l h s := by
  intro k c P L H st e1 e2 e3 e4
  obtain ⟨Y, _, cY⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (d+m)))) (n := d) (by simp)
  obtain ⟨e, _, _, st'⟩ := st.ausschnitt (empty_subset Y) (n := d) (by simp [cY])
    (fun t ht => .inl ht) (fun t ht => .inl ht)
  exact a k _ P L H st' e1 e2 e3 e4

/-- Impossible overlaps are excluded for trivial reasons. -/
theorem Aus.leer {p d l h s : ℕ} (b : p + s < l + h ∨ l < s ∨ h < s) : Aus p d l h s := by
  rintro k c P L H st rfl rfl rfl rfl
  have := card_union_add_card_inter L H
  have := card_le_card (union_subset st.teilL st.teilH)
  have := card_le_card (inter_subset_left : L ∩ H ⊆ L)
  have := card_le_card (inter_subset_right : L ∩ H ⊆ H)
  omega

/-- The two smaller exclusions behind a lower guard in dimension `d+2`. -/
def Stufe (p d l h s : ℕ) : Prop :=
  (s < h → Aus p d (l+1) h (s+1)) ∧ (l + h < p + s → Aus p d (l+1) h s)

theorem neuer_anker {P L H : Finset (Fin k)} {t : Fin k} (LP : L ⊆ P) (HP : H ⊆ P) (tP : t ∈ P)
    (tL : t ∉ L) : (insert t L).card = L.card + 1 ∧
      (((insert t L) ∩ H).card = (L ∩ H).card + 1 ∧ (L ∩ H).card < H.card ∨
       ((insert t L) ∩ H).card = (L ∩ H).card ∧ L.card + H.card < P.card + (L ∩ H).card) := by
  refine ⟨card_insert_of_notMem tL, ?_⟩
  by_cases tH : t ∈ H
  · left
    have nt : t ∉ L ∩ H := fun m => tL (mem_inter.mp m).1
    rw [insert_inter_of_mem tH, card_insert_of_notMem nt]
    exact ⟨rfl, card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_right, fun e => nt (by rwa [e])⟩)⟩
  · right
    rw [insert_inter_of_notMem tH]
    refine ⟨rfl, ?_⟩
    have := card_union_add_card_inter L H
    have : (L ∪ H).card < P.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨union_subset LP HP, fun e => by rw [← e, mem_union] at tP; tauto⟩)
    omega

/-- **Lower guard.**  A foreign colour on the first two ranks would be a new lower anchor. -/
theorem Auf.schutz {c : Finset (Fin (d+2)) → Fin k} {P L H : Finset (Fin k)} (h : System c P L H)
    (st : Stufe P.card d L.card H.card (L ∩ H).card) (x : Finset (Fin (d+2))) (ox : Offen x)
    (cx : x.card ≤ 2) : c x ∈ L := by
  by_contra fresh
  obtain ⟨X, xX, _, cX⟩ := exists_subsuperset_card_eq (subset_univ x) cx (by simp)
  obtain ⟨e, _, _, sys⟩ := h.ausschnitt (n := d) (L' := insert (c x) L) (H' := H) (subset_univ X)
    (by simp [cX, Nat.add_comm]) (fun t ht => by
      rcases mem_insert.mp ht with rfl | ht
      · exact .inr ⟨x, ox, rfl, xX⟩
      · exact .inl ht) (fun t ht => .inl ht)
  obtain ⟨a, b⟩ := neuer_anker h.teilL h.teilH (h.farben x ox) fresh
  rcases b with ⟨b, lt⟩ | ⟨b, lt⟩
  · exact st.1 lt k _ _ _ _ sys rfl a rfl b
  · exact st.2 lt k _ _ _ _ sys rfl a rfl b

theorem Auf.schutz_oben {c : Finset (Fin (d+2)) → Fin k} {P L H : Finset (Fin k)}
    (h : System c P L H) (st : Stufe P.card d H.card L.card (L ∩ H).card)
    (x : Finset (Fin (d+2))) (ox : Offen x) (cx : d+2 ≤ x.card + 2) : c x ∈ H := by
  have := h.spiegel.schutz (by rwa [inter_comm]) xᶜ ox.compl (by
    rw [card_compl, Fintype.card_fin]; omega)
  simpa [Kern.dual] using this

/-- **Exclusion from a certificate**, with optional guards from smaller exclusions. -/
theorem Aus.zeile {p d l h s : ℕ} (u : ℕ) (g₁ g₂ : Bool) (w : List ℕ)
    (z : pruef u p (d+2) l h s g₁ g₂ w = true)
    (s₁ : g₁ = true → Stufe p d l h s) (s₂ : g₂ = true → Stufe p d h l s) : Aus p (d+2) l h s := by
  rintro k c P L H st rfl rfl rfl rfl
  exact st.ausschluss st.teilL st.teilH (fun x o _ => st.farben x o)
    (fun g x o a _ => st.schutz (s₁ g) x o a) (fun g x o a _ => st.schutz_oben (s₂ g) x o a) z

/-- Exclusion without guards. -/
theorem Aus.frei {p d l h s : ℕ} (u : ℕ) (w : List ℕ)
    (z : pruef u p d l h s false false w = true) : Aus p d l h s := by
  rintro k c P L H st rfl rfl rfl rfl
  exact st.ausschluss st.teilL st.teilH (fun x o _ => st.farben x o) (by simp) (by simp) z

/-- One further colour `q` whose hits all lie on the last `r` inner ranks, where the
weights vanish.  `l`, `h`, `s` count the other colours. -/
def AusRand (p d l h s r : ℕ) : Prop :=
  ∀ (k : ℕ) (c : Finset (Fin d) → Fin k) (P L H : Finset (Fin k)) (q : Fin k), System c P L H →
    q ∈ P → (∀ x, Offen x → c x = q → d ≤ x.card + r) → (P.erase q).card = p →
    (L.erase q).card = l → (H.erase q).card = h → (L.erase q ∩ H.erase q).card = s → False

theorem AusRand.frei {p d l h s r : ℕ} (u : ℕ) (w : List ℕ)
    (z : pruef u p d l h s false false w = true)
    (null : ∀ i < d, d ≤ i + r → gew w i = 0) : AusRand p d l h s r := by
  rintro k c P L H q st _ rand rfl rfl rfl rfl
  exact (st.weniger (erase_subset q L) (erase_subset q H)).ausschluss
    (erase_subset_erase q st.teilL) (erase_subset_erase q st.teilH)
    (fun x o ne => mem_erase.mpr ⟨fun e => ne (null _ o.card_lt (rand x o e)), st.farben x o⟩)
    (by simp) (by simp) z

end Kern
