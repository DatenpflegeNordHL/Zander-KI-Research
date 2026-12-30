/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.Dreisatz
import TenColors.Schluss8
import SevenColors.DrittBaum
import SevenColors.DrittSchluss
import Mathlib.Combinatorics.Hall.Basic

open Finset
namespace Kern

/-- All smaller diagonals from Q strictly below q+2. -/
theorem voll_vor_Q {q : ℕ}
    (hQ : ∀ r, 4 ≤ r → r < q → ∀ s, Aus (r+2) (4*r+2) 3 3 s) :
    ∀ j ≤ q+1, Voll j (4*j) := by
  apply voll_bis
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro four le
    rcases (by omega : r = 4 ∨ 5 ≤ r) with rfl | five
    · exact anker62
    have a3 := (dreisatz (q := r) (by omega) (fun i hi il => hQ i hi (by omega))).2.1
    obtain ⟨t, rfl⟩ : ∃ t, r = t+1 := ⟨r-1, by omega⟩
    exact Anker.zwei four a3 (ih t (by omega) (by omega) (by omega))
      (voll_bis (t+1) (fun j a b => ih j (by omega) a (by omega)) (t+1) le_rfl).raute

/-- Three common anchors. The twenty traces of size three on six points give
incomparable closed intervals, each of which needs a common colour. -/
theorem q_drei {q : ℕ} (gross : 4 ≤ q) (v : Voll (q-1) (4*(q-1))) :
    Aus (q+2) (4*q+2) 3 3 3 := by
  classical
  intro k c P L H h hP _ _ both
  obtain ⟨U, _, u6⟩ := exists_subset_card_eq (show 6 ≤ (univ : Finset (Fin (4*q+2))).card by
    rw [card_univ, Fintype.card_fin]; omega)
  have hits : ∀ X, ∃ Z, X ∈ U.powersetCard 3 → Offen Z ∧ c Z ∈ L ∩ H ∧ Z ∩ U = X := by
    intro X
    by_cases mem : X ∈ U.powersetCard 3
    swap
    · exact ⟨X, fun a => (mem a).elim⟩
    obtain ⟨xu, x3⟩ := mem_powersetCard.mp mem
    let Y := (U \ X)ᶜ
    have xy : X ⊆ Y := fun i hi => by simp [Y, hi]
    have cy : Y.card = 4*q+2-3 := by
      unfold Y; rw [card_compl, Fintype.card_fin, card_sdiff_of_subset xu, u6, x3]
    obtain ⟨e, out, top, _⟩ := koordinaten (n := 4*(q-1)) xy (by omega)
    have sub (z : Finset (Fin (4*(q-1)))) : X ∪ z.map e ⊆ Y :=
      ((hebung_sub out).mpr (subset_univ z)).trans top.subset
    have off (z : Finset (Fin (4*(q-1)))) : Offen (X ∪ z.map e) := by
      have := card_le_card (sub z)
      rw [hebung_card out] at this
      exact offen_iff.mpr (by rw [hebung_card out]; omega)
    by_contra no
    have col (z : Finset (Fin (4*(q-1)))) : c (X ∪ z.map e) ∈ P \ (L ∩ H) := by
      refine mem_sdiff.mpr ⟨h.farben _ (off z), fun m => no ⟨_, fun _ => ⟨off z, m, ?_⟩⟩⟩
      refine Subset.antisymm (fun i hi => ?_) (subset_inter subset_union_left xu)
      obtain ⟨iz, iu⟩ := mem_inter.mp hi
      exact Classical.byContradiction fun ix => (mem_compl.mp (sub z iz)) (mem_sdiff.mpr ⟨iu, ix⟩)
    refine v k (teil c X e) (P \ (L ∩ H)) ?_ ?_
    · exact {
        teilL := empty_subset _
        teilH := empty_subset _
        farben := fun z _ => col z
        frei := fun a b _ _ eq s => h.frei _ _ (off a) (off b) eq (s.heben out fun z hz =>
          ⟨off z, (hebung_ssub out).mpr hz.2.1, (hebung_ssub out).mpr hz.2.2⟩)
        unten := fun _ _ x => by simp at x
        oben := fun _ _ x => by simp at x
        beide := fun _ x => by simp at x }
    · rw [card_sdiff_of_subset (inter_subset_left.trans h.teilL), hP, both]; omega
  choose S hs using hits
  have spur : ∀ X ∈ U.powersetCard 3, ∀ Y ∈ U.powersetCard 3, S X ⊆ S Y → X = Y := by
    intro X hx Y hy s
    refine eq_of_subset_of_card_le ?_ (by
      rw [(mem_powersetCard.mp hx).2, (mem_powersetCard.mp hy).2])
    rw [← (hs X hx).2.2, ← (hs Y hy).2.2]
    exact inter_subset_inter s (Subset.refl _)
  have bound := h.antikette ((U.powersetCard 3).image S) (by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact ⟨(hs x hx).1, (hs x hx).2.1⟩) (by
    intro x hx y hy s
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    exact congrArg S (spur a ha b hb s))
  rw [card_image_iff.mpr (fun x hx y hy eq => spur x hx y hy eq.subset)] at bound
  rw [card_powersetCard, u6, both, show Nat.choose 6 3 = 20 from rfl] at bound
  omega

/-- Q(6) is already unconditional, including overlap one . -/
theorem q_sechs (s : ℕ) : Aus 6 18 3 3 s := sechs18voll s

/-- Only disjoint lists at seven colours need the local assumption. -/
theorem q_sieben_gemeinsam {s : ℕ} (pos : 1 ≤ s) : Aus 7 22 3 3 s := by
  by_cases le : s ≤ 3
  · exact rest (m := 16) (by omega) (by omega) (by omega) (.alle sieben20voll)
      q_sechs (fun i => (fuenf16 i).dual)
  · exact .leer (by omega)

/-- Q(7) on 22 points. -/
theorem q_sieben (lokal : Lokal17) (s : ℕ) : Aus 7 22 3 3 s := by
  by_cases pos : 1 ≤ s
  · exact q_sieben_gemeinsam pos
  exact Aus.drei_oben (p := 4) (m := 13) (lokal.lokalB (by omega))
    (fun i => (sieben20voll i).dual) q_sechs fuenf16 anker53 anker43 s

/-- Q(8). The two steps on 24 and 26 points use the proved local bound.
The 17-point assumption enters through Q(7) and the overlap-one case of P(8,4). -/
theorem q_acht (lokal : Lokal17) (s : ℕ) : Aus 8 26 3 3 s := by
  -- The proof of lokalB_vierundzwanzig in DrittEnde.lean.
  have b24 := Dritt.lokalB_24_von Elfer.nicht_elf
  have p83 := paar_drei (r := 3) b24 le_rfl (acht22 lokal) sieben20voll sechs18 anker64 anker54
  exact Aus.drei_oben (p := 5) (m := 17) (b24.mono (by omega))
    (fun i => (p83 i).dual) (q_sieben lokal)
    (schritt_QB (r := 3) le_rfl q_sechs fuenf16 anker43) anker63voll anker53 s

/-- Only overlaps zero through two at nine or more colours remain, subject to Lokal17. -/
theorem formel_qfaelle (lokal : Lokal17)
    (hQ : ∀ q, 7 ≤ q → ∀ s, s ≤ 2 → Aus (q+2) (4*q+2) 3 3 s) (k : ℕ) :
    IsLeast (dimensionen k 5) (4*k) ∧ IsLeast (dimensionen k 6) (4*k) := by
  refine formel_drei ?_ k
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro four s
    rcases (by omega : q = 4 ∨ q = 5 ∨ q = 6 ∨ 7 ≤ q) with rfl | rfl | rfl | big
    · exact q_sechs s
    · exact q_sieben lokal s
    · exact q_acht lokal s
    rcases (by omega : s ≤ 2 ∨ s = 3 ∨ 3 < s) with small | rfl | large
    · exact hQ q big s small
    · exact q_drei four (voll_vor_Q (q := q) (fun r hr lt => ih r lt hr) (q-1) (by omega))
    · exact .leer (by omega)

open Dritt in
/-- The proof of Dritt.lokalB_24_von only uses Regeln17. This version
does not require the singletons to be coloured. -/
theorem q_lokal24 : ¬ ∃ f : Finset (Fin 24) → Option (Fin 3), Regeln17 f := by
  rintro ⟨f, R⟩
  obtain ⟨A, B, C, w⟩ := welt R (by omega)
  have k {B C} (w : Welt f A B C) : Zerlegt f C univ :=
    zerlegt (w.symm.lok le_rfl) 8 univ (w.acht le_rfl Elfer.nicht_elf univ) le_rfl (by simp)
  exact w.nicht_zerlegt (k w.symm) (k w)

/-- Upper pairs on an arbitrary selected set of points. Only the even ranks
of Regeln17 are used. The colouring on the whole cube need not colour
singletons in H, nor pairs outside the selected set. -/
theorem Auf.q_paar_oben {m p k n : ℕ} {c : Finset (Fin (m+9)) → Fin k}
    {P L H : Finset (Fin k)} (h : System c P L H) (hP : P.card = p+3)
    (hL : L.card = 3) (hH : H.card = 3)
    (three : ∀ s, Aus (p+2) (m+5) 3 3 s) (two : ∀ s, Aus (p+1) (m+3) 3 2 s)
    (a9 : Anker p 3 m) (lokal : ¬ ∃ f : Finset (Fin n) → Option (Fin 3), Regeln17 f)
    (V : Finset (Fin (m+9))) (size : n ≤ V.card) :
    ∃ Y ⊆ V, Y.card = 2 ∧ c Yᶜ ∉ H := by
  classical
  by_contra! old
  obtain ⟨W, sub, cw⟩ := exists_subset_card_eq size
  let e : Fin n ↪ Fin (m+9) :=
    (equivFinOfCardEq cw).symm.toEmbedding.trans (Function.Embedding.subtype _)
  have inside (X : Finset (Fin n)) : X.map e ⊆ V := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := mem_map.mp hi
    exact sub ((equivFinOfCardEq cw).symm j).property
  -- As in Aus.drei_oben, name the three upper anchors by Fin 3.
  let σ : ↥H ≃ Fin 3 := equivFinOfCardEq hH
  let f (x : Finset (Fin (m+9))) : Option (Fin 3) :=
    if g : Offen x ∧ c xᶜ ∈ H then some (σ ⟨c xᶜ, g.2⟩) else none
  let w (t : Fin 3) : Fin k := σ.symm t
  have wH (t) : w t ∈ H := (σ.symm t).property
  have winj {s t : Fin 3} (e : w s = w t) : s = t := σ.symm.injective (Subtype.ext e)
  have key (x t) : f x = some t ↔ Offen x ∧ c xᶜ = w t := by
    constructor
    · intro e
      by_cases g : Offen x ∧ c xᶜ ∈ H
      · simp only [f, dite_eq_left g, Option.some.injEq] at e
        exact ⟨g.1, by simp only [w, ← e, Equiv.symm_apply_apply]⟩
      · simp [f, dite_eq_right g] at e
    · rintro ⟨o, e⟩
      have g : Offen x ∧ c xᶜ ∈ H := ⟨o, e ▸ wH t⟩
      simp only [f, dite_eq_left g, Option.some.injEq]
      exact σ.symm.injective (Subtype.ext (by simpa using e))
  have some_of {x} (o : Offen x) (g : c xᶜ ∈ H) : ∃ t, f x = some t :=
    ⟨σ ⟨c xᶜ, g⟩, by simp [f, o, g]⟩
  have sechs {t X} (g : GesperrtAlle f t X) : Sechs c (w t) fun y => Offen y ∧ Xᶜ ⊂ y := by
    obtain ⟨F, six, hF, anti⟩ := g
    have s : Sechs (Kern.dual c) (w t) fun x => Offen x ∧ x ⊂ X :=
      ⟨F, six, fun x hx => by
        obtain ⟨o, e⟩ := (key x t).mp (hF x hx).1
        exact ⟨e, o, (hF x hx).2.2⟩, fun x hx y hy => anti x hx y hy⟩
    refine s.dual.mono fun y hy => ⟨by simpa using hy.1.compl, ?_⟩
    have := compl_ssubset_compl.mpr hy.2
    rwa [compl_compl] at this
  have off {X : Finset (Fin (m+9))} (pos : 0 < X.card) (kl : X.card ≤ 6) : Offen X :=
    offen_iff.mpr ⟨pos, by omega⟩
  have sperre (X t) (g : GesperrtAlle f t X) : f X ≠ some t := fun e => by
    obtain ⟨o, e⟩ := (key X t).mp e
    refine h.oben Xᶜ o.compl (e ▸ wH t) ?_
    rw [e]
    exact sechs g
  let g (X : Finset (Fin n)) := f (X.map e)
  have lift {X t} (b : Gesperrt246 g t X) : GesperrtAlle f t (X.map e) := by
    apply GesperrtAlle.heben e
    obtain ⟨F, six, hits, anti⟩ := b
    refine ⟨F, six, fun z hz => ⟨(hits z hz).1, ?_, (hits z hz).2.1⟩, anti⟩
    intro eq
    have := (hits z hz).2.2
    rw [eq, card_empty] at this
    omega
  refine lokal ⟨g, ?_, ?_, ?_, ?_⟩
  · intro X twoX
    have cx : (X.map e).card = 2 := by rw [card_map, twoX]
    exact some_of (off (by omega) (by omega)) (old _ (inside X) cx)
  · intro Z cz t all
    have block := lift (X := Z) (t := t) ⟨powersetCard 2 Z,
      by rw [card_powersetCard, cz]; rfl, fun x hx => by
        obtain ⟨xz, cx⟩ := mem_powersetCard.mp hx
        exact ⟨all x xz cx, echt xz (by omega), .inl cx⟩,
      fun x hx y hy ne s => ne (eq_of_subset_of_card_le s
        (by rw [(mem_powersetCard.mp hx).2, (mem_powersetCard.mp hy).2]))⟩
    generalize Xeq : Z.map e = X at block
    have cx : X.card = 4 := by rw [← Xeq, card_map, cz]
    have o : Offen X := off (by omega) (by omega)
    obtain ⟨s, fs⟩ := some_of o (h.gesperrt_oben (m := m+5) (B := {w t})
      (singleton_subset_iff.mpr (wH t)) o.compl (by omega)
      (fun r hr => by rw [mem_singleton.mp hr]; exact sechs block)
      (by rw [card_singleton, hP, hL, hH]; exact three))
    exact ⟨s, fun a => sperre X t block (a ▸ fs), by unfold g; rw [Xeq]; exact fs⟩
  · intro Z cz s t ne gs gt
    have a := lift gs
    have b := lift gt
    generalize Xeq : Z.map e = X at a b
    have cx : X.card = 6 := by rw [← Xeq, card_map, cz]
    have o : Offen X := off (by omega) (by omega)
    obtain ⟨r, fr⟩ := some_of o (h.gesperrt_oben (m := m+3) (B := {w s, w t})
      (insert_subset (wH s) (singleton_subset_iff.mpr (wH t))) o.compl (by omega)
      (fun r hr => by
        rcases mem_insert.mp hr with rfl | hr
        · exact sechs a
        · rw [mem_singleton.mp hr]; exact sechs b)
      (by rw [card_pair fun e => ne (winj e), hP, hL, hH]; exact two))
    exact ⟨r, fun u => sperre X s a (u ▸ fr), fun u => sperre X t b (u ▸ fr),
      by unfold g; rw [Xeq]; exact fr⟩
  · intro X cx
    have cy : (X.map e).card = 9 := by rw [card_map, cx]
    obtain ⟨t, tH, no⟩ := h.nicht_gesperrt (m := m) (Subset.refl H) (X := X.map e)
      (by omega) (by omega) (by rw [hP, hL, hH]; exact a9)
    refine ⟨σ ⟨t, tH⟩, fun b => no ?_⟩
    simpa only [w, Equiv.symm_apply_apply] using sechs (lift b)

/-- In a possible first failure at j = q+4, every set of 24 points contains
a new pair on each side. With Lokal17, 17 points suffice. -/
theorem Auf.q_paare {q k : ℕ} (gross : 2 ≤ q)
    (hQ : ∀ r, 4 ≤ r → r ≤ q+1 → ∀ s, Aus (r+2) (4*r+2) 3 3 s)
    {c : Finset (Fin (4*q+10)) → Fin k} {P L H : Finset (Fin k)} (h : System c P L H)
    (hP : P.card = q+4) (hL : L.card = 3) (hH : H.card = 3)
    (V : Finset (Fin (4*q+10))) (size : 24 ≤ V.card ∨ Lokal17 ∧ 17 ≤ V.card) :
    (∃ X ⊆ V, X.card = 2 ∧ c X ∉ L) ∧ (∃ Y ⊆ V, Y.card = 2 ∧ c Yᶜ ∉ H) := by
  obtain ⟨three, two, a9⟩ := vor_erstem_fehler gross hQ
  have excl : ∃ n ≤ V.card, ¬ ∃ f : Finset (Fin n) → Option (Fin 3), Regeln17 f := by
    rcases size with le | ⟨lokal, le⟩
    · exact ⟨24, le, q_lokal24⟩
    · exact ⟨17, le, lokal⟩
  obtain ⟨n, le, lokal⟩ := excl
  constructor
  · simpa only [Kern.dual, compl_compl] using
      h.spiegel.q_paar_oben (m := 4*q+1) (p := q+1) hP hH hL three two a9 lokal V le
  · exact h.q_paar_oben (m := 4*q+1) (p := q+1) hP hL hH three two a9 lokal V le

/-- Removing a missed common colour and adding the two actual endpoint
colours preserves both list sizes. The two new colours may be equal. -/
theorem Auf.q_treffer {d k p : ℕ} {c : Finset (Fin (d+4)) → Fin k}
    {P L H : Finset (Fin k)} (h : System c P L H) (hP : P.card = p+1)
    (aus : ∀ s, Aus p d L.card H.card s) {t : Fin k} (tl : t ∈ L) (th : t ∈ H)
    {X Y : Finset (Fin (d+4))} (x2 : X.card = 2) (y2 : Y.card = 2)
    (nx : c X ∉ L) (ny : c Yᶜ ∉ H) (dis : Disjoint X Y) :
    ∃ Z, X ⊂ Z ∧ Z ⊂ Yᶜ ∧ c Z = t := by
  have xy : X ⊆ Yᶜ := fun _ hx => mem_compl.mpr (disjoint_left.mp dis hx)
  have cy : Yᶜ.card = d+2 := by rw [card_compl, Fintype.card_fin, y2]; omega
  by_contra miss
  refine h.abzug (p := p) (n := d) (B := {t}) (L' := insert (c X) (L.erase t))
    (H' := insert (c Yᶜ) (H.erase t)) xy (by omega)
    (singleton_subset_iff.mpr (h.teilL tl)) (by simpa using hP) ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun z a b m => miss ⟨z, a, b, mem_singleton.mp m⟩
  · intro u hu m
    rw [mem_singleton.mp m] at hu
    rcases mem_insert.mp hu with e | hu
    · exact nx (e ▸ tl)
    · exact notMem_erase _ _ hu
  · intro u hu m
    rw [mem_singleton.mp m] at hu
    rcases mem_insert.mp hu with e | hu
    · exact ny (e ▸ th)
    · exact notMem_erase _ _ hu
  · intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · exact .inr ⟨X, offen_iff.mpr (by omega), rfl, Subset.refl _⟩
    · exact .inl (mem_of_mem_erase hu)
  · intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · exact .inr ⟨Yᶜ, offen_iff.mpr (by omega), rfl, Subset.refl _⟩
    · exact .inl (mem_of_mem_erase hu)
  · rw [card_insert_of_notMem fun m => nx (mem_of_mem_erase m), card_erase_add_one tl,
      card_insert_of_notMem fun m => ny (mem_of_mem_erase m), card_erase_add_one th]
    exact aus

section
variable {d : ℕ}

/-- A finite nested family can be made into initial segments of one order.
Sort by the number of sets missing a point, breaking ties by the point. -/
private theorem ordnung_kette (D : Finset (Finset (Fin d)))
    (chain : ∀ X ∈ D, ∀ Y ∈ D, X ⊆ Y ∨ Y ⊆ X) :
    ∃ p : Equiv.Perm (Fin d), ∀ X ∈ D, cut p X.card = X := by
  let miss (i : Fin d) := D.filter (fun X => i ∉ X)
  let key (i : Fin d) := toLex ((miss i).card, i)
  have inj : Function.Injective key := fun _ _ e => congrArg Prod.snd (toLex.injective e)
  let S := univ.image key
  have size : S.card = d := by
    unfold S
    rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin]
  let iso := (S.orderIsoOfFin size).symm
  let label (i : Fin d) : ↥S := ⟨key i, mem_image_of_mem _ (mem_univ i)⟩
  let pos (i : Fin d) := iso (label i)
  have bij : Function.Bijective pos := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ e => inj (congrArg Subtype.val (iso.injective e)), rfl⟩
  let p := Equiv.ofBijective pos bij
  refine ⟨p, fun X hx => ?_⟩
  have before (i j : Fin d) (hi : i ∈ X) (hj : j ∉ X) : p i < p j := by
    have sub : miss i ⊆ miss j := by
      intro Y hy
      obtain ⟨yd, iy⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨yd, fun jy => ?_⟩
      rcases chain X hx Y yd with xy | yx
      · exact iy (xy hi)
      · exact hj (yx jy)
    have lt := card_lt_card ((ssubset_iff_of_subset sub).mpr
      ⟨X, mem_filter.mpr ⟨hx, hj⟩, fun m => (mem_filter.mp m).2 hi⟩)
    exact iso.strictMono (show label i < label j from Prod.Lex.left i j lt)
  have size' := cut_size p X.card (by simpa using card_le_univ X)
  refine (eq_of_subset_of_card_le (s := X) (t := cut p X.card) ?_ size'.le).symm
  intro i hi
  by_contra no
  have sub : cut p X.card ⊆ X := by
    intro j hj
    by_contra out
    exact no (mem_cut.mpr (lt_trans (before i j hi out) (mem_cut.mp hj)))
  exact no ((eq_of_subset_of_card_le sub size'.ge).symm.subset hi)

/-- Hall's matching gives each hit a distinct strict predecessor or one of
five starting places. Maximal members of any subfamily form an antichain. -/
private theorem fuenf_vorgaenger (F : Finset (Finset (Fin d)))
    (width : ∀ A ⊆ F, (∀ X ∈ A, ∀ Y ∈ A, X ⊆ Y → X = Y) → A.card ≤ 5) :
    ∃ f : ↥F → ↥F ⊕ Fin 5, Function.Injective f ∧
      ∀ x y, f x = .inl y → y.val ⊂ x.val := by
  classical
  let N (x : ↥F) : Finset (↥F ⊕ Fin 5) :=
    (univ.filter fun y : ↥F => y.val ⊂ x.val).disjSum univ
  obtain ⟨f, inj, hf⟩ := (all_card_le_biUnion_card_iff_exists_injective N).mp (by
    intro S
    rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp
    let G := S.filter fun x => ∃ y ∈ S, x.val ⊂ y.val
    have gs : G ⊆ S := filter_subset _ _
    have small : (S \ G).card ≤ 5 := by
      rw [← card_image_of_injective _ (Subtype.val_injective (p := fun x => x ∈ F))]
      apply width
      · intro X hX
        obtain ⟨x, _, rfl⟩ := mem_image.mp hX
        exact x.property
      · intro X hX Y hY sub
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hX
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hY
        by_contra ne
        exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, y, (mem_sdiff.mp hy).1,
          Finset.ssubset_iff_subset_ne.mpr ⟨sub, ne⟩⟩)
    have sub : G.disjSum (univ : Finset (Fin 5)) ⊆ S.biUnion N := by
      intro z hz
      rcases mem_disjSum.mp hz with ⟨x, hx, rfl⟩ | ⟨i, hi, rfl⟩
      · obtain ⟨_, y, hy, xy⟩ := mem_filter.mp hx
        exact mem_biUnion.mpr ⟨y, hy, mem_disjSum.mpr
          (.inl ⟨x, mem_filter.mpr ⟨mem_univ _, xy⟩, rfl⟩)⟩
      · exact mem_biUnion.mpr ⟨x₀, hx₀, mem_disjSum.mpr (.inr ⟨i, hi, rfl⟩)⟩
    have bound := card_le_card sub
    rw [card_disjSum, card_univ, Fintype.card_fin] at bound
    rw [card_sdiff_of_subset gs] at small
    omega)
  refine ⟨f, inj, fun x y e => ?_⟩
  have mem := hf x
  rw [e] at mem
  rcases mem_disjSum.mp mem with ⟨z, hz, eq⟩ | ⟨_, _, eq⟩
  · cases eq
    exact (mem_filter.mp hz).2
  · cases eq

/-- Dilworth for width at most five, with the chains extended to orders.
Following the unique successor from the five starts covers the family. -/
theorem fuenf_ordnungen (F : Finset (Finset (Fin d)))
    (width : ∀ A ⊆ F, (∀ X ∈ A, ∀ Y ∈ A, X ⊆ Y → X = Y) → A.card ≤ 5) :
    ∃ p : Fin 5 → Equiv.Perm (Fin d), ∀ X ∈ F, ∃ i, cut (p i) X.card = X := by
  classical
  obtain ⟨f, inj, lower⟩ := fuenf_vorgaenger F width
  let step : ↥F ⊕ Fin 5 → ↥F ⊕ Fin 5 := Function.extend f Sum.inl id
  have next (x) : step (f x) = .inl x := inj.extend_apply _ _ _
  let read : ↥F ⊕ Fin 5 → Finset (Fin d) := Sum.elim Subtype.val (fun _ => ∅)
  have grows (z) : read z ⊆ read (step z) := by
    by_cases im : ∃ x, f x = z
    · obtain ⟨x, rfl⟩ := im
      rw [next]
      cases e : f x with
      | inl y => exact (lower x y e).subset
      | inr _ => exact empty_subset _
    · rw [show step z = z from Function.extend_apply' _ _ z im]
  have reach (x : ↥F) : ∃ i : Fin 5, ∃ n : ℕ, step^[n] (.inr i) = .inl x := by
    induction hx : x.val.card using Nat.strong_induction_on generalizing x with
    | _ m ih =>
      cases e : f x with
      | inr i => exact ⟨i, 1, by rw [← e]; exact next x⟩
      | inl y =>
        have lt := card_lt_card (lower x y e)
        obtain ⟨i, n, eq⟩ := ih y.val.card (by omega) y rfl
        exact ⟨i, n+1, by rw [Function.iterate_succ_apply', eq, ← e, next]⟩
  let orbit (i : Fin 5) (n : ℕ) := read (step^[n] (.inr i))
  have mono (i) : Monotone (orbit i) := by
    apply monotone_nat_of_le_succ
    intro n
    unfold orbit
    rw [Function.iterate_succ_apply']
    exact grows _
  let D (i : Fin 5) := univ.filter (fun X => ∃ n, orbit i n = X)
  have chain (i) : ∀ X ∈ D i, ∀ Y ∈ D i, X ⊆ Y ∨ Y ⊆ X := by
    intro X hx Y hy
    obtain ⟨a, rfl⟩ := (mem_filter.mp hx).2
    obtain ⟨b, rfl⟩ := (mem_filter.mp hy).2
    exact (le_total a b).imp (fun h => mono i h) (fun h => mono i h)
  choose p hp using fun i => ordnung_kette (D i) (chain i)
  refine ⟨p, fun X hx => ?_⟩
  obtain ⟨i, n, eq⟩ := reach ⟨X, hx⟩
  exact ⟨i, hp i X (mem_filter.mpr ⟨mem_univ _, n, by unfold orbit; rw [eq]; rfl⟩)⟩

/-- All hits of a common anchor are initial segments of five fixed orders. -/
theorem Auf.anker_ordnungen {k : ℕ} {c : Finset (Fin d) → Fin k}
    {P L H : Finset (Fin k)} (h : System c P L H) {t : Fin k} (tl : t ∈ L) (th : t ∈ H) :
    ∃ p : Fin 5 → Equiv.Perm (Fin d), ∀ Z, Offen Z → c Z = t → ∃ i, cut (p i) Z.card = Z := by
  have width : ∀ A ⊆ treffer c t, (∀ X ∈ A, ∀ Y ∈ A, X ⊆ Y → X = Y) → A.card ≤ 5 := by
    intro A sub anti
    by_contra! big
    obtain ⟨B, ba, six⟩ := exists_subset_card_eq (show 6 ≤ A.card from big)
    exact h.beide t tl th ⟨B, six, fun z hz => (mem_treffer.mp (sub (ba hz))).symm,
      fun x hx y hy ne s => ne (anti x (ba hx) y (ba hy) s)⟩
  obtain ⟨p, hp⟩ := fuenf_ordnungen _ width
  exact ⟨p, fun Z o eq => hp Z (mem_treffer.mpr ⟨o, eq⟩)⟩

end

/-- Separation at a possible first failure j = q+4. The five orders are
chosen once per common anchor, before quantifying over the disjoint pairs. -/
theorem Auf.q_trennung {q k : ℕ} (gross : 2 ≤ q)
    (hQ : ∀ r, 4 ≤ r → r ≤ q+1 → ∀ s, Aus (r+2) (4*r+2) 3 3 s)
    {c : Finset (Fin (4*q+10)) → Fin k} {P L H : Finset (Fin k)} (h : System c P L H)
    (hP : P.card = q+4) (hL : L.card = 3) (hH : H.card = 3)
    {t : Fin k} (tl : t ∈ L) (th : t ∈ H) :
    ∃ p : Fin 5 → Equiv.Perm (Fin (4*q+10)),
      (∀ Z, Offen Z → c Z = t → ∃ i, cut (p i) Z.card = Z) ∧
      ∀ X Y : Finset (Fin (4*q+10)), X.card = 2 → Y.card = 2 →
        c X ∉ L → c Yᶜ ∉ H → Disjoint X Y →
        ∃ i, ∀ x ∈ X, ∀ y ∈ Y, p i x < p i y := by
  obtain ⟨p, hp⟩ := h.anker_ordnungen tl th
  refine ⟨p, hp, fun X Y x2 y2 nx ny dis => ?_⟩
  have prev := (vor_erstem_fehler gross hQ).1
  obtain ⟨Z, xz, zy, zt⟩ := h.q_treffer (d := 4*q+6) (p := q+3) hP
    (by rw [hL, hH]; exact prev) tl th x2 y2 nx ny dis
  obtain ⟨i, eq⟩ := hp Z (offen_zwischen xz zy) zt
  refine ⟨i, fun x hx y hy => ?_⟩
  have before := mem_cut.mp (show x ∈ cut (p i) Z.card by rw [eq]; exact xz.subset hx)
  have after : ¬ (p i y).val < Z.card := fun lt =>
    mem_compl.mp (zy.subset (eq.subset (mem_cut.mpr lt))) hy
  exact Nat.lt_of_lt_of_le before (Nat.le_of_not_gt after)

end Kern
