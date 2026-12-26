/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import SevenColors.Zeilen

/-! Dimension 14 with overlap four: a certificate with an additional charge. -/

open Finset
namespace Kern

/-- Seven-sets that pairwise share at least six points: at most eight. -/
theorem siebener (F : Finset (Finset (Fin 14))) (size : ∀ x ∈ F, x.card = 7)
    (nah : ∀ x ∈ F, ∀ y ∈ F, 6 ≤ (x ∩ y).card) : F.card ≤ 8 := by
  by_cases one : F.card ≤ 1
  · omega
  obtain ⟨x, hx, y, hy, ne⟩ := one_lt_card.mp (not_le.mp one)
  have sx := size x hx
  have sy := size y hy
  have T6 : (x ∩ y).card = 6 := by
    refine le_antisymm (Nat.le_of_lt_succ ?_) (nah x hx y hy)
    by_contra ge
    have e1 := eq_of_subset_of_card_le (inter_subset_left : x ∩ y ⊆ x) (by omega)
    have e2 := eq_of_subset_of_card_le (inter_subset_right : x ∩ y ⊆ y) (by omega)
    exact ne (e1.symm.trans e2)
  have U8 : (x ∪ y).card = 8 := by have := card_union_add_card_inter x y; omega
  -- A member missing the point p of the core contains all other points of x and y.
  have miss (z) (hz : z ∈ F) (p) (px : p ∈ x ∩ y) (pz : p ∉ z) : (x ∪ y).erase p = z := by
    have full (v) (hv : v ∈ F) (pv : p ∈ v) : v.erase p ⊆ z := by
      have sub : z ∩ v ⊆ v.erase p := fun a ha =>
        mem_erase.mpr ⟨fun e => pz (e ▸ (mem_inter.mp ha).1), (mem_inter.mp ha).2⟩
      have := eq_of_subset_of_card_le sub (by
        rw [card_erase_of_mem pv, size v hv]; exact nah z hz v hv)
      rw [← this]; exact inter_subset_left
    refine eq_of_subset_of_card_le (fun a ha => ?_) (by
      rw [size z hz, card_erase_of_mem (mem_union_left _ (mem_inter.mp px).1), U8])
    obtain ⟨ap, au⟩ := mem_erase.mp ha
    rcases mem_union.mp au with m | m
    · exact full x hx (mem_inter.mp px).1 (mem_erase.mpr ⟨ap, m⟩)
    · exact full y hy (mem_inter.mp px).2 (mem_erase.mpr ⟨ap, m⟩)
  by_cases core : ∀ z ∈ F, x ∩ y ⊆ z
  · have sub : F ⊆ ((x ∩ y)ᶜ).image fun a => insert a (x ∩ y) := by
      intro z hz
      have : (z \ (x ∩ y)).card = 1 := by
        rw [card_sdiff_of_subset (core z hz), size z hz, T6]
      obtain ⟨a, ha⟩ := card_eq_one.mp this
      have am : a ∈ z \ (x ∩ y) := by rw [ha]; exact mem_singleton_self a
      refine mem_image.mpr ⟨a, mem_compl.mpr (mem_sdiff.mp am).2, ?_⟩
      have := sdiff_union_of_subset (core z hz)
      rw [ha] at this
      rw [insert_eq, this]
    refine (card_le_card sub).trans (card_image_le.trans ?_)
    rw [card_compl, Fintype.card_fin, T6]
  · push Not at core
    obtain ⟨z, hz, nz⟩ := core
    obtain ⟨p, pT, pz⟩ := not_subset.mp nz
    have ez := miss z hz p pT pz
    have sub : F ⊆ powersetCard 7 (x ∪ y) := by
      intro v hv
      refine mem_powersetCard.mpr ⟨?_, size v hv⟩
      by_cases Tv : x ∩ y ⊆ v
      · by_contra out
        obtain ⟨q, qv, qU⟩ := not_subset.mp out
        -- v consists of the core and q, so it meets z in at most five points.
        have qT : q ∉ x ∩ y := fun m => qU (mem_union_left _ (mem_inter.mp m).1)
        have ev : insert q (x ∩ y) = v := eq_of_subset_of_card_le (insert_subset qv Tv) (by
          rw [size v hv, card_insert_of_notMem qT, T6])
        have : z ∩ v ⊆ (x ∩ y).erase p := by
          intro a ha
          obtain ⟨az, av⟩ := mem_inter.mp ha
          rw [← ez] at az
          obtain ⟨ap, aU⟩ := mem_erase.mp az
          rw [← ev] at av
          rcases mem_insert.mp av with rfl | aT
          · exact (qU aU).elim
          · exact mem_erase.mpr ⟨ap, aT⟩
        have c1 := card_le_card this
        rw [card_erase_of_mem pT, T6] at c1
        have := nah z hz v hv
        omega
      · obtain ⟨r, rT, rv⟩ := not_subset.mp Tv
        rw [← miss v hv r rT rv]
        exact erase_subset _ _
    refine (card_le_card sub).trans ?_
    rw [card_powersetCard, U8]
    decide

/-- More than five sets of one colour on one rank contain a `Sechs`. -/
theorem sechs_auf_rang {d k r : ℕ} {c : Finset (Fin d) → Fin k} {t : Fin k}
    {Q : Finset (Fin d) → Prop} (Z : Finset (Finset (Fin d)))
    (hZ : ∀ x ∈ Z, x.card = r ∧ c x = t ∧ Q x) (big : 6 ≤ Z.card) : Sechs c t Q := by
  obtain ⟨F, sub, six⟩ := exists_subset_card_eq big
  exact ⟨F, six, fun x hx => (hZ x (sub hx)).2, fun x hx y hy ne s =>
    ne (eq_of_subset_of_card_le s (by rw [(hZ x (sub hx)).1, (hZ y (sub hy)).1]))⟩

/-- The hits of the only exclusive lower anchor have size at most seven; at most eight
of them have size seven. -/
theorem einziger {k : ℕ} {c : Finset (Fin 14) → Fin k} {P L H : Finset (Fin k)}
    (h : System c P L H) (guard : ∀ x, Offen x → x.card ≤ 2 → c x ∈ L)
    (cs : (L ∩ H).card = 4) {t : Fin k} (only : ∀ s ∈ L, s ∉ H → s = t) (tL : t ∈ L) :
    (∀ x, Offen x → c x = t → x.card ≤ 7) ∧
    ((treffer c t).filter (fun x => x.card = 7)).card ≤ 8 := by
  let G := (powersetCard 2 (univ : Finset (Fin 14))).filter fun q => c q ∈ L ∩ H
  have pair {q : Finset (Fin 14)} (e : q.card = 2) : Offen q := offen_iff.mpr (by omega)
  have G20 : G.card ≤ 20 := by
    have := card_le_mul_card_image_of_maps_to (s := G) (t := L ∩ H) (f := c)
      (fun q hq => (mem_filter.mp hq).2) 5 (fun s hs => by
        by_contra! big
        refine h.beide s (mem_inter.mp hs).1 (mem_inter.mp hs).2
          (sechs_auf_rang (r := 2) (G.filter fun q => c q = s) (fun x hx => ?_) big)
        obtain ⟨a, b⟩ := mem_filter.mp hx
        have := (mem_powersetCard.mp (mem_filter.mp a).1).2
        exact ⟨this, b, pair this⟩)
    omega
  -- Inside a hit all but five pairs are common.
  have viele (x) (ox : Offen x) (cx : c x = t) (three : 3 ≤ x.card) :
      x.card.choose 2 ≤ 5 + (G ∩ powersetCard 2 x).card := by
    have five : ((powersetCard 2 x).filter fun q => c q = t).card ≤ 5 := by
      by_contra! big
      refine h.unten x ox (by rwa [cx]) (sechs_auf_rang (r := 2)
        ((powersetCard 2 x).filter fun q => c q = t) (fun q hq => ?_) big)
      obtain ⟨a, b⟩ := mem_filter.mp hq
      obtain ⟨qx, e⟩ := mem_powersetCard.mp a
      exact ⟨e, by rw [b, cx], pair e, Finset.ssubset_iff_subset_ne.mpr
        ⟨qx, fun eq => by rw [eq] at e; omega⟩⟩
    rw [← card_powersetCard]
    refine (card_le_card fun q hq => ?_).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right five _))
    obtain ⟨qx, e⟩ := mem_powersetCard.mp hq
    by_cases m : c q = t
    · exact mem_union_left _ (mem_filter.mpr ⟨hq, m⟩)
    · refine mem_union_right _ (mem_inter.mpr ⟨mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨subset_univ _, e⟩, ?_⟩, hq⟩)
      have qL := guard q (pair e) e.le
      by_contra out
      exact m (only _ qL fun qH => out (mem_inter.mpr ⟨qL, qH⟩))
  constructor
  · intro x ox cx
    by_contra! big
    have a := viele x ox cx (by omega)
    have b := card_le_card (inter_subset_left : G ∩ powersetCard 2 x ⊆ G)
    have e : Nat.choose 8 2 ≤ x.card.choose 2 := Nat.choose_le_choose 2 big
    rw [show Nat.choose 8 2 = 28 by decide] at e
    omega
  · have inf (x) (hx : x ∈ (treffer c t).filter (fun x => x.card = 7)) :
        x.card = 7 ∧ 16 ≤ (G ∩ powersetCard 2 x).card := by
      obtain ⟨a, b⟩ := mem_filter.mp hx
      obtain ⟨ox, cx⟩ := mem_treffer.mp a
      have := viele x ox cx (by omega)
      rw [b, show Nat.choose 7 2 = 21 by decide] at this
      exact ⟨b, by omega⟩
    refine siebener _ (fun x hx => (inf x hx).1) fun x hx y hy => ?_
    by_contra! small
    have sub : (G ∩ powersetCard 2 x) ∩ (G ∩ powersetCard 2 y) ⊆ powersetCard 2 (x ∩ y) := by
      intro q hq
      simp only [mem_inter, mem_powersetCard] at hq
      exact mem_powersetCard.mpr ⟨subset_inter hq.1.2.1 hq.2.2.1, hq.1.2.2⟩
    have a := card_union_add_card_inter (G ∩ powersetCard 2 x) (G ∩ powersetCard 2 y)
    have b := card_le_card (union_subset (inter_subset_left : G ∩ powersetCard 2 x ⊆ G)
      (inter_subset_left : G ∩ powersetCard 2 y ⊆ G))
    have e := card_le_card sub
    rw [card_powersetCard] at e
    have f : (x ∩ y).card.choose 2 ≤ Nat.choose 5 2 := Nat.choose_le_choose 2 (by omega)
    rw [show Nat.choose 5 2 = 10 by decide] at f
    have := (inf x hx).2
    have := (inf y hy).2
    omega

def w5 : List ℕ := [0,4,2,1,2,2,10,2,2,1,2,4,0]

/-- Costs by role; both exclusive anchors end at rank six and pay 8 sets on rank seven. -/
def f5 (lo hi : Bool) : ℕ :=
  if lo = hi then rolle einheit 14 true true w5 lo hi
  else if lo then hoechst einheit (gew w5) [0] [1,2,3,4,5,6] + 234
  else hoechst einheit (gew w5) [8,9,10,11,12,13] [14] + 234

private theorem f5_gleich (a : Bool) : f5 a a = rolle einheit 14 true true w5 a a := by
  unfold f5; rw [ite_eq_left rfl]
private theorem f5_unten :
    f5 true false = hoechst einheit (gew w5) [0] [1,2,3,4,5,6] + 234 := by
  unfold f5; rw [ite_eq_right (by decide), ite_eq_left rfl]
private theorem f5_oben :
    f5 false true = hoechst einheit (gew w5) [8,9,10,11,12,13] [14] + 234 := by
  unfold f5; rw [ite_eq_right (by decide), ite_eq_right (by decide)]

theorem p5 : 1 * f5 true false + 1 * f5 false true + 4 * f5 true true + 1 * f5 false false <
    einheit * w5.sum := by decide +kernel

private theorem split {k : ℕ} (c : Finset (Fin 14) → Fin k) (t : Fin k) {A B : List ℕ} {lo hi : Bool}
    (few : ((treffer c t).filter (fun x => x.card = 7)).card ≤ 8)
    (sch : Schmal (treffer c t) lo hi)
    (l1 : lo = true → 0 ∈ A) (l2 : lo = false → ∀ x ∈ treffer c t, x.card ≠ 7 → x.card ∈ A)
    (h1 : hi = true → 14 ∈ B) (h2 : hi = false → ∀ x ∈ treffer c t, x.card ≠ 7 → x.card ∈ B) :
    einheit * masse (treffer c t) (gew w5) ≤
      (hoechst einheit (gew w5) A B + 234) * (univ : Finset (Equiv.Perm (Fin 14))).card := by
  have s2 : Schmal ((treffer c t).filter (fun x => x.card ≠ 7)) lo hi := by
    intro a b ab ha hb r ar rb
    refine (card_le_card fun x hx => ?_).trans (sch a b ab
      (ha.imp_left fun m => (mem_filter.mp m).1) (hb.imp_left fun m => (mem_filter.mp m).1) r ar rb)
    obtain ⟨m, n⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨m, (mem_filter.mp n).1⟩
  have a := masse_le einheit (gew w5) s2 l1
    (fun e x hx => l2 e x (mem_filter.mp hx).1 (mem_filter.mp hx).2) h1
    (fun e x hx => h2 e x (mem_filter.mp hx).1 (mem_filter.mp hx).2)
  have b := masse_einzeln (d := 14) einheit (gew w5) (q := 7) (v := 234) (by decide)
    (fun x hx => (mem_filter.mp hx).2) few (by decide +kernel)
  have e := masse_union_le ((treffer c t).filter fun x => x.card ≠ 7)
    ((treffer c t).filter fun x => x.card = 7) (gew w5)
  rw [union_comm, filter_union_filter_not_eq] at e
  rw [Nat.add_mul]
  refine (Nat.mul_le_mul_left _ e).trans ?_
  rw [Nat.mul_add]
  exact Nat.add_le_add a b

theorem zeile5 : Aus 7 14 5 5 4 := by
  intro k c P L H st cP cL cH cs
  have guards : Stufe 7 12 5 5 4 := ⟨fun _ => zeile2, fun _ => zeile1⟩
  have g1 : ∀ x, Offen x → x.card ≤ 2 → c x ∈ L :=
    st.schutz (d := 12) (by rw [cP, cL, cH, cs]; exact guards)
  have g2 : ∀ x, Offen x → 14 ≤ x.card + 2 → c x ∈ H :=
    st.schutz_oben (d := 12) (by rw [cP, cL, cH, cs]; exact guards)
  have unique {A B : Finset (Fin k)} (cA : A.card = 5) (cAB : (A ∩ B).card = 4) {t : Fin k}
      (tA : t ∈ A) (tB : t ∉ B) : ∀ s ∈ A, s ∉ B → s = t := by
    intro s sA sB
    have : (A \ B).card ≤ 1 := by
      have := card_inter_add_card_sdiff A B
      omega
    exact card_le_one.mp this s (mem_sdiff.mpr ⟨sA, sB⟩) t (mem_sdiff.mpr ⟨tA, tB⟩)
  have := bilanz einheit w5 (d := 14) (by decide) (fun x o _ => st.farben x o)
    (fun t => f5 (decide (t ∈ L)) (decide (t ∈ H))) (fun t _ => ?_)
  · rw [rollen_summe st.teilL st.teilH f5, cP, cL, cH, cs] at this
    exact absurd p5 (Nat.not_lt_of_le this)
  have sch := st.schmal t
  have normal := rolle_le st einheit w5 (g₁ := true) (g₂ := true) t
    (fun _ x o s e => e ▸ g1 x o s) (fun _ x o s e => e ▸ g2 x o s)
  by_cases tL : t ∈ L <;> by_cases tH : t ∈ H <;> simp only [tL, tH, decide_true, decide_false]
    at sch normal ⊢
  · rw [f5_gleich]; exact normal
  · rw [f5_unten]
    obtain ⟨a, b⟩ := einziger st g1 cs (unique cL cs tL tH) tL
    refine split c t (A := [0]) (B := [1,2,3,4,5,6]) b sch (by simp) (by simp) (by simp) ?_
    intro _ x hx n7
    obtain ⟨o, e⟩ := mem_treffer.mp hx
    have := a x o e
    have := o.card_pos
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  · rw [f5_oben]
    have dc : (H ∩ L).card = 4 := by rwa [inter_comm]
    obtain ⟨a, b⟩ := einziger st.spiegel (fun x o s => g2 xᶜ o.compl (by
      rw [card_compl, Fintype.card_fin]; omega)) dc (unique cH dc tH tL) tH
    refine split c t (A := [8,9,10,11,12,13]) (B := [14]) ?_ sch (by simp) ?_ (by simp) (by simp)
    · refine le_trans (card_le_card_of_injOn (fun x => xᶜ) ?_
        (fun _ _ _ _ e => compl_injective e)) b
      intro x hx
      obtain ⟨m, e⟩ := mem_filter.mp hx
      obtain ⟨o, cx⟩ := mem_treffer.mp m
      exact mem_filter.mpr ⟨mem_treffer.mpr ⟨o.compl, by simpa [dual] using cx⟩, by
        rw [card_compl, Fintype.card_fin, e]⟩
    · intro _ x hx n7
      obtain ⟨o, e⟩ := mem_treffer.mp hx
      have := a xᶜ o.compl (by simpa [dual] using e)
      rw [card_compl, Fintype.card_fin] at this
      have := o.card_lt
      simp only [List.mem_cons, List.not_mem_nil]
      omega
  · rw [f5_gleich]; exact normal

end Kern
