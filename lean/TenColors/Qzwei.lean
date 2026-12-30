/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.Qfaelle

open Finset
namespace Kern
namespace Q

variable {d n k r : ℕ} {c : Finset (Fin d) → Fin k} {P L H : Finset (Fin k)}

/-- At j = r+4 only smaller indices are needed. -/
structure Fall (r : ℕ) (c : Finset (Fin d) → Fin k) (P L H : Finset (Fin k)) : Prop where
  st : System c P L H
  dim : d = 4*r+10
  gross : 5 ≤ r
  cp : P.card = r+4
  cl : L.card = 3
  ch : H.card = 3
  prev : ∀ s, Aus (r+3) (4*r+6) 3 3 s
  two : ∀ s, Aus (r+2) (4*r+4) 3 2 s
  one : Anker (r+1) 3 (4*r+1)
  diag : Voll (r-1) (4*(r-1))

theorem Fall.flip (h : Fall r c P L H) : Fall r (dual c) P H L :=
  ⟨h.st.spiegel, h.dim, h.gross, h.cp, h.ch, h.cl, h.prev, h.two, h.one, h.diag⟩

theorem Fall.op (h : Fall r c P L H) {X : Finset (Fin d)} (a : 0 < X.card) (b : X.card ≤ 9) :
    Offen X := offen_iff.mpr ⟨a, by have := h.dim; omega⟩

private theorem liftSix {f : Finset (Fin n) → Finset (Fin d)}
    (ord : ∀ x y, f x ⊆ f y ↔ x ⊆ y)
    {D : Finset (Fin n) → Prop} {E : Finset (Fin d) → Prop} {a : Fin k}
    (six : Sechs (c ∘ f) a D) (sub : ∀ z, D z → E (f z)) : Sechs c a E := by
  obtain ⟨F, cf, good, anti⟩ := six
  have inj : Function.Injective f := fun x y e =>
    Subset.antisymm ((ord _ _).mp e.subset) ((ord _ _).mp e.symm.subset)
  refine ⟨F.image f, by rw [card_image_of_injective _ inj, cf], ?_, ?_⟩
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
    exact ⟨(good z hz).1, sub z (good z hz).2⟩
  · intro x hx y hy ne le
    obtain ⟨a, ha, rfl⟩ := mem_image.mp (mem_coe.mp hx)
    obtain ⟨b, hb, rfl⟩ := mem_image.mp (mem_coe.mp hy)
    exact anti ha hb (fun e => ne (congrArg f e)) ((ord _ _).mp le)

/-- Transfer through any induced open copy strictly above a fresh hit. -/
private theorem Fall.replace (h : Fall r c P L H) {a : Fin k} (al : a ∈ L) (ah : a ∉ H)
    {X : Finset (Fin d)} (ox : Offen X) (fresh : c X ∉ L)
    (f : Finset (Fin (4*r+6)) → Finset (Fin d)) (ord : ∀ x y, f x ⊆ f y ↔ x ⊆ y)
    (good : ∀ z, Offen z → Offen (f z) ∧ X ⊂ f z ∧ c (f z) ≠ a) : False := by
  have strict {x y} (s : x ⊂ y) : f x ⊂ f y := by
    simpa only [ssubset_iff_subset_not_subset, ord] using s
  have la {t} (ht : t ∈ insert (c X) (L.erase a)) : t = c X ∨ t ∈ L :=
    (mem_insert.mp ht).imp_right mem_of_mem_erase
  refine h.prev _ k (c ∘ f) (P.erase a) (insert (c X) (L.erase a)) H ?_
    (by rw [card_erase_of_mem (h.st.teilL al), h.cp]; rfl)
    (by rw [card_insert_of_notMem (fun m => fresh (mem_of_mem_erase m)),
      card_erase_add_one al, h.cl]) h.ch rfl
  refine {
    teilL := insert_subset (mem_erase.mpr ⟨fun e => fresh (e ▸ al), h.st.farben X ox⟩)
      (erase_subset_erase a h.st.teilL)
    teilH := fun t ht => mem_erase.mpr ⟨fun e => ah (e ▸ ht), h.st.teilH ht⟩
    farben := fun z oz => mem_erase.mpr ⟨(good z oz).2.2, h.st.farben _ (good z oz).1⟩
    frei := fun x y ax ay e s => h.st.frei _ _ (good x ax).1 (good y ay).1 e
      (liftSix ord s fun z hz => ⟨(good z hz.1).1, strict hz.2.1, strict hz.2.2⟩)
    oben := fun x ax m s => h.st.oben _ (good x ax).1 m
      (liftSix ord s fun z hz => ⟨(good z hz.1).1, strict hz.2⟩)
    unten := ?_
    beide := ?_ }
  · intro y ay m s
    rcases la m with e | old
    · refine h.st.frei X _ ox (good y ay).1 e.symm ?_
      rw [← e]
      exact liftSix ord s fun z hz => ⟨(good z hz.1).1, (good z hz.1).2.1, strict hz.2⟩
    · exact h.st.unten _ (good y ay).1 old
        (liftSix ord s fun z hz => ⟨(good z hz.1).1, strict hz.2⟩)
  · intro t l u s
    rcases la l with rfl | old
    · exact h.st.oben X ox u (liftSix ord s fun z hz => ⟨(good z hz).1, (good z hz).2.1⟩)
    · exact h.st.beide _ old u (liftSix ord s fun z hz => (good z hz).1)

theorem Fall.five (h : Fall r c P L H) {a : Fin k} (al : a ∈ L) (ah : a ∉ H)
    {W X : Finset (Fin d)} (cw : W.card = 4) (xw : X ⊆ W) (cx : X.card = 2)
    (five : ∀ Q ⊆ W, Q.card = 2 → Q ≠ X → c Q = a) : c X ∈ L := by
  classical
  by_contra fresh
  obtain ⟨e, out, top, _⟩ := koordinaten (n := 4*r+6) (subset_univ W)
    (by rw [card_univ, Fintype.card_fin]; have := h.dim; omega)
  let hit (z : Finset (Fin (4*r+6))) := ∃ Y, Offen Y ∧ W ∪ z.map e ⊆ Y ∧ c Y = a
  let base z := if hit z then X else W
  let f (z : Finset (Fin (4*r+6))) := base z ∪ z.map e
  have xb (z) : X ⊆ base z := by unfold base; split <;> first | exact xw | exact Subset.refl _
  have bw (z) : base z ⊆ W := by unfold base; split <;> first | exact xw | exact Subset.refl _
  have fw (z) : f z ⊆ W ∪ z.map e := union_subset_union (bw z) (Subset.refl _)
  have no (z : Finset (Fin (4*r+6))) {i} (iw : i ∈ W) : i ∉ z.map e := by
    intro m
    obtain ⟨j, _, rfl⟩ := mem_map.mp m
    exact out j iw
  have ord (x y) : f x ⊆ f y ↔ x ⊆ y := by
    constructor
    · intro sub i hi
      rcases mem_union.mp (fw y (sub (mem_union_right _ (mem_map_of_mem e hi)))) with m | m
      · exact (out i m).elim
      · exact (mem_map' e).mp m
    · intro le
      refine union_subset_union ?_ (map_subset_map.mpr le)
      by_cases hy : hit y
      · obtain ⟨Y, o, sy, cy⟩ := hy
        have hx : hit x := ⟨Y, o, ((hebung_sub out).mpr le).trans sy, cy⟩
        simpa only [base, ite_eq_left hx] using xb y
      · simpa only [base, ite_eq_right hy] using bw x
  refine h.replace al ah (h.op (by omega) (by omega)) fresh f ord ?_
  intro z oz
  obtain ⟨j, jz⟩ := ne_empty_iff_nonempty.mp oz.1
  have jf : e j ∈ f z := mem_union_right _ (mem_map_of_mem e jz)
  have xf : X ⊂ f z := ⟨(xb z).trans subset_union_left, fun s => out j (xw (s jf))⟩
  have ofz : Offen (f z) := by
    refine ⟨fun eq => by rw [eq] at jf; exact notMem_empty _ jf, fun eq => oz.2 ?_⟩
    exact Subset.antisymm (subset_univ _) ((hebung_sub out).mp (by rw [top, ← eq]; exact fw z))
  refine ⟨ofz, xf, fun ca => ?_⟩
  have hz : hit z := by
    by_contra hn
    exact hn ⟨f z, ofz, by simp [f, base, hn], ca⟩
  have tr {Q} (qw : Q ⊆ W) (qf : Q ⊆ f z) : Q ⊆ X := by
    intro i hi
    have := qf hi
    simp only [f, base, ite_eq_left hz, mem_union] at this
    exact this.resolve_right (no z (qw hi))
  obtain ⟨Y, oy, sub, cy⟩ := hz
  let F := (W.powersetCard 2).erase X
  have info {Q} (m : Q ∈ F) : Q ⊆ W ∧ Q.card = 2 ∧ Q ≠ X := by
    obtain ⟨ne, mem⟩ := mem_erase.mp m
    exact ⟨(mem_powersetCard.mp mem).1, (mem_powersetCard.mp mem).2, ne⟩
  have nf {Q} (m : Q ∈ F) : ¬ f z ⊆ Q := fun s => out j ((info m).1 (s jf))
  have card : F.card + 1 = 6 := by
    rw [card_erase_add_one (mem_powersetCard.mpr ⟨xw, cx⟩), card_powersetCard, cw]; rfl
  refine h.st.unten Y oy (cy ▸ al) ?_
  rw [cy]
  refine ⟨insert (f z) F, by rw [card_insert_of_notMem (fun m => nf m (Subset.refl _)), card],
    ?_, ?_⟩
  · intro Q m
    rcases mem_insert.mp m with rfl | m
    · refine ⟨ca, ofz, (fw z).trans sub, fun s => ?_⟩
      have := card_le_card (tr (Subset.refl W) ((subset_union_left.trans sub).trans s))
      omega
    · obtain ⟨qw, cq, ne⟩ := info m
      exact ⟨five Q qw cq ne, h.op (by omega) (by omega),
        (echt qw (by omega)).trans_subset (subset_union_left.trans sub)⟩
  · intro A ma B mb ne le
    rcases mem_insert.mp (mem_coe.mp ma) with rfl | ma
    · exact nf (mem_of_mem_insert_of_ne (mem_coe.mp mb) ne.symm) le
    rcases mem_insert.mp (mem_coe.mp mb) with rfl | mb
    · exact (info ma).2.2 (eq_of_subset_of_card_le (tr (info ma).1 le) (by rw [cx, (info ma).2.1]))
    · exact ne (eq_of_subset_of_card_le le (by rw [(info ma).2.1, (info mb).2.1]))

/-- Blocking one colour at four points forces an old colour distinct from it. -/
theorem Fall.four (h : Fall r c P L H) {a : Fin k} (al : a ∈ L)
    {W : Finset (Fin d)} (cw : W.card = 4) (mono : ∀ X ⊆ W, X.card = 2 → c X = a) :
    c W ∈ L ∧ c W ≠ a := by
  obtain ⟨_, ne, _, _, _, sys⟩ := h.st.sperren (n := 4*r+6) (B := {a})
    (singleton_subset_iff.mpr al) (X := W) (h.op (by omega) (by omega))
    (by have := h.dim; omega) (by
      intro t ht
      rw [mem_singleton.mp ht]
      refine sechs_ebene (r := 2) (F := W.powersetCard 2)
        (by rw [card_powersetCard, cw]; exact le_rfl) ?_ (fun _ m => (mem_powersetCard.mp m).2)
      intro x m
      obtain ⟨xw, cx⟩ := mem_powersetCard.mp m
      exact ⟨mono x xw cx, h.op (by omega) (by omega), echt xw (by omega)⟩)
  refine ⟨?_, fun e => ne (mem_singleton.mpr e)⟩
  by_contra fresh
  exact h.prev _ k _ _ _ _ sys
    (by rw [card_sdiff_of_subset (singleton_subset_iff.mpr (h.st.teilL al)), h.cp, card_singleton]; rfl)
    (by rw [card_insert_of_notMem (fun m => fresh (mem_sdiff.mp m).1),
      card_sdiff_of_subset (singleton_subset_iff.mpr al), h.cl, card_singleton]) h.ch rfl

/-- A and B are the two exclusive anchors. -/
structure Side (L : Finset (Fin k)) (t : Fin k) (a : Bool → Fin k) : Prop where
  inj : Function.Injective a
  exacts : ∀ u, u ∈ L.erase t ↔ ∃ b, a b = u

variable {t : Fin k} {a : Bool → Fin k}

theorem sides (cl : L.card = 3) (tl : t ∈ L) : ∃ a, Side L t a := by
  obtain ⟨b, u, ne, eq⟩ := card_eq_two.mp (show (L.erase t).card = 2 by
    rw [card_erase_of_mem tl, cl])
  refine ⟨fun i => if i then u else b, ?_, ?_⟩
  · intro i j e
    cases i <;> cases j <;> simp_all
  · intro z
    simp [eq, Bool.exists_bool, eq_comm]

theorem Side.mem (s : Side L t a) (b) : a b ∈ L := mem_of_mem_erase ((s.exacts _).mpr ⟨b, rfl⟩)

theorem Side.not_other (s : Side L t a) (one : L ∩ H = {t}) (b) : a b ∉ H := fun m =>
  (mem_erase.mp ((s.exacts _).mpr ⟨b, rfl⟩)).1
    (mem_singleton.mp (one ▸ mem_inter.mpr ⟨s.mem b, m⟩))

abbrev Paint (n : ℕ) := Finset (Fin n) → Option Bool

def paint (c : Finset (Fin d) → Fin k) (a : Bool → Fin k) (e : Fin n ↪ Fin d) : Paint n :=
  fun X => if c (X.map e) = a false then some false else
    if c (X.map e) = a true then some true else none

variable {e : Fin n ↪ Fin d}

theorem Side.paint_iff (s : Side L t a) {X : Finset (Fin n)} {b : Bool} :
    paint c a e X = some b ↔ c (X.map e) = a b := by
  have ne : a false ≠ a true := s.inj.ne (by decide)
  cases b <;> unfold paint <;> split <;> simp_all

theorem Side.fresh (s : Side L t a) {X : Finset (Fin n)} (clean : c (X.map e) ≠ t) :
    paint c a e X = none ↔ c (X.map e) ∉ L := by
  constructor
  · intro m old
    obtain ⟨b, eq⟩ := (s.exacts _).mp (mem_erase.mpr ⟨clean, old⟩)
    cases (m.symm.trans (s.paint_iff.mpr eq.symm))
  · intro m
    cases eq : paint c a e X with
    | none => rfl
    | some b => exact (m ((s.paint_iff.mp eq).symm ▸ s.mem b)).elim

def Witness (g : Paint n) (b : Bool) (X : Finset (Fin n)) : Prop :=
  (X.card = 2 ∧ g X = some b) ∨
    (X.card = 4 ∧ ∀ Y ⊆ X, Y.card = 2 → g Y = some (!b))

def Block (g : Paint n) (W : Finset (Fin n)) : Prop :=
  ∀ b : Bool, ∃ F : Finset (Finset (Fin n)), F.card = 6 ∧ ∀ X ∈ F, X ⊆ W ∧ Witness g b X

def Clean (c : Finset (Fin d) → Fin k) (t : Fin k) (e : Fin n ↪ Fin d)
    (W : Finset (Fin n)) : Prop := ∀ X ⊆ W, Stelle X → c (X.map e) ≠ t

theorem pair_map {X : Finset (Fin n)} {Y : Finset (Fin d)} (sub : Y ⊆ X.map e)
    (cy : Y.card = 2) : ∃ Z ⊆ X, Z.card = 2 ∧ Z.map e = Y := by
  have m := mem_powersetCard.mpr ⟨sub, cy⟩
  rw [powersetCard_map] at m
  obtain ⟨Z, hz, eq⟩ := mem_map.mp m
  exact ⟨Z, (mem_powersetCard.mp hz).1, (mem_powersetCard.mp hz).2, eq⟩

theorem Witness.anti {g : Paint n} {b : Bool} {X Y : Finset (Fin n)}
    (x : Witness g b X) (y : Witness g b Y) (le : X ⊆ Y) : X = Y := by
  have := card_le_card le
  rcases x with ⟨cx, hx⟩ | ⟨cx, hx⟩ <;> rcases y with ⟨cy, hy⟩ | ⟨cy, hy⟩
  · exact eq_of_subset_of_card_le le (by omega)
  · have eq := Option.some.inj (hx.symm.trans (hy X le cx))
    cases b <;> contradiction
  · omega
  · exact eq_of_subset_of_card_le le (by omega)

theorem Fall.blocked (h : Fall r c P L H) (s : Side L t a) {W : Finset (Fin n)}
    (cw : 6 ≤ W.card) (clean : Clean c t e W) (block : Block (paint c a e) W)
    (u : Fin k) (hu : u ∈ L.erase t) :
    Sechs c u fun y => Offen y ∧ y ⊂ W.map e := by
  obtain ⟨b, rfl⟩ := (s.exacts u).mp hu
  obtain ⟨F, cf, good⟩ := block b
  refine ⟨F.image (·.map e), by rw [card_image_of_injective _ (map_injective e), cf], ?_, ?_⟩
  · intro Y hy
    obtain ⟨X, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨xw, w⟩ := good X hx
    have sz : X.card = 2 ∨ X.card = 4 := w.imp And.left And.left
    refine ⟨?_, h.op (by rw [card_map]; omega) (by rw [card_map]; omega),
      map_ssubset_map.mpr (echt xw (by omega))⟩
    rcases w with ⟨_, m⟩ | ⟨cx, all⟩
    · exact s.paint_iff.mp m
    obtain ⟨old, ne⟩ := h.four (s.mem (!b)) (W := X.map e) (by rw [card_map, cx]) (by
      intro Q qx cq
      obtain ⟨Z, zx, cz, rfl⟩ := pair_map qx cq
      exact s.paint_iff.mp (all Z zx cz))
    obtain ⟨i, eq⟩ := (s.exacts _).mp (mem_erase.mpr ⟨clean _ xw (.inr (.inl cx)), old⟩)
    have ib : i = b := by
      by_contra bad
      have : i = !b := by cases i <;> cases b <;> simp_all
      exact ne (eq.symm.trans (congrArg a this))
    exact eq.symm.trans (congrArg a ib)
  · intro X hx Y hy ne sub
    obtain ⟨U, hu, rfl⟩ := mem_image.mp (mem_coe.mp hx)
    obtain ⟨V, hv, rfl⟩ := mem_image.mp (mem_coe.mp hy)
    exact ne (congrArg (·.map e) ((good U hu).2.anti (good V hv).2 (map_subset_map.mp sub)))

def Rules (g : Paint n) (W : Finset (Fin n)) : Prop :=
  (W.card = 4 → ∀ X ⊆ W, X.card = 2 → g X = none → ∀ b : Bool,
    ¬ ∀ Y ⊆ W, Y.card = 2 → Y ≠ X → g Y = some b) ∧ (W.card = 6 → ¬ Block g W)

theorem Fall.rules (h : Fall r c P L H) (s : Side L t a) (one : L ∩ H = {t})
    {W : Finset (Fin n)} (clean : Clean c t e W) : Rules (paint c a e) W := by
  constructor
  · intro cw X xw cx new b five
    apply (s.fresh (clean _ xw (.inl cx))).mp new
    refine h.five (s.mem b) (s.not_other one b) (W := W.map e)
      (by rw [card_map, cw]) (map_subset_map.mpr xw) (by rw [card_map, cx]) ?_
    intro Y yw cy ne
    obtain ⟨Z, zw, cz, rfl⟩ := pair_map yw cy
    exact s.paint_iff.mp (five Z zw cz (fun eq => ne (by rw [eq])))
  · intro cw block
    have tl := (mem_inter.mp (show t ∈ L ∩ H by simp [one])).1
    have cb : (L.erase t).card = 2 := by rw [card_erase_of_mem tl, h.cl]
    have cm : (W.map e).card = 6 := by rw [card_map, cw]
    obtain ⟨_, ne, _, _, _, sys⟩ := h.st.sperren (n := 4*r+4) (erase_subset t L)
      (h.op (by omega) (by omega)) (by have := h.dim; omega) (h.blocked s cw.ge clean block)
    have fresh : c (W.map e) ∉ L := fun m =>
      ne (mem_erase.mpr ⟨clean W (Subset.refl _) (.inr (.inr cw)), m⟩)
    exact (h.two _).dual k _ _ _ _ sys
      (by rw [card_sdiff_of_subset ((erase_subset t L).trans h.st.teilL), h.cp, cb]; rfl)
      (by rw [card_insert_of_notMem (fun m => fresh (mem_sdiff.mp m).1),
        card_sdiff_of_subset (erase_subset t L), cb, h.cl]) h.ch rfl

def Stops (c : Finset (Fin d) → Fin k) (L : Finset (Fin k)) (t : Fin k)
    (X : Finset (Fin d)) : Prop :=
  ∀ u ∈ L.erase t, Sechs c u fun z => Offen z ∧ z ⊂ X

theorem away (h : System c P L H) {X Z : Finset (Fin d)} (stop : Stops c L t X)
    (xz : X ⊆ Z) (oz : Offen Z) (ne : c Z ≠ t) : c Z ∉ L := fun m =>
  h.gesperrt m (stop _ (mem_erase.mpr ⟨ne, m⟩)) oz xz rfl

theorem upper_away (h : System c P L H) {Y Z : Finset (Fin d)} (stop : Stops (dual c) H t Y)
    (zy : Z ⊆ Yᶜ) (oz : Offen Z) (ne : c Z ≠ t) : c Z ∉ H := by
  have sub := compl_subset_compl.mpr zy
  rw [compl_compl] at sub
  simpa only [dual, compl_compl] using
    away h.spiegel stop sub oz.compl (by simpa only [dual, compl_compl] using ne)

theorem Fall.pair_seven (h : Fall r c P L H) (one : L ∩ H = {t})
    {X Y : Finset (Fin d)} (cx : X.card = 2) (cy : Y.card = 7) (dis : Disjoint X Y)
    (fresh : c X ∉ L) (stop : Stops (dual c) H t Y) :
    ∃ Z, X ⊆ Z ∧ Z ⊆ Yᶜ ∧ c Z = t := by
  have xy : X ⊆ Yᶜ := fun _ hx => mem_compl.mpr (disjoint_left.mp dis hx)
  obtain ⟨e, out, top, _⟩ := koordinaten (n := 4*r+1) xy (by
    rw [card_compl, Fintype.card_fin]; have := h.dim; omega)
  have tl := (mem_inter.mp (show t ∈ L ∩ H by simp [one])).1
  by_contra miss
  have ok (Z) (xz : X ⊆ Z) (zy : Z ⊆ Yᶜ) : Offen Z ∧ c Z ∈ P \ H := by
    have oz : Offen Z := by
      have := card_le_card xz
      have := card_le_card zy
      rw [card_compl, Fintype.card_fin] at this
      exact offen_iff.mpr (by omega)
    exact ⟨oz, mem_sdiff.mpr ⟨h.st.farben Z oz, upper_away h.st stop zy oz
      (fun eq => miss ⟨Z, xz, zy, eq⟩)⟩⟩
  have base := ok X (Subset.refl _) xy
  have lp : L.erase t ⊆ P \ H := by
    intro u hu
    obtain ⟨ne, l⟩ := mem_erase.mp hu
    exact mem_sdiff.mpr ⟨h.st.teilL l, fun m => ne (mem_singleton.mp (one ▸ mem_inter.mpr ⟨l,m⟩))⟩
  refine h.one k _ (P \ H) (insert (c X) (L.erase t))
    (h.st.teilwuerfel out (insert_subset base.2 lp) (fun z _ => ok _ subset_union_left
      (((hebung_sub out).mpr (subset_univ z)).trans top.subset)) ?_) ?_ ?_
  · intro u hu
    rcases mem_insert.mp hu with rfl | m
    · exact .inr ⟨X, base.1, rfl, Subset.refl _⟩
    · exact .inl (mem_of_mem_erase m)
  · rw [card_sdiff_of_subset h.st.teilH, h.cp, h.ch]; rfl
  · rw [card_insert_of_notMem (fun m => fresh (mem_of_mem_erase m)), card_erase_add_one tl, h.cl]

/-- Two blocking seven-sets. The closed interval retains 4*(j-5) free points. -/
theorem Fall.seven_seven (h : Fall r c P L H) (one : L ∩ H = {t})
    {X Y : Finset (Fin d)} (cx : X.card = 7) (cy : Y.card = 7) (dis : Disjoint X Y)
    (lo : Stops c L t X) (hi : Stops (dual c) H t Y) :
    ∃ Z, X ⊆ Z ∧ Z ⊆ Yᶜ ∧ c Z = t := by
  have xy : X ⊆ Yᶜ := fun _ hx => mem_compl.mpr (disjoint_left.mp dis hx)
  have cy' : Yᶜ.card = d-7 := by rw [card_compl, Fintype.card_fin, cy]
  obtain ⟨e, out, top, _⟩ := koordinaten (n := 4*(r-1)) xy (by
    have := h.dim; have := h.gross; omega)
  by_contra miss
  have ok (z : Finset (Fin (4*(r-1)))) :
      Offen (X ∪ z.map e) ∧ c (X ∪ z.map e) ∈ P \ (L ∪ H) := by
    have zy := ((hebung_sub out).mpr (subset_univ z)).trans top.subset
    have oz : Offen (X ∪ z.map e) := by
      have := card_le_card zy
      rw [hebung_card out] at this
      exact offen_iff.mpr (by rw [hebung_card out]; omega)
    have ne : c (X ∪ z.map e) ≠ t := fun eq => miss ⟨_, subset_union_left, zy, eq⟩
    exact ⟨oz, mem_sdiff.mpr ⟨h.st.farben _ oz, fun m => (mem_union.mp m).elim
      (away h.st lo subset_union_left oz ne) (upper_away h.st hi zy oz ne)⟩⟩
  refine h.diag k (teil c X e) (P \ (L ∪ H)) ?_ ?_
  · exact {
      teilL := empty_subset _
      teilH := empty_subset _
      farben := fun z _ => (ok z).2
      frei := fun a b _ _ eq s => h.st.frei _ _ (ok a).1 (ok b).1 eq (s.heben out fun z hz =>
        ⟨(ok z).1, (hebung_ssub out).mpr hz.2.1, (hebung_ssub out).mpr hz.2.2⟩)
      unten := fun _ _ x => by simp at x
      oben := fun _ _ x => by simp at x
      beide := fun _ x => by simp at x }
  · rw [card_sdiff_of_subset (union_subset h.st.teilL h.st.teilH), h.cp, card_union,
      one, card_singleton, h.cl, h.ch]
    omega

abbrev Orders (n : ℕ) := Fin 5 → Fin n → Fin n → Prop

structure Total (o : Orders n) : Prop where
  irr : ∀ i x, ¬ o i x x
  tr : ∀ i x y z, o i x y → o i y z → o i x z
  cmp : ∀ i x y, x ≠ y → o i x y ∨ o i y x

def Before (o : Orders n) (X Y : Finset (Fin n)) : Prop :=
  ∃ i, ∀ x ∈ X, ∀ y ∈ Y, o i x y

def First (o : Orders n) (X : Finset (Fin n)) : Prop := Before o X Xᶜ

def rev (o : Orders n) : Orders n := fun i x y => o i y x

def pull (p : Fin 5 → Equiv.Perm (Fin d)) (e : Fin n ↪ Fin d) : Orders n :=
  fun i x y => p i (e x) < p i (e y)

theorem pull_total (p : Fin 5 → Equiv.Perm (Fin d)) (e : Fin n ↪ Fin d) :
    Total (pull p e) :=
  ⟨fun _ _ => lt_irrefl _, fun _ _ _ _ => lt_trans, fun i _ _ ne =>
    lt_or_gt_of_ne ((p i).injective.ne (e.injective.ne ne))⟩

def Covers (p : Fin 5 → Equiv.Perm (Fin d)) (c : Finset (Fin d) → Fin k) (t : Fin k) :=
  ∀ Z, Offen Z → c Z = t → ∃ i, cut (p i) Z.card = Z

variable {p : Fin 5 → Equiv.Perm (Fin d)}

theorem Covers.before (hp : Covers p c t) {X Y Z : Finset (Fin d)}
    (xz : X ⊆ Z) (zy : Z ⊆ Yᶜ) (oz : Offen Z) (eq : c Z = t) :
    ∃ i, ∀ x ∈ X, ∀ y ∈ Y, p i x < p i y := by
  obtain ⟨i, he⟩ := hp Z oz eq
  refine ⟨i, fun x hx y hy => ?_⟩
  have a := mem_cut.mp (he.symm.subset (xz hx))
  have b : ¬ (p i y).val < Z.card := fun lt =>
    mem_compl.mp (zy (he.subset (mem_cut.mpr lt))) hy
  exact Nat.lt_of_lt_of_le a (Nat.le_of_not_gt b)

theorem Fall.between (h : Fall r c P L H) (tl : t ∈ L) (th : t ∈ H)
    {X Y : Finset (Fin d)} (cx : X.card = 2) (cy : Y.card = 2)
    (nx : c X ∉ L) (ny : dual c Y ∉ H) (dis : Disjoint X Y) :
    ∃ Z, X ⊆ Z ∧ Z ⊆ Yᶜ ∧ c Z = t := by
  have dim := h.dim
  subst d
  obtain ⟨Z, xz, zy, eq⟩ := h.st.q_treffer (d := 4*r+6) (p := r+3) h.cp
    (by rw [h.cl, h.ch]; exact h.prev) tl th cx cy nx ny dis
  exact ⟨Z, xz.subset, zy.subset, eq⟩

def Test (c : Finset (Fin d) → Fin k) (L : Finset (Fin k)) (t : Fin k)
    (X : Finset (Fin d)) : Prop :=
  (X.card = 2 ∧ c X ∉ L) ∨ (X.card = 7 ∧ Stops c L t X)

/-- One family of five orders separates all four combinations, including
two disjoint blocking seven-sets. -/
theorem Fall.sep (h : Fall r c P L H) (one : L ∩ H = {t}) (hp : Covers p c t)
    {X Y : Finset (Fin d)} (lo : Test c L t X) (hi : Test (dual c) H t Y)
    (dis : Disjoint X Y) : ∃ i, ∀ x ∈ X, ∀ y ∈ Y, p i x < p i y := by
  have tl := mem_inter.mp (show t ∈ L ∩ H by simp [one])
  have xp : 0 < X.card := by rcases lo with ⟨u,_⟩ | ⟨u,_⟩ <;> omega
  have yp : 0 < Y.card := by rcases hi with ⟨u,_⟩ | ⟨u,_⟩ <;> omega
  have meet : ∃ Z, X ⊆ Z ∧ Z ⊆ Yᶜ ∧ c Z = t := by
    rcases lo with ⟨cx, nx⟩ | ⟨cx, nx⟩ <;> rcases hi with ⟨cy, ny⟩ | ⟨cy, ny⟩
    · exact h.between tl.1 tl.2 cx cy nx ny dis
    · exact h.pair_seven one cx cy dis nx ny
    · obtain ⟨Z, yz, zx, eq⟩ := h.flip.pair_seven (by rwa [inter_comm]) cy cx dis.symm ny
        (by rwa [dual_dual])
      exact ⟨Zᶜ, by simpa using compl_subset_compl.mpr zx, compl_subset_compl.mpr yz, eq⟩
    · exact h.seven_seven one cx cy dis nx ny
  obtain ⟨Z, xz, zy, eq⟩ := meet
  refine hp.before xz zy (offen_iff.mpr ?_) eq
  have := card_le_card xz
  have := card_le_card zy
  rw [card_compl, Fintype.card_fin] at this
  omega

theorem Covers.first (hp : Covers p c t) {X : Finset (Fin n)}
    (ox : Offen (X.map e)) (eq : c (X.map e) = t) : First (pull p e) X := by
  obtain ⟨i, hi⟩ := hp.before (Subset.refl _) (Y := (X.map e)ᶜ) (by rw [compl_compl]) ox eq
  exact ⟨i, fun x hx y hy => hi _ (mem_map_of_mem e hx) _
    (mem_compl.mpr fun m => mem_compl.mp hy ((mem_map' e).mp m))⟩

theorem Covers.last (hp : Covers p c t) {X : Finset (Fin n)}
    (ox : Offen (X.map e)) (eq : dual c (X.map e) = t) : First (rev (pull p e)) X := by
  obtain ⟨i, hi⟩ := hp.before (Subset.refl _) (Y := X.map e) (Subset.refl _) ox.compl eq
  exact ⟨i, fun x hx y hy => hi _
    (mem_compl.mpr fun m => mem_compl.mp hy ((mem_map' e).mp m)) _ (mem_map_of_mem e hx)⟩

/-- Pick n points and keep the original coordinates by an embedding. -/
theorem select {V : Finset (Fin d)} (sz : n ≤ V.card) :
    ∃ e : Fin n ↪ Fin d, ∀ X : Finset (Fin n), X.map e ⊆ V := by
  obtain ⟨W, sub, cw⟩ := exists_subset_card_eq sz
  let e : Fin n ↪ Fin d :=
    (equivFinOfCardEq cw).symm.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨e, fun X i hi => ?_⟩
  obtain ⟨j, _, rfl⟩ := mem_map.mp hi
  exact sub ((equivFinOfCardEq cw).symm j).property

theorem clear_set (st : System c P L H) (tl : t ∈ L) (th : t ∈ H) (V : Finset (Fin d))
    (size : 5 + n ≤ V.card) :
    ∃ S ⊆ V, S.card = n ∧ ∀ X ⊆ S, Offen X → c X ≠ t := by
  obtain ⟨S, sub, cs, clean⟩ := (st.weniger (singleton_subset_iff.mpr tl)
    (singleton_subset_iff.mpr th)).vorrat V (m := n) (by simpa using size)
  exact ⟨S, sub, cs, fun X xs ox eq => clean X xs ox (by simp [eq])⟩

theorem Total.rev {o : Orders n} (tot : Total o) : Total (Q.rev o) :=
  ⟨tot.irr, fun i x y z xy yz => tot.tr i z y x yz xy, fun i x y ne => tot.cmp i y x ne.symm⟩

theorem Total.first_two {o : Orders n} (tot : Total o) {W : Finset (Fin n)}
    (sz : 2 ≤ W.card) (fst : First o W) : ∃ X ⊆ W, X.card = 2 ∧ First o X := by
  obtain ⟨i, hi⟩ := fst
  classical
  have least (U : Finset (Fin n)) (pos : U.Nonempty) :
      ∃ x ∈ U, ∀ y ∈ U, x ≠ y → o i x y := by
    obtain ⟨x, hx, lt⟩ := exists_min_image U (fun x => (U.filter fun y => o i y x).card) pos
    refine ⟨x, hx, fun y hy ne => (tot.cmp i x y ne).resolve_right (fun yx => ?_)⟩
    refine (not_lt_of_ge (lt y hy)) (card_lt_card ⟨?_, ?_⟩)
    · intro z hz
      obtain ⟨zu, zy⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨zu, tot.tr i z y x zy yx⟩
    · exact fun sub => tot.irr i y (mem_filter.mp (sub (mem_filter.mpr ⟨hy, yx⟩))).2
  obtain ⟨x, hx, mx⟩ := least W (card_pos.mp (by omega))
  obtain ⟨y, hy, my⟩ := least (W.erase x) (card_pos.mp (by rw [card_erase_of_mem hx]; omega))
  obtain ⟨yx, yw⟩ := mem_erase.mp hy
  refine ⟨{x,y}, insert_subset hx (singleton_subset_iff.mpr yw), card_pair yx.symm, i,
    fun a ha b hb => ?_⟩
  have bx : b ≠ x := fun eq => mem_compl.mp hb (by simp [eq])
  have by' : b ≠ y := fun eq => mem_compl.mp hb (by simp [eq])
  rcases mem_insert.mp ha with rfl | ha
  · by_cases bw : b ∈ W
    · exact mx b bw bx.symm
    · exact hi _ hx _ (mem_compl.mpr bw)
  · rw [mem_singleton.mp ha]
    by_cases bw : b ∈ W
    · exact my b (mem_erase.mpr ⟨bx, bw⟩) by'.symm
    · exact hi _ yw _ (mem_compl.mpr bw)

abbrev Edges (n : ℕ) := Finset (Fin n) → Prop

def Four (o : Orders n) (N : Edges n) : Prop :=
  (∀ X : Finset (Fin n), X.card = 2 → First o X → N X) ∧
  ∀ W : Finset (Fin n), W.card = 4 → (∃ X ⊆ W, X.card = 2 ∧ First o X) ∨
    ∀ X ⊆ W, X.card = 2 → ∃ Y ⊆ W, Y.card = 2 ∧ Y ≠ X ∧ N Y

structure Twenty (o : Orders 20) (N M : Edges 20) : Prop where
  tot : Total o
  lower : Four o N
  upper : Four (rev o) M
  sep : ∀ X Y : Finset (Fin 20), X.card = 2 → Y.card = 2 → N X → M Y → Disjoint X Y → Before o X Y

def plus (o : Orders n) (c : Finset (Fin d) → Fin k) (L : Finset (Fin k))
    (e : Fin n ↪ Fin d) : Edges n := fun X => c (X.map e) ∉ L ∨ First o X

theorem Fall.cover (h : Fall r c P L H) {u : Fin k} (tu : t ≠ u) (both : L ∩ H = {t,u})
    (clean : ∀ X : Finset (Fin n), Offen (X.map e) → c (X.map e) ≠ u)
    {o : Orders n} (tot : Total o)
    (head : ∀ X : Finset (Fin n), Offen (X.map e) → c (X.map e) = t → First o X) :
    Four o (plus o c L e) := by
  have one : (L \ H).card = 1 := by
    have := card_sdiff_add_card_inter L H
    rw [h.cl, both] at this
    rw [card_pair tu] at this; omega
  obtain ⟨a, ex⟩ := card_eq_one.mp one
  obtain ⟨al, ah⟩ := mem_sdiff.mp (show a ∈ L \ H by rw [ex]; simp)
  refine ⟨fun _ _ m => .inr m, fun W cw => ?_⟩
  by_cases init : ∃ X ⊆ W, X.card = 2 ∧ First o X
  · exact .inl init
  have color (X) (xw : X ⊆ W) (sz : X.card = 2 ∨ X.card = 4)
      (old : c (X.map e) ∈ L) : c (X.map e) = a := by
    have ox := h.op (X := X.map e) (by rw [card_map]; omega) (by rw [card_map]; omega)
    have notH : c (X.map e) ∉ H := by
      intro m
      have inside := mem_inter.mpr ⟨old,m⟩
      rw [both] at inside
      rcases mem_insert.mp inside with eq | eq
      · obtain ⟨Z, zx, cz, fz⟩ := tot.first_two (by omega) (head X ox eq)
        exact init ⟨Z, zx.trans xw, cz, fz⟩
      · exact clean X ox (mem_singleton.mp eq)
    exact mem_singleton.mp (ex ▸ mem_sdiff.mpr ⟨old, notH⟩)
  right
  intro X xw cx
  by_contra! no
  have five (Z) (zw : Z ⊆ W.map e) (cz : Z.card = 2) (ne : Z ≠ X.map e) : c Z = a := by
    obtain ⟨Y, yw, cy, rfl⟩ := pair_map zw cz
    refine color Y yw (.inl cy) ?_
    by_contra fresh
    exact no Y yw cy (fun eq => ne (by rw [eq])) (.inl fresh)
  have old := h.five al ah (by rw [card_map, cw]) (map_subset_map.mpr xw)
    (by rw [card_map, cx]) five
  obtain ⟨m, ne⟩ := h.four al (W := W.map e) (by rw [card_map, cw]) (by
    intro Z zw cz
    by_cases eq : Z = X.map e
    · rw [eq]; exact color X xw (.inl cx) old
    · exact five Z zw cz eq)
  exact ne (color W (Subset.refl _) (.inr cw) m)

end Q

def LokalZwei : Prop :=
  ∀ (o : Q.Orders 20) (N M : Q.Edges 20), Q.Twenty o N M → False

namespace Q
variable {d n k r : ℕ} {c : Finset (Fin d) → Fin k} {P L H : Finset (Fin k)}

theorem Fall.zwei (h : Fall r c P L H) (two : (L ∩ H).card = 2) (lokal : LokalZwei) :
    False := by
  obtain ⟨t, u, tu, both⟩ := card_eq_two.mp two
  obtain ⟨tl, th⟩ := mem_inter.mp (show t ∈ L ∩ H by simp [both])
  obtain ⟨ul, uh⟩ := mem_inter.mp (show u ∈ L ∩ H by simp [both])
  obtain ⟨V, _, cv, lower⟩ := clear_set h.st ul uh univ (n := 25) (by
    rw [card_univ, Fintype.card_fin]; have := h.dim; have := h.gross; omega)
  obtain ⟨W, wv, cw, upper⟩ := clear_set h.st.spiegel uh ul V (n := 20) (by omega)
  obtain ⟨e, sub⟩ := select cw.ge
  obtain ⟨p, hp⟩ := h.st.anker_ordnungen tl th
  have cov : Covers p c t := hp
  have tot := pull_total p e
  refine lokal (pull p e) (plus (pull p e) c L e) (plus (rev (pull p e)) (dual c) H e) ⟨tot,
    h.cover tu both (fun X => lower _ ((sub X).trans wv)) tot (fun _ => cov.first),
    h.flip.cover tu (by rwa [inter_comm]) (fun X => upper _ (sub X)) tot.rev
      (fun _ => cov.last), ?_⟩
  intro X Y cx cy nx ny dis
  rcases nx with nx | ⟨i, first⟩
  swap
  · exact ⟨i, fun x hx y hy => first x hx y (mem_compl.mpr (disjoint_right.mp dis hy))⟩
  rcases ny with ny | ⟨i, last⟩
  swap
  · exact ⟨i, fun x hx y hy => last y hy x (mem_compl.mpr (disjoint_left.mp dis hx))⟩
  obtain ⟨Z, xz, zy, eq⟩ := h.between tl th (by rw [card_map, cx]) (by rw [card_map, cy])
    nx ny ((disjoint_map e).mpr dis)
  have oz : Offen Z := by
    have low := card_le_card xz
    have high := card_le_card zy
    rw [card_map, cx] at low
    rw [card_compl, Fintype.card_fin, card_map, cy] at high
    exact offen_iff.mpr (by omega)
  obtain ⟨i, hi⟩ := cov.before xz zy oz eq
  exact ⟨i, fun x hx y hy => hi _ (mem_map_of_mem e hx) _ (mem_map_of_mem e hy)⟩

end Q

/-- Hypotheses available at a first failure with j = q+2 ≥ 9. -/
theorem q_fall {q k : ℕ} (big : 7 ≤ q)
    (prev : ∀ i, 4 ≤ i → i < q → ∀ s, Aus (i+2) (4*i+2) 3 3 s)
    {c : Finset (Fin (4*q+2)) → Fin k} {P L H : Finset (Fin k)} (st : System c P L H)
    (cp : P.card = q+2) (cl : L.card = 3) (ch : H.card = 3) :
    Q.Fall (q-2) c P L H := by
  obtain ⟨a, b, u⟩ := vor_erstem_fehler (q := q-2) (by omega)
    (fun i hi le => prev i hi (by omega))
  exact ⟨st, by omega, by omega, by omega, cl, ch, a, b, u,
    voll_vor_Q prev _ (by omega)⟩

theorem q_zwei (lokal : LokalZwei) {q : ℕ} (big : 7 ≤ q)
    (prev : ∀ i, 4 ≤ i → i < q → ∀ s, Aus (i+2) (4*i+2) 3 3 s) :
    Aus (q+2) (4*q+2) 3 3 2 := by
  intro k c P L H st cp cl ch two
  exact (q_fall big prev st cp cl ch).zwei two lokal

end Kern

namespace Kern.Q
open scoped Classical
noncomputable section

variable {n : ℕ} {o : Orders 20} {N M : Edges 20}

def Majority (p : Orders n) (x y : Fin n) : Prop :=
  3 ≤ (univ.filter fun i => p i x y).card

def Inward (p : Orders n) (A : Edges n) (x y : Fin n) : Prop :=
  x ≠ y ∧ A {x,y} ∧ Majority p y x

def Separate (p : Orders n) (A B : Edges n) : Prop :=
  ∀ X Y : Finset (Fin n), X.card = 2 → Y.card = 2 → A X → B Y →
    Disjoint X Y → Before p X Y

def Three (p : Orders n) (A : Edges n) : Prop :=
  (∀ X : Finset (Fin n), X.card = 2 → First p X → A X) ∧
  ∀ W : Finset (Fin n), W.card = 3 → (∃ X ⊆ W, X.card = 2 ∧ First p X) ∨
    ∀ X ⊆ W, X.card = 2 → ∃ Y ⊆ W, Y.card = 2 ∧ Y ≠ X ∧ A Y

/-- S on ten points. This follows from S(4) by counting the incidences
with first pairs, without the separate nine-edge computation. -/
def SmallS : Prop :=
  ∀ (p : Orders 10) (A B : Edges 10), Total p → Three p A → Four (rev p) B →
    Separate p A B → False

/-- D on eleven points. The seven-neighbour lemma and the three D
certificate families together prove this version. -/
def SmallD : Prop :=
  ∀ (p : Orders 11) (A B : Edges 11), Total p → Four p A → Four (rev p) B →
    Separate p A B → ∀ x, (∀ y, x ≠ y → Inward p A x y ∨ Inward (rev p) B x y) → False

theorem Twenty.flip (h : Twenty o N M) : Twenty (rev o) M N := by
  refine ⟨h.tot.rev, h.upper, h.lower, ?_⟩
  intro X Y cx cy m n dis
  obtain ⟨i, hi⟩ := h.sep Y X cy cx n m dis.symm
  exact ⟨i, fun x hx y hy => hi y hy x hx⟩

def res (o : Orders 20) (e : Fin n ↪ Fin 20) : Orders n := fun i x y => o i (e x) (e y)

def augment (o : Orders 20) (N : Edges 20) (e : Fin n ↪ Fin 20) : Edges n :=
  fun X => N (X.map e) ∨ First (res o e) X

variable {e : Fin n ↪ Fin 20}

theorem first_res {X : Finset (Fin n)} (a : First o (X.map e)) : First (res o e) X := by
  obtain ⟨i, hi⟩ := a
  exact ⟨i, fun x hx y hy => hi _ (mem_map_of_mem e hx) _
    (mem_compl.mpr fun m => mem_compl.mp hy ((mem_map' e).mp m))⟩

theorem Twenty.restrict (h : Twenty o N M) (e : Fin n ↪ Fin 20) :
    Total (res o e) ∧ Separate (res o e) (augment o N e) (augment (rev o) M e) := by
  refine ⟨⟨fun i x => h.tot.irr i (e x), fun i x y z => h.tot.tr i (e x) (e y) (e z),
    fun i x y ne => h.tot.cmp i _ _ (e.injective.ne ne)⟩, ?_⟩
  intro X Y cx cy a b dis
  rcases a with a | ⟨i, first⟩
  swap
  · exact ⟨i, fun x hx y hy => first _ hx _ (mem_compl.mpr (disjoint_right.mp dis hy))⟩
  rcases b with b | ⟨i, last⟩
  swap
  · exact ⟨i, fun x hx y hy => last _ hy _ (mem_compl.mpr (disjoint_left.mp dis hx))⟩
  obtain ⟨i, hi⟩ := h.sep _ _ (by rw [card_map, cx]) (by rw [card_map, cy]) a b
    ((disjoint_map e).mpr dis)
  exact ⟨i, fun x hx y hy => hi _ (mem_map_of_mem e hx) _ (mem_map_of_mem e hy)⟩

/-- Restrict the four-set clause to V. For the three-set clause take V
with one additional point having no incident N-edge in V. -/
private theorem restrict_clause (h : Four o N) {W : Finset (Fin n)} {V : Finset (Fin 20)}
    (cv : V.card = 4) (sub : W.map e ⊆ V)
    (keep : ∀ X ⊆ V, X.card = 2 → N X → X ⊆ W.map e) :
    (∃ X ⊆ W, X.card = 2 ∧ First (res o e) X) ∨
      ∀ X ⊆ W, X.card = 2 → ∃ Y ⊆ W, Y.card = 2 ∧ Y ≠ X ∧ augment o N e Y := by
  rcases h.2 V cv with ⟨X, xv, cx, f⟩ | many
  · obtain ⟨Z, zw, cz, rfl⟩ := pair_map (keep X xv cx (h.1 _ cx f)) cx
    exact .inl ⟨Z, zw, cz, first_res f⟩
  right
  intro X xw cx
  obtain ⟨Y, yv, cy, ne, m⟩ := many (X.map e) ((map_subset_map.mpr xw).trans sub)
    (by rw [card_map, cx])
  obtain ⟨Z, zw, cz, rfl⟩ := pair_map (keep Y yv cy m) cy
  exact ⟨Z, zw, cz, fun eq => ne (by rw [eq]), .inl m⟩

theorem restrict_four (h : Four o N) (e : Fin n ↪ Fin 20) : Four (res o e) (augment o N e) :=
  ⟨fun _ _ f => .inr f, fun W cw => restrict_clause h (V := W.map e) (by rw [card_map, cw])
    (Subset.refl _) (fun _ sub _ _ => sub)⟩

def Adj (N : Edges n) (x y : Fin n) := x ≠ y ∧ N {x,y}

theorem Twenty.degree (h : Twenty o N M) (small : SmallS) (x : Fin 20) :
    10 ≤ (univ.filter (Adj N x)).card := by
  by_contra! few
  have b : 10 ≤ ((univ.erase x).filter (fun y => ¬ Adj N x y)).card := by
    have := card_filter_add_card_filter_not (s := univ.erase x) (Adj N x)
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this
    have sub : ((univ.erase x).filter (Adj N x)).card ≤ (univ.filter (Adj N x)).card :=
      card_le_card (filter_subset_filter _ (erase_subset _ _))
    omega
  obtain ⟨e, inW⟩ := select b
  obtain ⟨tot, sep⟩ := h.restrict e
  refine small _ _ _ tot ⟨fun _ _ f => .inr f, ?_⟩ (restrict_four h.upper e) sep
  intro W cw
  have outside {y} (m : y ∈ W.map e) : y ≠ x ∧ ¬ Adj N x y := by
    obtain ⟨a, b⟩ := mem_filter.mp (inW W m)
    exact ⟨(mem_erase.mp a).1, b⟩
  have nx : x ∉ W.map e := fun m => (outside m).1 rfl
  refine restrict_clause h.lower (V := insert x (W.map e))
    (by rw [card_insert_of_notMem nx, card_map, cw]) (subset_insert _ _) ?_
  intro X sub cx m
  have notx : x ∉ X := by
    intro hx
    obtain ⟨a, b, ne, rfl⟩ := card_eq_two.mp cx
    rcases mem_insert.mp hx with rfl | eq
    · exact (outside (mem_of_mem_insert_of_ne (sub (by simp : b ∈ ({x,b} : Finset _)))
        ne.symm)).2 ⟨ne, m⟩
    · obtain rfl := mem_singleton.mp eq
      exact (outside (mem_of_mem_insert_of_ne (sub (by simp : a ∈ ({a,x} : Finset _)))
        ne)).2 ⟨ne.symm, by rwa [pair_comm]⟩
  exact fun y hy => mem_of_mem_insert_of_ne (sub hy) (fun eq => notx (eq ▸ hy))

theorem Total.split {o : Orders n} (t : Total o) {x y : Fin n} (ne : x ≠ y) :
    Majority o x y ↔ ¬ Majority o y x := by
  have eq : (univ.filter fun i => ¬ o i x y) = (univ.filter fun i => o i y x) := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨(t.cmp i x y ne).resolve_left, fun a b => t.irr i x (t.tr i x y x b a)⟩
  have := card_filter_add_card_filter_not (s := univ) (fun i => o i x y)
  rw [eq, card_univ, Fintype.card_fin] at this
  unfold Majority
  omega

theorem orient_count {o : Orders n} (tot : Total o) (N : Edges n) : (∑ x, (univ.filter (Adj N x)).card) =
      (∑ x, (univ.filter (Inward o N x)).card) +
      (∑ y, (univ.filter (Inward o N y)).card) := by
    simp only [card_filter]
    conv_rhs => rhs; rw [sum_comm]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    by_cases ne : x = y
    · simp [Inward, Adj, ne]
    · have eq := tot.split ne
      simp only [Inward, Adj, Ne, ne, Ne.symm ne, not_false_eq_true, true_and, pair_comm y x, eq]
      by_cases a : N {x,y} <;> by_cases b : Majority o y x <;> simp [a,b]

theorem Twenty.count (h : Twenty o N M) (small : SmallS) :
    100 ≤ ∑ x, (univ.filter (Inward o N x)).card := by
  have lo : 200 ≤ ∑ x, (univ.filter (Adj N x)).card := by
    have := sum_le_sum (s := univ) (fun x _ => h.degree small x)
    simpa using this
  have total := orient_count h.tot N
  omega

theorem Twenty.centre (h : Twenty o N M) (small : SmallS) :
    ∃ x : Fin 20, 10 ≤ (univ.filter (fun y =>
      Inward o N x y ∨ Inward (rev o) M x y)).card := by
  have low := Nat.add_le_add (h.count small) (h.flip.count small)
  rw [← sum_add_distrib] at low
  by_contra! no
  have hi := sum_le_sum (s := univ) (g := fun _ => 9) (fun x _ => by
    have dis : Disjoint (univ.filter (Inward o N x)) (univ.filter (Inward (rev o) M x)) := by
      refine disjoint_left.mpr fun y a b => ?_
      obtain ⟨ne, _, ma⟩ := (mem_filter.mp a).2
      exact (h.tot.split ne.symm).mp ma (mem_filter.mp b).2.2.2
    have le : (univ.filter (Inward o N x)).card +
        (univ.filter (Inward (rev o) M x)).card ≤ 9 := by
      rw [← card_union_of_disjoint dis, ← filter_or]
      exact Nat.le_of_lt_succ (no x)
    exact le)
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hi
  omega

theorem small_to_twenty (s : SmallS) (d : SmallD) : LokalZwei := by
  intro o N M h
  obtain ⟨x, cx⟩ := h.centre s
  obtain ⟨W, sub, cw⟩ := exists_subset_card_eq cx
  have incoming {y} (m : y ∈ W) := (mem_filter.mp (sub m)).2
  have nx : x ∉ W := by
    intro m
    rcases incoming m with a | b
    · exact a.1 rfl
    · exact b.1 rfl
  have size : (insert x W).card = 11 := by rw [card_insert_of_notMem nx, cw]
  let iso := (equivFinOfCardEq size).symm
  let e : Fin 11 ↪ Fin 20 := iso.toEmbedding.trans (Function.Embedding.subtype _)
  let a := iso.symm ⟨x, mem_insert_self _ _⟩
  have ea : e a = x := congrArg Subtype.val (iso.apply_symm_apply _)
  obtain ⟨tot, sep⟩ := h.restrict e
  refine d _ _ _ tot (restrict_four h.lower e) (restrict_four h.upper e) sep a ?_
  intro b ne
  have m : e b ∈ W := mem_of_mem_insert_of_ne (iso b).property
    (fun eq => ne (e.injective (ea.trans eq.symm)))
  have lift {p : Orders 20} {A : Edges 20} (u : Inward p A x (e b)) :
      Inward (res p e) (augment p A e) a b := by
    refine ⟨ne, .inl ?_, ?_⟩
    · rw [map_insert, map_singleton, ea]; exact u.2.1
    · unfold Majority res
      rw [ea]
      exact u.2.2
  exact (incoming m).imp (fun m => lift m) (fun m => lift m)

/-- The S(4) input, before renaming the centre and its neighbours. -/
def S4 : Prop :=
  ∀ (p : Orders 10) (A B : Edges 10), Total p → Three p A → Four (rev p) B →
    Separate p A B → ∀ x, 4 ≤ (univ.filter (Inward p A x)).card → False

/-- In a total order distinct sets of size two cannot both come first. -/
theorem first_unique {p : Orders n} (tot : Total p) {i : Fin 5}
    {X Y : Finset (Fin n)} (cx : X.card = 2) (cy : Y.card = 2)
    (fx : ∀ x ∈ X, ∀ y ∈ Xᶜ, p i x y) (fy : ∀ y ∈ Y, ∀ x ∈ Yᶜ, p i y x) : X = Y := by
  by_contra ne
  obtain ⟨x, xx, xy⟩ := not_subset.mp (show ¬ X ⊆ Y from
    fun s => ne (eq_of_subset_of_card_le s (by omega)))
  obtain ⟨y, yy, yx⟩ := not_subset.mp (show ¬ Y ⊆ X from
    fun s => ne (eq_of_subset_of_card_le s (by omega)).symm)
  exact tot.irr i x (tot.tr i x y x (fx x xx y (mem_compl.mpr yx)) (fy y yy x (mem_compl.mpr xy)))

def heads (p : Orders n) := (univ.powersetCard 2).filter (First p)

theorem heads_le {p : Orders n} (tot : Total p) : (heads p).card ≤ 5 := by
  have pick : ∀ X, ∃ i, X ∈ heads p → ∀ x ∈ X, ∀ y ∈ Xᶜ, p i x y := by
    intro X
    by_cases m : X ∈ heads p
    · obtain ⟨i, hi⟩ := (mem_filter.mp m).2
      exact ⟨i, fun _ => hi⟩
    · exact ⟨0, fun h => (m h).elim⟩
  choose i hi using pick
  have eq : ((heads p).image i).card = (heads p).card := card_image_iff.mpr (by
    intro X hx Y hy e
    exact first_unique tot (mem_powersetCard.mp (mem_filter.mp hx).1).2
      (mem_powersetCard.mp (mem_filter.mp hy).1).2 (hi X hx) (by rw [e]; exact hi Y hy))
  rw [← eq]
  simpa using card_le_univ ((heads p).image i)

def missing (A : Edges n) (x : Fin n) :=
  univ.filter fun y => x ≠ y ∧ ¬ A {x,y}

theorem Three.force {p : Orders n} {A : Edges n} (a : Three p A) (x : Fin n) :
    (missing A x).powersetCard 2 ⊆ heads p := by
  intro X hx
  obtain ⟨sub, cx⟩ := mem_powersetCard.mp hx
  have nx : x ∉ X := fun m => (mem_filter.mp (sub m)).2.1 rfl
  have uniq (Y) (ys : Y ⊆ insert x X) (cy : Y.card = 2) (m : A Y) : Y = X := by
    have out : x ∉ Y := by
      intro xy
      obtain ⟨u, v, ne, rfl⟩ := card_eq_two.mp cy
      rcases mem_insert.mp xy with rfl | eq
      · have vx := mem_of_mem_insert_of_ne (ys (by simp : v ∈ ({x,v} : Finset _))) ne.symm
        exact (mem_filter.mp (sub vx)).2.2 m
      · obtain rfl := mem_singleton.mp eq
        have ux := mem_of_mem_insert_of_ne (ys (by simp : u ∈ ({u,x} : Finset _))) ne
        exact (mem_filter.mp (sub ux)).2.2 (by rwa [pair_comm])
    exact eq_of_subset_of_card_le (fun z hz => mem_of_mem_insert_of_ne (ys hz)
      (fun e => out (e ▸ hz))) (by omega)
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, cx⟩, ?_⟩
  rcases a.2 (insert x X) (by rw [card_insert_of_notMem nx, cx]) with ⟨Y, ys, cy, f⟩ | many
  · rwa [← uniq Y ys cy (a.1 _ cy f)]
  obtain ⟨Y, ys, cy, ne, m⟩ := many X (subset_insert _ _) cx
  exact (ne (uniq Y ys cy m)).elim

/-- A weaker edge bound suffices for S(4). At most three neighbours
are missing at each point, and equality everywhere would require at
least twenty incidences with the five first pairs. -/
theorem smallS_of_S4 (sat : S4) : SmallS := by
  intro p A B tot a b sep
  have few (x) : (missing A x).card ≤ 3 := by
    by_contra! big
    obtain ⟨V, sub, cv⟩ := exists_subset_card_eq (show 4 ≤ (missing A x).card from big)
    have bound := (card_le_card ((powersetCard_mono sub (n := 2)).trans (a.force x))).trans
      (heads_le tot)
    rw [card_powersetCard, cv, show Nat.choose 4 2 = 6 from rfl] at bound
    omega
  have split (x) : (missing A x).card + (univ.filter (Adj A x)).card = 9 := by
    rw [← card_union_of_disjoint (disjoint_left.mpr fun y hm he =>
      (mem_filter.mp hm).2.2 (mem_filter.mp he).2.2)]
    have eq : missing A x ∪ univ.filter (Adj A x) = univ.erase x := by
      ext y
      simp only [missing, Adj, mem_union, mem_filter, mem_erase, mem_univ, true_and, and_true,
        ne_comm (a := y) (b := x)]
      tauto
    rw [eq, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hi := sum_le_sum (s := univ) (g := fun _ => 3)
    (fun x _ => Nat.le_of_not_gt (sat p A B tot a b sep x))
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hi
  have all (x) : (missing A x).card = 3 := by
    by_contra ne
    have deg (y) : 6 ≤ (univ.filter (Adj A y)).card := by have := few y; have := split y; omega
    have strict := sum_lt_sum (s := univ) (fun y _ => deg y)
      ⟨x, mem_univ _, by have := few x; have := split x; omega⟩
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, orient_count tot A] at strict
    omega
  have inc (x : Fin 10) : 2 ≤ ((heads p).filter (x ∈ ·)).card := by
    obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (missing A x).card by rw [all]; omega)
    have xy : x ∈ missing A y := by
      obtain ⟨_, ne, m⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_univ _, ne.symm, by rwa [pair_comm]⟩
    let T := (missing A y).erase x
    have sub : (T.image (fun z => ({x,z} : Finset _))) ⊆ (heads p).filter (x ∈ ·) := by
      intro Z hz
      obtain ⟨z, m, rfl⟩ := mem_image.mp hz
      obtain ⟨ne, zy⟩ := mem_erase.mp m
      exact mem_filter.mpr ⟨a.force y (mem_powersetCard.mpr
        ⟨insert_subset xy (singleton_subset_iff.mpr zy), card_pair ne.symm⟩), by simp⟩
    have le := card_le_card sub
    rw [card_image_iff.mpr (by
      intro u hu v _ eq
      change ({x,u} : Finset _) = {x,v} at eq
      have m : u ∈ ({x,v} : Finset _) := eq ▸ (by simp : u ∈ ({x,u} : Finset _))
      exact mem_singleton.mp (mem_of_mem_insert_of_ne m (mem_erase.mp hu).1))] at le
    unfold T at le
    rw [card_erase_of_mem xy, all] at le
    exact le
  have total := sum_le_sum (s := univ) (fun x _ => inc x)
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, card_filter] at total
  rw [sum_comm] at total
  have sz (X) (m : X ∈ heads p) : (∑ x : Fin 10, if x ∈ X then 1 else 0 : ℕ) = 2 := by
    rw [← card_filter, filter_mem_eq_inter, univ_inter]
    exact (mem_powersetCard.mp (mem_filter.mp m).1).2
  rw [sum_congr rfl sz, sum_const, smul_eq_mul] at total
  have := heads_le tot
  omega

variable {p : Orders n} {B : Edges n} {U S : Finset (Fin n)}
    {G : Fin n → Finset (Fin 5)}

structure Star (p : Orders n) (B : Edges n) (G : Fin n → Finset (Fin 5))
    (U : Finset (Fin n)) : Prop where
  tot : Total p
  big : 3 ≤ U.card
  cap : ∀ x ∈ U, (G x).card ≤ 2
  test : ∀ x ∈ U, ∀ y ∈ U, Adj B x y → ∀ z ∈ U, z ≠ x → z ≠ y →
    ∃ i ∈ G x, i ∈ G y ∧ p i z x ∧ p i z y

def lastOn (p : Orders n) (U X : Finset (Fin n)) (i : Fin 5) : Prop :=
  ∀ z ∈ U, z ∉ X → ∀ x ∈ X, p i z x

def used (p : Orders n) (U S : Finset (Fin n)) :=
  univ.filter fun i => ∃ X ⊆ S, X.card = 2 ∧ lastOn p U X i

theorem last_unique (tot : Total p) {X Y : Finset (Fin n)} {i}
    (xu : X ⊆ U) (yu : Y ⊆ U) (cx : X.card = 2) (cy : Y.card = 2)
    (fx : lastOn p U X i) (fy : lastOn p U Y i) : X = Y := by
  by_contra ne
  obtain ⟨x, xx, xy⟩ := not_subset.mp (show ¬ X ⊆ Y from
    fun s => ne (eq_of_subset_of_card_le s (by omega)))
  obtain ⟨y, yy, yx⟩ := not_subset.mp (show ¬ Y ⊆ X from
    fun s => ne (eq_of_subset_of_card_le s (by omega)).symm)
  exact tot.irr i x (tot.tr i x y x (fy x (xu xx) xy y yy) (fx y (yu yy) yx x xx))

theorem Star.cross (s : Star p B G U) {x y} (xu : x ∈ U) (yu : y ∈ U)
    (edge : Adj B x y) (diff : G x ≠ G y) :
    ∃ i ∈ G x, lastOn p U {x,y} i := by
  have nsub : ¬ U ⊆ {x,y} := fun sub => by
    have := card_le_card sub
    rw [card_pair edge.1] at this
    have := s.big; omega
  obtain ⟨z, zu, nz⟩ := not_subset.mp nsub
  simp only [mem_insert, mem_singleton, not_or] at nz
  obtain ⟨i, ix, iy, _, _⟩ := s.test x xu y yu edge z zu nz.1 nz.2
  refine ⟨i, ix, fun w wu nw v hv => ?_⟩
  simp only [mem_insert, mem_singleton, not_or] at nw
  obtain ⟨j, jx, jy, wx, wy⟩ := s.test x xu y yu edge w wu nw.1 nw.2
  have same : i = j := by
    by_contra ne
    have ex := eq_of_subset_of_card_le (insert_subset ix (singleton_subset_iff.mpr jx))
      (by rw [card_pair ne]; exact s.cap x xu)
    have ey := eq_of_subset_of_card_le (insert_subset iy (singleton_subset_iff.mpr jy))
      (by rw [card_pair ne]; exact s.cap y yu)
    exact diff (ex.symm.trans ey)
  rw [same]
  rcases mem_insert.mp hv with rfl | m
  · exact wx
  · rwa [mem_singleton.mp m]

def nb (B : Edges n) (S : Finset (Fin n)) (x : Fin n) := S.filter (Adj B x)

theorem Star.forward (s : Star p B G U) {C : Finset (Fin n)} (sub : C ⊆ U)
    {i : Fin 5} (all : ∀ x ∈ C, i ∈ G x) (x) (hx : x ∈ C) :
    ((nb B C x).filter (p i x)).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro y hy z hz
  obtain ⟨a, xy⟩ := mem_filter.mp hy
  obtain ⟨b, xz⟩ := mem_filter.mp hz
  obtain ⟨yc, ey⟩ := mem_filter.mp a
  obtain ⟨zc, ez⟩ := mem_filter.mp b
  by_contra ne
  obtain ⟨j, jx, _, zx, zy⟩ := s.test x (sub hx) y (sub yc) ey z (sub zc) ez.1.symm (Ne.symm ne)
  obtain ⟨l, lx, _, yx, yz⟩ := s.test x (sub hx) z (sub zc) ez y (sub yc) ey.1.symm ne
  have ji : j ≠ i := by rintro rfl; exact s.tot.irr j x (s.tot.tr j x z x xz zx)
  have li : l ≠ i := by rintro rfl; exact s.tot.irr l x (s.tot.tr l x y x xy yx)
  have eq := eq_of_subset_of_card_le (insert_subset jx (singleton_subset_iff.mpr (all x hx)))
    (by rw [card_pair ji]; exact s.cap _ (sub hx))
  have lj := (mem_insert.mp (eq.symm.subset lx)).resolve_right (fun m => li (mem_singleton.mp m))
  subst l
  exact s.tot.irr j y (s.tot.tr j y z y yz zy)

theorem Star.internal (s : Star p B G U) {C : Finset (Fin n)} (sub : C ⊆ U) (ne : C.Nonempty)
    {i : Fin 5} (all : ∀ x ∈ C, i ∈ G x) :
    (∑ x ∈ C, (nb B C x).card) < 2 * C.card - 1 := by
  let f (x) := ((nb B C x).filter (p i x)).card
  obtain ⟨v, vc, min⟩ := exists_min_image C (fun x => (C.filter (p i x)).card) ne
  have fv : f v < 1 := by
    by_contra! pos
    obtain ⟨y, hy⟩ := card_pos.mp (show 0 < f v from pos)
    obtain ⟨edge, vy⟩ := mem_filter.mp hy
    have yc := (mem_filter.mp edge).1
    exact (not_lt_of_ge (min y yc)) (card_lt_card ⟨fun z hz =>
      mem_filter.mpr ⟨(mem_filter.mp hz).1, s.tot.tr _ _ _ _ vy (mem_filter.mp hz).2⟩,
      fun a => s.tot.irr i y (mem_filter.mp (a (mem_filter.mpr ⟨yc, vy⟩))).2⟩)
  have le : ∑ x ∈ C, f x < C.card := by
    simpa using sum_lt_sum (s := C) (f := f) (g := fun _ => 1) (s.forward sub all) ⟨v, vc, fv⟩
  have eq : (∑ x ∈ C, (nb B C x).card) = (∑ x ∈ C, f x) + (∑ y ∈ C, f y) := by
    simp only [f, nb, filter_filter, card_filter]
    conv_rhs => rhs; rw [sum_comm]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    by_cases ne : x = y
    · simp [Adj, ne]
    · have eq : p i y x ↔ ¬ p i x y :=
        ⟨fun yx xy => s.tot.irr i x (s.tot.tr i x y x xy yx), (s.tot.cmp i y x (Ne.symm ne)).resolve_right⟩
      simp only [Adj, Ne, ne, Ne.symm ne, not_false_eq_true, true_and, pair_comm y x, eq]
      by_cases a : B {x,y} <;> by_cases b : p i x y <;> simp [a,b]
  omega

def Core (B : Edges n) (S : Finset (Fin n)) : Prop :=
  S.Nonempty ∧ ∀ x ∈ S, 2 ≤ (nb B S x).card

/-- Within each class of a core the internal edges cost two units less
than twice the size. At most two external edges can make up that deficit. -/
theorem Star.tight (s : Star p B G U) (sub : S ⊆ U) (core : Core B S) (v) (vs : v ∈ S) :
    (nb B S v).card = 2 ∧ (G v).card = 2 ∧ G v ⊆ used p U S ∧ ∃ y ∈ S, G y ≠ G v := by
  let C := S.filter fun x => G x = G v
  have vc : v ∈ C := mem_filter.mpr ⟨vs, rfl⟩
  have cs : C ⊆ S := filter_subset _ _
  have cu := cs.trans sub
  have same {x} (hx : x ∈ C) := (mem_filter.mp hx).2
  obtain ⟨y, ym⟩ := card_pos.mp (show 0 < (nb B S v).card by have := core.2 v vs; omega)
  obtain ⟨ys, edge⟩ := mem_filter.mp ym
  obtain ⟨z, zu, nz⟩ := not_subset.mp (show ¬ U ⊆ {v,y} from fun a => by
    have := card_le_card a
    rw [card_pair edge.1] at this
    have := s.big; omega)
  simp only [mem_insert, mem_singleton, not_or] at nz
  obtain ⟨i, iv, _⟩ := s.test v (sub vs) y (sub ys) edge z zu nz.1 nz.2
  have inside := s.internal cu ⟨v, vc⟩ (i := i) (fun x hx => (same hx).symm ▸ iv)
  let E := C.sigma (fun x => nb B (S \ C) x)
  have pick : ∀ a : Σ _ : Fin n, Fin n, ∃ j, a ∈ E →
      j ∈ G v ∩ used p U S ∧ lastOn p U {a.1,a.2} j := by
    rintro ⟨x,y⟩
    by_cases m : (⟨x,y⟩ : Σ _ : Fin n, Fin n) ∈ E
    swap
    · exact ⟨0, fun h => (m h).elim⟩
    obtain ⟨xc, m⟩ := mem_sigma.mp m
    obtain ⟨ys, xy⟩ := mem_filter.mp m
    obtain ⟨ys, yc⟩ := mem_sdiff.mp ys
    have diff : G x ≠ G y := fun eq => yc (mem_filter.mpr ⟨ys, eq.symm.trans (same xc)⟩)
    obtain ⟨j, jx, last⟩ := s.cross (cu xc) (sub ys) xy diff
    exact ⟨j, fun _ => ⟨mem_inter.mpr ⟨(same xc) ▸ jx, mem_filter.mpr ⟨mem_univ _, {x,y},
      insert_subset (cs xc) (singleton_subset_iff.mpr ys), card_pair xy.1, last⟩⟩, last⟩⟩
  choose j hj using pick
  have info {a : Σ _ : Fin n, Fin n} (m : a ∈ E) :
      a.1 ∈ C ∧ a.2 ∈ S ∧ a.2 ∉ C ∧ a.1 ≠ a.2 := by
    obtain ⟨xc, m⟩ := mem_sigma.mp m
    obtain ⟨ys, xy⟩ := mem_filter.mp m
    exact ⟨xc, (mem_sdiff.mp ys).1, (mem_sdiff.mp ys).2, xy.1⟩
  have inj : (E.image j).card = E.card := card_image_iff.mpr (by
    rintro ⟨x,y⟩ m ⟨a,b⟩ m' eq
    obtain ⟨xc, ys, yc, xy⟩ := info m
    obtain ⟨ac, bs, bc, ab⟩ := info m'
    have pair : ({x,y} : Finset _) = {a,b} := last_unique s.tot
      (insert_subset (cu xc) (singleton_subset_iff.mpr (sub ys)))
      (insert_subset (cu ac) (singleton_subset_iff.mpr (sub bs)))
      (card_pair xy) (card_pair ab) (hj _ m).2 (by rw [eq]; exact (hj _ m').2)
    have xa : x = a := (mem_insert.mp (pair.subset (mem_insert_self _ _))).resolve_right
      (fun h => bc ((mem_singleton.mp h) ▸ xc))
    have yb : y = b := mem_singleton.mp (mem_of_mem_insert_of_ne
      (pair.subset (by simp : y ∈ ({x,y} : Finset _))) (fun h => yc (h.symm ▸ ac)))
    rw [xa, yb])
  have le : E.card ≤ (G v ∩ used p U S).card := by
    rw [← inj]
    exact card_le_card (image_subset_iff.mpr fun x hx => (hj x hx).1)
  have cap := s.cap v (sub vs)
  have incl := card_le_card (inter_subset_left : G v ∩ used p U S ⊆ G v)
  have count : (∑ x ∈ C, (nb B S x).card) = (∑ x ∈ C, (nb B C x).card) + E.card := by
    unfold E
    rw [card_sigma, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    have eq : nb B (S \ C) x = nb B S x \ nb B C x := by
      ext z; simp only [nb, mem_filter, mem_sdiff]; tauto
    rw [eq, card_sdiff_of_subset (show nb B C x ⊆ nb B S x from filter_subset_filter _ cs)]
    have := card_le_card (filter_subset_filter (Adj B x) cs)
    unfold nb
    omega
  have lo : 2 * C.card ≤ ∑ x ∈ C, (nb B S x).card := by
    simpa [mul_comm] using sum_le_sum (s := C) (fun x hx => core.2 x (cs hx))
  have pos := card_pos.mpr (show C.Nonempty from ⟨v,vc⟩)
  have eq : G v ∩ used p U S = G v := eq_of_subset_of_card_le inter_subset_left (by omega)
  refine ⟨?_, by omega, eq.symm.subset.trans inter_subset_right, ?_⟩
  · have := core.2 v vs
    by_contra bad
    have lt := sum_lt_sum (s := C) (fun x hx => core.2 x (cs hx)) ⟨v, vc, by omega⟩
    rw [sum_const, smul_eq_mul, mul_comm] at lt
    omega
  · obtain ⟨a, m⟩ := card_pos.mp (show 0 < E.card by omega)
    obtain ⟨_, ys, yc, _⟩ := info m
    exact ⟨_, ys, fun e => yc (mem_filter.mpr ⟨ys, e⟩)⟩

theorem Star.three (s : Star p B G U) (sub : S ⊆ U) (core : Core B S) :
    3 ≤ (used p U S).card := by
  obtain ⟨x, xs⟩ := core.1
  obtain ⟨_, cx, ix, y, ys, diff⟩ := s.tight sub core x xs
  obtain ⟨_, cy, iy, _⟩ := s.tight sub core y ys
  by_contra! bad
  exact diff ((eq_of_subset_of_card_le iy (by omega)).trans (eq_of_subset_of_card_le ix (by omega)).symm)

theorem Star.meet (s : Star p B G U) {T} (su : S ⊆ U) (tu : T ⊆ U) (cs : Core B S)
    (ct : Core B T) (dis : Disjoint S T) : False := by
  have bound := card_le_univ (used p U S ∪ used p U T)
  have cut : Disjoint (used p U S) (used p U T) := by
    refine disjoint_left.mpr fun i a b => ?_
    obtain ⟨X, xs, cx, fx⟩ := (mem_filter.mp a).2
    obtain ⟨Y, yt, cy, fy⟩ := (mem_filter.mp b).2
    obtain rfl := last_unique s.tot (xs.trans su) (yt.trans tu) cx cy fx fy
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < X.card by omega)
    exact disjoint_left.mp dis (xs hx) (yt hx)
  rw [card_union_of_disjoint cut, Fintype.card_fin] at bound
  have := s.three su cs
  have := s.three tu ct
  omega

theorem Adj.swap {x y : Fin n} (m : Adj B x y) : Adj B y x :=
  ⟨m.1.symm, by rw [pair_comm]; exact m.2⟩

/-- Deleting a vertex from a core leaves no core within that set. -/
theorem Star.delete (s : Star p B G U) (su : S ⊆ U) (cs : Core B S)
    {T} (ts : T ⊆ S) (ct : Core B T) : S ⊆ T := by
  intro v vs
  by_contra out
  have closed (x) (xt : x ∈ T) : nb B T x = nb B S x :=
    eq_of_subset_of_card_le (filter_subset_filter _ ts)
      (by rw [(s.tight su cs x (ts xt)).1]; exact ct.2 x xt)
  have core : Core B (S \ T) := by
    refine ⟨⟨v, mem_sdiff.mpr ⟨vs, out⟩⟩, fun x m => le_trans (cs.2 x (mem_sdiff.mp m).1)
      (card_le_card ?_)⟩
    intro y hy
    obtain ⟨ys, edge⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨ys, fun yt => ?_⟩, edge⟩
    have old : x ∈ nb B S y := mem_filter.mpr ⟨(mem_sdiff.mp m).1, Adj.swap edge⟩
    rw [← closed y yt] at old
    exact (mem_sdiff.mp m).2 (mem_filter.mp old).1
  exact s.meet (ts.trans su) (sdiff_subset.trans su) ct core
    (disjoint_left.mpr fun _ m h => (mem_sdiff.mp h).2 m)

/-- Greedily take a vertex of degree at most one. A step at degree
two is necessary at most once, since it destroys the only possible core. -/
theorem Star.independent (s : Star p B G U) (S : Finset (Fin n)) (su : S ⊆ U) :
    ∃ I ⊆ S, (∀ x ∈ I, ∀ y ∈ I, ¬ Adj B x y) ∧ S.card ≤ 2*I.card+1 ∧
      (2*I.card < S.card → ∃ T ⊆ S, Core B T) := by
  induction hs : S.card using Nat.strong_induction_on generalizing S with
  | _ m ih =>
    subst m
    rcases S.eq_empty_or_nonempty with rfl | ⟨x,xs⟩
    · exact ⟨∅, Subset.refl _, by simp⟩
    have pick : ∃ v ∈ S, (nb B S v).card ≤ 1 ∨ Core B S := by
      by_cases all : ∀ v ∈ S, 2 ≤ (nb B S v).card
      · exact ⟨x, xs, .inr ⟨⟨x,xs⟩, all⟩⟩
      push Not at all
      obtain ⟨v, vs, small⟩ := all
      exact ⟨v, vs, .inl (by omega)⟩
    obtain ⟨v, vs, test⟩ := pick
    let D := insert v (nb B S v)
    let R := S \ D
    have ds : D ⊆ S := insert_subset vs (filter_subset _ _)
    have rs : R ⊆ S := sdiff_subset
    have vr : v ∉ R := fun m => (mem_sdiff.mp m).2 (mem_insert_self _ _)
    have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨rs, fun e => vr (e.symm.subset vs)⟩)
    obtain ⟨I, ir, ind, size, more⟩ := ih R.card lt R (rs.trans su) rfl
    have add : S.card ≤ R.card + (nb B S v).card + 1 := by
      have := card_insert_le v (nb B S v)
      have cut : R.card = S.card - D.card := card_sdiff_of_subset ds
      unfold D at cut
      omega
    have vi : v ∉ I := fun m => vr (ir m)
    have safe {y} (iy : y ∈ I) (a : Adj B v y) : False :=
      (mem_sdiff.mp (ir iy)).2 (mem_insert_of_mem (mem_filter.mpr ⟨rs (ir iy), a⟩))
    refine ⟨insert v I, insert_subset vs (ir.trans rs), ?_, ?_⟩
    · intro a ha b hb edge
      rcases mem_insert.mp ha with rfl | haI <;> rcases mem_insert.mp hb with rfl | hbI
      · exact edge.1 rfl
      · exact safe hbI edge
      · exact safe haI edge.swap
      · exact ind _ haI _ hbI edge
    rw [card_insert_of_notMem vi]
    rcases test with small | core
    · refine ⟨by omega, fun big => ?_⟩
      obtain ⟨T, tr, ct⟩ := more (by omega)
      exact ⟨T, tr.trans rs, ct⟩
    · have eq := (s.tight su core v vs).1
      have fine : R.card ≤ 2 * I.card := by
        by_contra! bad
        obtain ⟨T, tr, ct⟩ := more bad
        exact vr (tr (s.delete su core (tr.trans rs) ct vs))
      exact ⟨by omega, fun _ => ⟨S, Subset.refl _, core⟩⟩

/-- The upper edges on eight incoming neighbours meet every four-set,
contradicting the independent set obtained above. -/
theorem seven_in {A : Edges n} (tot : Total p) (b : Four (rev p) B)
    (sep : Separate p A B) (x : Fin n) : (univ.filter (Inward p A x)).card ≤ 7 := by
  by_contra! big
  obtain ⟨U, sub, cu⟩ := exists_subset_card_eq (show 8 ≤ _ from big)
  have incoming {y} (m : y ∈ U) := (mem_filter.mp (sub m)).2
  let G (y : Fin n) := univ.filter (fun i => p i x y)
  have star : Star p B G U := by
    refine ⟨tot, by omega, ?_, ?_⟩
    · intro y hy
      exact Nat.le_of_not_gt ((tot.split (incoming hy).1.symm).mp (incoming hy).2.2)
    · intro y hy z hz edge w hw wy wz
      have dis : Disjoint ({x,w} : Finset (Fin n)) {y,z} := by
        simp [(incoming hy).1.symm, (incoming hz).1.symm, wy.symm, wz.symm]
      obtain ⟨i, hi⟩ := sep _ _ (card_pair (incoming hw).1) (card_pair edge.1)
        (incoming hw).2.1 edge.2 dis
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi x (by simp) y (by simp)⟩,
        mem_filter.mpr ⟨mem_univ _, hi x (by simp) z (by simp)⟩,
        hi w (by simp) y (by simp), hi w (by simp) z (by simp)⟩
  obtain ⟨I, _, ind, bound, _⟩ := star.independent U (Subset.refl _)
  obtain ⟨W, wi, cw⟩ := exists_subset_card_eq (show 4 ≤ I.card by omega)
  have no (X) (xw : X ⊆ W) (cx : X.card = 2) (m : B X) : False := by
    obtain ⟨u,v,ne,rfl⟩ := card_eq_two.mp cx
    exact ind u (wi (xw (by simp))) v (wi (xw (by simp))) ⟨ne,m⟩
  rcases b.2 W cw with ⟨X,xw,cx,first⟩ | many
  · exact no _ xw cx (b.1 X cx first)
  obtain ⟨X, xw, cx⟩ := exists_subset_card_eq (show 2 ≤ W.card by omega)
  obtain ⟨Y, yw, cy, _, m⟩ := many X xw cx
  exact no Y yw cy m

/-- D(a,b) with an arbitrary centre. The two sets of neighbours are
disjoint by the strict majority rule. -/
def Dcase (a b : ℕ) : Prop :=
  ∀ (p : Orders 11) (A B : Edges 11), Total p → Four p A → Four (rev p) B →
    Separate p A B → ∀ x, (univ.filter (Inward p A x)).card = a →
      (univ.filter (Inward (rev p) B x)).card = b → False

theorem smallD_of_D (d55 : Dcase 5 5) (d64 : Dcase 6 4) (d73 : Dcase 7 3) : SmallD := by
  intro p A B tot a b sep x all
  have back : Separate (rev p) B A := by
    intro X Y cx cy m l dis
    obtain ⟨i, hi⟩ := sep _ _ cy cx l m dis.symm
    exact ⟨i, fun u hu v hv => hi v hv u hu⟩
  have lo := seven_in tot b sep x
  have hi := seven_in tot.rev a back x
  let L := univ.filter (Inward p A x)
  let H := univ.filter (Inward (rev p) B x)
  have dis : Disjoint L H := by
    refine disjoint_left.mpr fun y l h => ?_
    obtain ⟨ne, _, ma⟩ := (mem_filter.mp l).2
    exact (tot.split ne.symm).mp ma (mem_filter.mp h).2.2.2
  have eq : L ∪ H = univ.erase x := by
    ext y
    simp only [L, H, mem_union, mem_filter, mem_erase, mem_univ, true_and, and_true]
    exact ⟨fun m => m.elim (fun h => h.1.symm) (fun h => h.1.symm), fun ne => all y ne.symm⟩
  have count : L.card + H.card = 10 := by
    rw [← card_union_of_disjoint dis, eq, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  change L.card ≤ 7 at lo
  change H.card ≤ 7 at hi
  rcases (by omega : L.card = 3 ∨ L.card = 4 ∨ L.card = 5 ∨ L.card = 6 ∨ L.card = 7)
    with c | c | c | c | c
  · exact d73 _ _ _ tot.rev b a back x (show H.card = 7 by omega) c
  · exact d64 _ _ _ tot.rev b a back x (show H.card = 6 by omega) c
  · exact d55 _ _ _ tot a b sep x c (show H.card = 5 by omega)
  · exact d64 _ _ _ tot a b sep x c (show H.card = 4 by omega)
  · exact d73 _ _ _ tot a b sep x c (show H.card = 3 by omega)

end
end Kern.Q

namespace Kern

def ZertifikateZwei : Prop :=
  Q.S4 ∧ Q.Dcase 5 5 ∧ Q.Dcase 6 4 ∧ Q.Dcase 7 3

theorem lokalZwei_von (sat : ZertifikateZwei) : LokalZwei :=
  Q.small_to_twenty (Q.smallS_of_S4 sat.1)
    (Q.smallD_of_D sat.2.1 sat.2.2.1 sat.2.2.2)

end Kern
