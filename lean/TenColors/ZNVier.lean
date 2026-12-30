/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNVierGraph

open Finset
namespace Kern.ZN.Vier
variable {k : ℕ} {c : X → Fin k} {P L H : Finset (Fin k)}

theorem selectPairs (D : Fam 22) (C : Finset (Fin k))
    (two : ∀ X ∈ D, 2 ≤ X.card) (col : ∀ X ∈ D, c X ∈ C)
    (thin : ∀ i ∈ C, ¬ Sechs c i (· ∈ D)) :
    ∃ E : Fam 22, (∀ e ∈ E, e.card = 2) ∧ E.card ≤ 5*C.card ∧
      ∀ X ∈ D, ∃ e ∈ E, e ⊆ X := by
  obtain ⟨K,kd,le,_,deckt⟩ := zwei8_minimal D C col thin
  have pick : ∀ X : Finset (Fin 22), ∃ e : Finset (Fin 22), X ∈ K → e ⊆ X ∧ e.card = 2 := by
    intro X
    by_cases h : X ∈ K
    · obtain ⟨e,q⟩ := exists_subset_card_eq (two X (kd h))
      exact ⟨e,fun _ => q⟩
    · exact ⟨∅,fun z => (h z).elim⟩
  choose e he using pick
  refine ⟨K.image e,?_,card_image_le.trans le,?_⟩
  · intro X hx
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
    exact (he Y hy).2
  · intro X hx
    obtain ⟨Y,hy,yx⟩ := deckt X hx
    exact ⟨e Y,mem_image_of_mem e hy,(he Y hy).1.trans yx⟩

theorem force (g : Geschlossen c P L H) (r : StufenRegel c L H)
    (le : (L \ H).card = 2) (old : ∀ X, Offen X → X.card ≤ 2 → c X ∈ L)
    (Y : X) (y : Y.card = 9) (x z : Fin 22) (xy : x ∈ Y) (zy : z ∈ Y) (ne : x ≠ z)
    (clean : ∀ S ⊆ Y, 2 ≤ S.card → ¬ (x ∈ S ∧ z ∈ S) → c S ∉ L ∩ H) :
    ∃ S : X, S ⊆ Y ∧ S.card = 6 ∧ c S ∈ L ∩ H := by
  obtain ⟨u,v,uv,eq⟩ := card_eq_two.mp le
  have hu : u ∈ L \ H := by simp [eq]
  have hv : v ∈ L \ H := by simp [eq]
  have wahl (t) (ht : t ∈ L \ H) : t = u ∨ t = v := by
    simpa only [eq,mem_insert,mem_singleton] using ht
  obtain ⟨S,sy,s6,ru,rv⟩ := schluss_sechser c (a := u) (b := v) y xy zy ne
    (fun V vs v2 n => wahl _ (mem_sdiff.mpr ⟨old V (offen_iff.mpr (by omega)) v2.le,fun h =>
      clean V vs v2.ge n (mem_inter.mpr ⟨old V (offen_iff.mpr (by omega)) v2.le,h⟩)⟩))
    (fun V vs v4 n all => by
      obtain ⟨a,b⟩ := g.vier_regel r hu v4 (clean V vs (by omega) n) all
      exact (wahl _ a).resolve_left b)
    (fun V vs v4 n all => by
      obtain ⟨a,b⟩ := g.vier_regel r hv v4 (clean V vs (by omega) n) all
      exact (wahl _ a).resolve_right b)
  have no (i) (hi : i ∈ L \ H) : ¬ PreisLebt c i S := by
    rcases wahl i hi with rfl|rfl
    · exact g.sperre (mem_sdiff.mp hu).1 ru
    · exact g.sperre (mem_sdiff.mp hv).1 rv
  have l := r S (L \ H) (Subset.refl _) (by omega) (by omega) no
  refine ⟨S,sy,s6,mem_inter.mpr ⟨l,?_⟩⟩
  by_contra h
  exact no _ (mem_sdiff.mpr ⟨l,h⟩) ⟨S,Subset.refl _,rfl⟩

theorem closed (g : Geschlossen c P L H) (r : StufenRegel c L H)
    (le : (L \ H).card = 2) (cs : (L ∩ H).card = 4)
    (old : ∀ X, Offen X → X.card ≤ 2 → c X ∈ L) : False := by
  let D := univ.filter (fun S => 2 ≤ S.card ∧ c S ∈ L ∩ H)
  obtain ⟨E,two,es,cover⟩ := selectPairs D (L ∩ H)
    (fun _ hx => (mem_filter.mp hx).2.1) (fun _ hx => (mem_filter.mp hx).2.2)
    (fun i hi z => g.beide i (mem_inter.mp hi).1 (mem_inter.mp hi).2 (z.mono fun _ _ => trivial))
  let F := D.filter (fun S => S.card = 6)
  have fs : F.card ≤ 5 * (L ∩ H).card := by
    refine card_le_mul_card_image_of_maps_to (f := c)
      (fun S m => (mem_filter.mp (mem_filter.mp m).1).2.2) 5 ?_
    intro i hi
    by_contra! h
    apply g.beide _ (mem_inter.mp hi).1 (mem_inter.mp hi).2
    exact sechs_ebene (r := 6) h (fun _ m => ⟨(mem_filter.mp m).2,trivial⟩)
      fun _ m => (mem_filter.mp (mem_filter.mp m).1).2
  rw [cs] at es fs
  refine graph E F (fun a m => ⟨two a m,subset_univ _⟩) es fs (fun _ m => (mem_filter.mp m).2)
    (fun S m => cover _ (mem_filter.mp m).1) ?_
  intro Y y e uniq
  have ex : ∃ x ∈ Y, ∃ z ∈ Y, x ≠ z ∧ ∀ a ∈ E, a ⊆ Y → x ∈ a ∧ z ∈ a := by
    by_cases h : ∃ a ∈ E, a ⊆ Y
    · obtain ⟨a,m,ay⟩ := h
      obtain ⟨x,z,ne,h⟩ := card_eq_two.mp (two a m)
      refine ⟨x,ay (by simp [h]),z,ay (by simp [h]),ne,fun b hb by' => ?_⟩
      rw [uniq b hb by',← uniq a m ay,h]
      simp
    obtain ⟨x,u,z,w,ne⟩ := one_lt_card.mp (by omega : 1 < Y.card)
    exact ⟨x,u,z,w,ne,fun a m s => False.elim (h ⟨a,m,s⟩)⟩
  obtain ⟨x,u,z,w,ne,b⟩ := ex
  have clean (S) (sy : S ⊆ Y) (s2 : 2 ≤ S.card) (n : ¬ (x ∈ S ∧ z ∈ S))
      (h : c S ∈ L ∩ H) : False := by
    obtain ⟨a,m,t⟩ := cover S (mem_filter.mpr ⟨mem_univ _,s2,h⟩)
    obtain ⟨xa,za⟩ := b a m (t.trans sy)
    exact n ⟨t xa,t za⟩
  obtain ⟨S,sy,s6,h⟩ := force g r le old Y y x z u w ne clean
  exact ⟨S,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega,h⟩,s6⟩,sy⟩

theorem main (four : Stufe 9 18 5 6 4) (six : Stufe 8 16 4 6 4) :
    Innen 10 22 6 4 := by
  intro k c P L H st cp cl ch cs old _
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < L.card)
  obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < H.card)
  let c' := fun X => if X = ∅ then x else if X = univ then y else c X
  have eq : ∀ X, Offen X → c' X = c X := fun X h => by simp [c',h.1,h.2]
  have g : Geschlossen c' P L H :=
    st.schliessen eq (by simpa [c'] using hx) (by simpa [c'] using hy)
  have st' : System c' P L H :=
    ⟨g.teilL,g.teilH,fun X _ => g.farben X trivial,
      fun X Y _ _ e b => g.frei X Y trivial trivial e (b.mono fun _ a => ⟨trivial,a.2⟩),
      fun X _ a b => g.unten X trivial a (b.mono fun _ z => ⟨trivial,z.2⟩),
      fun X _ a b => g.oben X trivial a (b.mono fun _ z => ⟨trivial,z.2⟩),
      fun i a b z => g.beide i a b (z.mono fun _ _ => trivial)⟩
  have le : (L \ H).card = 2 := by rw [Diff,cl,cs]
  refine closed g (regel st' (by decide) le.le ?_) le cs (fun X o b => ?_)
  · intro i pos hi
    rw [cp,cl,ch,cs]
    rcases (by omega : i = 1 ∨ i = 2) with rfl|rfl
    · exact four
    · exact six
  · rw [eq X o];exact old X o b

theorem result : Innen 10 22 6 4 := by
  have p12_0_1_2_6 : Aus 9 12 7 8 6 :=
    zwoelfA
  have p12_1_0_1_7 : Aus 9 12 7 8 7 :=
    zwoelfB
  have p14_1_1_1_6 : Aus 9 14 7 7 6 :=
    innen (d := 12)
      ⟨fun _ => p12_1_0_1_7.dual, fun _ => p12_0_1_2_6.dual⟩
      G14.result
  have p16_1_1_2_5 : Aus 9 16 6 7 5 :=
    g16 p14_1_1_1_6
  have p16_2_0_1_6 : Aus 9 16 6 7 6 :=
    D0 (d := 14) (by decide) (by decide) (by decide) (by decide)
      ⟨fun _ => p14_2_0_0_7, fun _ => p14_1_1_1_6⟩
  have p18_1_2_2_4 : Aus 9 18 6 6 4 :=
    innen (d := 16)
      ⟨fun _ => p16_1_1_2_5.dual, fun _ => p16_0_2_3_4.dual⟩
      (R18.result ⟨fun _ => pad p14_1_1_1_6,fun _ => pad k14⟩)
  have p18_2_1_1_5 : Aus 9 18 6 6 5 :=
    D1 (d := 16) (by decide) (by decide) (by decide)
      ⟨fun _ => p16_2_0_1_6.dual, fun _ => p16_1_1_2_5.dual⟩
      ⟨fun _ => p14_2_0_0_6, fun _ => (pad p14_1_1_1_6)⟩
  exact main ⟨fun _ => p18_2_1_1_5,fun _ => p18_1_2_2_4⟩
    ⟨fun _ => pad p16_2_0_1_6,fun _ => pad p16_1_1_2_5⟩
end Kern.ZN.Vier
