/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNFeld

open Finset
namespace Kern.ZN.Feld
open Neuner
variable {f : Bild21} {B : Finset Stelle21}

theorem ziehe (h : Feld f B) {m : ℕ} (e : Fin m ↪ Punkt)
    (frei : ∀ X ∈ B, ¬ X ⊆ univ.map e) : Regeln17 fun z => f (z.map e) := by
  have heb {i X} (g : Gesperrt246 (fun z => f (z.map e)) i X) :
      GesperrtAlle f i (X.map e) := by
    obtain ⟨F, six, hF, anti⟩ := g
    refine ⟨F.image (·.map e),by rw [card_image_of_injective _ (map_injective e),six],?_,?_⟩
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨a,b,c⟩ := hF y hy
      exact ⟨a,ne_empty_iff_nonempty.mpr (card_pos.mp (by rw [card_map];omega)),map_ssubset_map.mpr b⟩
    · intro x hx y hy ne sub
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      exact anti a ha b hb (fun e' => ne (by rw [e'])) (map_subset_map.mp sub)
  refine ⟨fun X x => h.klein _ ?_ (by rw [card_map,x]),fun X x i a => ?_,fun X x i j ne a b =>
    h.sechs _ (by rw [card_map,x]) i j ne (heb a) (heb b),fun X x => ?_⟩
  · exact ne_empty_iff_nonempty.mpr (card_pos.mp (by rw [card_map,x];decide))
  · refine h.vier _ (by rw [card_map,x]) i (heb (X := X) ?_)
    refine ⟨X.powersetCard 2,by rw [card_powersetCard,x];rfl,fun y m => ?_,fun y my z mz n s =>
      n (eq_of_subset_of_card_le s (by rw [(mem_powersetCard.mp my).2,(mem_powersetCard.mp mz).2]))⟩
    obtain ⟨l,r⟩ := mem_powersetCard.mp m
    exact ⟨a y l r,Finset.ssubset_iff_subset_ne.mpr ⟨l,fun d => by rw [d] at r;omega⟩,.inl r⟩
  · obtain ⟨i,u⟩ := h.neun (X.map e) (by rw [card_map,x]) fun b =>
      frei _ b (map_subset_map.mpr (subset_univ _))
    exact ⟨i,fun g => u (heb g)⟩

theorem auswahl (h : Feld f B) {X : Stelle21} (x : X.card = 9) (gut : X ∉ B) :
    ∃ V : Stelle21, V.card = 16 ∧ X ⊆ V ∧ ∀ Y ∈ B, ¬ Y ⊆ V := by
  have ex (Y) : ∃ a : Punkt, Y ∈ B → a ∈ Y ∧ a ∉ X := by
    by_cases b : Y ∈ B
    · have ns : ¬ Y ⊆ X := fun s => gut (eq_of_subset_of_card_le s (by rw [h.nine Y b,x]) ▸ b)
      obtain ⟨a,m,n⟩ := not_subset.mp ns
      exact ⟨a,fun _ => ⟨m,n⟩⟩
    exact ⟨0,fun c => False.elim (b c)⟩
  choose p hp using ex
  have sub : X ⊆ (B.image p)ᶜ := by
    intro a m
    refine mem_compl.mpr (fun z => ?_)
    obtain ⟨Y,b,rfl⟩ := mem_image.mp z
    exact (hp Y b).2 m
  obtain ⟨V,l,r,v⟩ := exists_subsuperset_card_eq sub (by omega : X.card ≤ 16) (by
    rw [card_compl,show Fintype.card Punkt = 21 by simp [Punkt]]
    have := card_image_le (f := p) (s := B)
    have := h.few
    omega)
  exact ⟨V,v,l,fun Y b s => mem_compl.mp (r (s (hp Y b).1)) (mem_image_of_mem _ b)⟩

theorem fest (h : Feld f B) {V : Stelle21} (v : V.card = 16)
    (frei : ∀ Y ∈ B, ¬ Y ⊆ V) : ∃ A, ∀ X ⊆ V, X.card = 9 → Mehr f X A := by
  let e : Fin 16 ↪ Punkt := (V.orderEmbOfFin v).toEmbedding
  have eq : univ.map e = V := by
    refine eq_of_subset_of_card_le (fun x hx => ?_) (by rw [card_map,v];simp)
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact V.orderEmbOfFin_mem v i
  obtain ⟨A,m⟩ := mehrheit_neun14 (h.ziehe e (by rw [eq];exact frei)) (by decide)
  refine ⟨A,fun X s x => ?_⟩
  rw [← eq] at s
  obtain ⟨U,_,rfl⟩ := subset_map_iff.mp s
  rw [card_map] at x
  unfold Mehr anz
  simp only [powersetCard_map,filter_map,card_map]
  exact m U x

theorem mehrheit (h : Feld f B) :
    ∃ A, ∀ X : Stelle21, X.card = 9 → X ∉ B → Mehr f X A := by
  obtain ⟨X,x,gut⟩ : ∃ X : Stelle21, X.card = 9 ∧ X ∉ B := by
    have ns : ¬ (univ : Stelle21).powersetCard 9 ⊆ B := by
      intro s
      have := (card_le_card s).trans h.few
      rw [card_powersetCard,show (univ : Stelle21).card = 21 by simp [Punkt]] at this
      exact absurd this (by decide)
    obtain ⟨Y,b,c⟩ := not_subset.mp ns
    exact ⟨Y,(mem_powersetCard.mp b).2,c⟩
  obtain ⟨V,v,_,ev⟩ := h.auswahl x gut
  obtain ⟨A,a⟩ := h.fest v ev
  refine ⟨A,fun Y y g => ?_⟩
  obtain ⟨U,u,yu,eu⟩ := h.auswahl y g
  obtain ⟨D,d⟩ := h.fest u eu
  have ad : D = A := by
    by_contra n
    have l := card_union_add_card_inter V U
    have b := card_le_univ (V ∪ U)
    rw [show Fintype.card Punkt = 21 by simp [Punkt]] at b
    obtain ⟨T,t,z⟩ := exists_subset_card_eq (by omega : 9 ≤ (V ∩ U).card)
    have := (d T (t.trans inter_subset_right) z).1.trans ((a T (t.trans inter_subset_left) z).2 D n)
    omega
  exact ad ▸ d Y yu y
end Kern.ZN.Feld
