/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLGrad
import ExplicitBound.ZLSchraeg

open Finset
namespace ZL
variable {d k B r n D K j z : ℕ} {c : Finset (Fin d) → Fin k} {P L H : Finset (Fin k)}
  {W : Finset (Fin d)} {u : Fin k → Fin d} {ρ : ℚ}

def fremd (c : Finset (Fin d) → Fin k) (H : Finset (Fin k)) (W : Finset (Fin d)) :=
  (W.powersetCard 2).filter (fun e => c e ∉ H)

def Lage (K : ℕ) (c : Finset (Fin d) → Fin k) (L : Finset (Fin k)) (j n : ℕ) : Prop :=
  ∃ (H : Finset (Fin k)) (u : Fin k → Fin d) (W : Finset (Fin d)),
    H.card = j ∧ W.card = n ∧ Sterne c H u W ∧ Arm K c L (H.image u ∪ W)

def Anteil (K : ℕ) (c : Finset (Fin d) → Fin k) (L : Finset (Fin k)) (j n : ℕ) (ρ : ℚ) : Prop :=
  ∀ (H : Finset (Fin k)) (u : Fin k → Fin d) (W : Finset (Fin d)),
    H.card = j → W.card = n → Sterne c H u W → Arm K c L (H.image u ∪ W) →
      ρ ≤ dicht (fremd c H W) n

theorem Sterne.mehr (s : Sterne c H u W) (arm : Arm K c L (H.image u ∪ W))
    {b : Fin k} {x : Fin d} {V : Finset (Fin d)}
    (bh : b ∉ H) (xw : x ∈ W) (vw : V ⊆ W) (xv : x ∉ V) (col : ∀ y ∈ V, c {x,y} = b) :
    Lage K c L (H.card+1) V.card := by
  let v (a : Fin k) := if a = b then x else u a
  have vb : v b = x := by simp [v]
  have alt (a) (ha : a ∈ H) : v a = u a := ite_eq_right (fun eq : a = b => bh (eq ▸ ha))
  have sub : (insert b H).image v ⊆ H.image u ∪ W := by
    intro w hw
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hw
    rcases mem_insert.mp ha with e|h
    · rw [e, vb]
      exact mem_union_right _ xw
    · rw [alt _ h]
      exact mem_union_left _ (mem_image_of_mem u h)
  refine ⟨insert b H, v, V, card_insert_of_notMem bh, rfl, ⟨?_, ?_, ?_⟩,
    fun X hx => arm X (hx.trans (union_subset sub (vw.trans subset_union_right)))⟩
  · intro a ha t ht eq
    rcases mem_insert.mp ha with e|h <;> rcases mem_insert.mp ht with f|g
    · exact e.trans f.symm
    · rw [e, vb, alt _ g] at eq
      exact (s.aussen t g (eq ▸ xw)).elim
    · rw [f, vb, alt _ h] at eq
      exact (s.aussen a h (eq.symm ▸ xw)).elim
    · rw [alt _ h, alt _ g] at eq
      exact s.inj h g eq
  · intro a ha
    rcases mem_insert.mp ha with e|h
    · rwa [e, vb]
    · rw [alt _ h]
      exact fun hv => s.aussen _ h (vw hv)
  · intro a ha y hy
    rcases mem_insert.mp ha with e|h
    · rw [e, vb]
      exact col _ hy
    · rw [alt _ h]
      exact s.farbe _ h _ (vw hy)

theorem Minimal.weiter (m : Minimal B c P L) (lage : Lage K c L j n)
    (test : Grenze K n r D ρ) (ant : Anteil K c L j n ρ) (zd : z ≤ D+1) :
    Lage K c L (j+1) z := by
  obtain ⟨H, u, W, jh, wn, s, arm⟩ := lage
  have dens := ant H u W jh wn s arm
  have fail : ¬ ∀ b ∈ L, Grad W (fach c (fremd c H W) b) D := m.grad (filter_subset _ _) (arm W subset_union_right) wn test dens
  unfold Grad at fail
  push Not at fail
  obtain ⟨b, _, x, xw, big⟩ := fail
  let G := (fach c (fremd c H W) b).filter (fun e => x ∈ e)
  let N := W.filter (fun y => y ≠ x ∧ c {x,y} = b)
  have size : D < G.card := big
  have out : b ∉ H := by
    obtain ⟨e, he⟩ := card_pos.mp (by omega : 0 < G.card)
    obtain ⟨he', eq⟩ := mem_filter.mp (mem_filter.mp he).1
    exact eq ▸ (mem_filter.mp he').2
  have inc : G ⊆ N.image (fun y => ({x,y} : Finset (Fin d))) := by
    intro e he
    obtain ⟨hh, xe⟩ := mem_filter.mp he
    obtain ⟨ff, eq⟩ := mem_filter.mp hh
    obtain ⟨ew, ce⟩ := mem_powersetCard.mp (mem_filter.mp ff).1
    obtain ⟨y, ye, ne⟩ := exists_mem_ne (s := e) (by omega) x
    have e' : ({x,y} : Finset (Fin d)) = e := eq_of_subset_of_card_le
      (insert_subset xe (singleton_subset_iff.mpr ye)) (by simp [ce, ne.symm])
    exact mem_image.mpr ⟨y, mem_filter.mpr ⟨ew ye, ne, by rw [e',eq]⟩, e'⟩
  have le : G.card ≤ N.card := (card_le_card inc).trans card_image_le
  obtain ⟨V, vn, vz⟩ := exists_subset_card_eq (by omega : z ≤ N.card)
  rw [← jh, ← vz]
  exact s.mehr arm out xw (vn.trans (filter_subset _ _))
    (fun hx => (mem_filter.mp (vn hx)).2.1 rfl) (fun y hy => (mem_filter.mp (vn hy)).2.2)

theorem Minimal.stufen (m : Minimal (10^12) c P L)
    (erster : Anteil 600 c L 1 36000000000 (91/2000))
    (zweiter : Anteil 600 c L 2 3800000 (113/10000)) :
    Lage 600 c L 3 24 := by
  obtain ⟨U, arm, num⟩ := m.vorrat
  obtain ⟨W, wu, wn⟩ := exists_subset_card_eq num
  obtain ⟨x, _⟩ := card_pos.mp (show 0 < U.card by omega)
  have null : Lage 600 c L 0 800000000000 := by
    refine ⟨∅, fun _ => x, W, rfl, wn, ⟨by simp, by simp, by simp⟩, ?_⟩
    rw [image_empty, empty_union]
    exact fun X hx => arm X (hx.trans wu)
  have voll : Anteil 600 c L 0 800000000000 1 := by
    intro H _ V hz hv _ _
    have p : (0:ℚ) < Nat.choose 800000000000 2 := by
      exact_mod_cast Nat.choose_pos (by decide : 2 ≤ 800000000000)
    simp only [fremd, card_eq_zero.mp hz, notMem_empty, not_false_eq_true,
      filter_true, dicht, card_powersetCard, hv, div_self p.ne', le_refl]
  have eins := m.weiter null grenzen.2.2 voll (by decide : 36000000000 ≤ 36000000000+1)
  have zwei := m.weiter eins grenzen.2.1 erster (by decide : 3800000 ≤ 3800000+1)
  exact m.weiter zwei grenzen.1 zweiter le_rfl

end ZL
