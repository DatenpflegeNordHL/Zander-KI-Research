/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import TenColors.ZNWort

open Finset
namespace Kern.ZN.Wort
variable {s : Spec} {E : List Rule} {e : Rule}
theorem see (ok : test s E s.R (fun _ => 0) = true) (x : Word)
    (bound : ∀ i ∈ s.R, x i < s.n) :
    ∃ y, win s E y = true ∧ ∀ i ∈ s.R, y i = x i := by
  suffices ∀ (R : List ℕ) (u : Word), (∀ i ∈ R, x i < s.n) → test s E R u = true →
      ∃ y, win s E y = true ∧ ∀ i, y i = if i ∈ R then x i else u i by
    obtain ⟨y,h,g⟩ := this _ _ bound ok
    exact ⟨y,h,fun i hi => (g i).trans (by simp [hi])⟩
  intro R
  induction R with
  | nil => exact fun u _ h => ⟨u,h,by simp⟩
  | cons r R ih =>
    intro u b h
    rw [test,List.all_eq_true] at h
    obtain ⟨y,a,f⟩ := ih _ (fun i j => b i (List.mem_cons_of_mem _ j))
      (h (x r) (List.mem_range.mpr (b r (by simp))))
    refine ⟨y,a,fun i => ?_⟩
    simp only [f,List.mem_cons]
    split_ifs <;> grind

variable {k : ℕ} {c : Finset (Fin s.d) → Fin k} {P L H : Finset (Fin k)}
abbrev Perm (s : Spec) := Equiv.Perm (Fin s.d)

structure Model (s : Spec) (c : Finset (Fin s.d) → Fin k)
    (P L H : Finset (Fin k)) (S : ℕ → Finset (Fin k)) : Prop where
  st : System c P L H
  small : ∀ j, (S j).card ≤ limit s j
  low : ∀ j ∈ s.lower, S j ⊆ L
  high : ∀ j ∈ s.upper, S j ⊆ H
  cover : ∀ i ∈ P, ∃ j, j < s.n ∧ i ∈ S j
  ranks : ∀ i ∈ s.R, 0 < i ∧ i < s.d

structure Read (s : Spec) (c : Finset (Fin s.d) → Fin k)
    (S : ℕ → Finset (Fin k)) (x : Perm s → Word) : Prop where
  hit : ∀ p i, i ∈ s.R → cut p i ∈ group c (S (x p i))
  same : ∀ p q i, i ∈ s.R → cut p i = cut q i → x p i = x q i

variable {S : ℕ → Finset (Fin k)} {x : Perm s → Word}

theorem readWords (m : Model s c P L H S) (ok : test s E s.R (fun _ => 0) = true) :
    ∃ x, Read s c S x ∧ ∀ p, win s E (x p) = true := by
  classical
  have lab (i : Fin k) : ∃ j, i ∈ P → j < s.n ∧ i ∈ S j := by
    by_cases h : i ∈ P
    · obtain ⟨j,hj⟩ := m.cover i h
      exact ⟨j,fun _ => hj⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose f hf using lab
  have a (p : Perm s) (i : ℕ) (hi : i ∈ s.R) : Offen (cut p i) := by
    rw [offen_iff, cut_size _ _ (m.ranks i hi).2.le]
    exact m.ranks i hi
  have b (p : Perm s) := see ok (fun i => f (c (cut p i))) fun i hi =>
    (hf _ (m.st.farben _ (a p i hi))).1
  choose y hy yy using b
  refine ⟨y,⟨?_,?_⟩,hy⟩
  · intro p i hi
    rw [yy p i hi]
    exact mem_group.mpr ⟨a p i hi,(hf _ (m.st.farben _ (a p i hi))).2⟩
  · intro p q i hi eq
    rw [yy p i hi,yy q i hi,eq]

def matchesAt (x : Perm s → Word) (e : Rule) : Orders s.d :=
  univ.filter (fun p => fits e (x p) = true)

theorem one (m : Model s c P L H S) (r : Read s c S x) (v : valid s e = true)
    (a : ℕ × ℕ) (ha : a ∈ e.fees) :
    (∑ p ∈ matchesAt x e, amount s true (x p) e a) ≤
    ∑ p ∈ matchesAt x e, amount s false (x p) e a := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at v
  obtain ⟨⟨⟨⟨qd,out⟩,lo⟩,hi⟩,fees⟩ := v
  obtain ⟨ar,pa,aq⟩ := fees _ ha
  let G := matchesAt x e
  have hit (p : Perm s) (hp : p ∈ G) (z : ℕ × ℕ) (hz : z ∈ e.pre) : x p z.1 = z.2 :=
    eq_of_beq (List.all_eq_true.mp (mem_filter.mp hp).2 z hz)
  have st : Stable G e.p e.q := by
    intro p hp q eq
    refine mem_filter.mpr ⟨mem_univ _,List.all_eq_true.mpr ?_⟩
    intro z hz
    obtain ⟨zr,ext⟩ := out _ hz
    exact beq_iff_eq.mpr ((r.same p q _ zr (eq _ ext)).symm.trans (hit p hp z hz))
  have card (j) (hj : j ∈ S e.tag) (i) (m1 : (i,e.tag) ∈ e.pre)
      (m2 : limit s e.tag = 1) (p) (hp : p ∈ G) : cut p i ∈ treffer c j := by
    have h := r.hit p i (out _ m1).1
    rw [show x p i = e.tag from hit p hp _ m1] at h
    obtain ⟨o,h⟩ := mem_group.mp h
    exact mem_treffer.mpr ⟨o,card_le_one.mp ((m.small _).trans m2.le) _ h _ hj⟩
  have bound (j) (hj : j ∈ S e.tag) :
      binom (e.q-e.p) (a.1-e.p) * freq G (treffer c j) a.1 ≤ 5 * G.card := by
    rw [binom_eq,band_count _ qd pa.le aq.le st]
    refine le_trans (sum_le_sum ?_) ((sum_const_nat (s := G) (m := 5)
      (fun _ _ => rfl)).le.trans (Nat.mul_comm _ _).le)
    intro p hp
    refine m.st.schmal j _ _ (cut_mono p (by omega)) ?_ ?_ _
      (by rw [cut_size p _ (by omega)]; exact pa) (by rw [cut_size p _ qd]; exact aq)
    · rcases lo with ⟨l,u⟩|⟨l,u⟩
      · exact .inr ⟨by rw [l,cut_zero],decide_eq_true (m.low _ u hj)⟩
      · exact .inl (card j hj _ l u p hp)
    · rcases hi with ⟨l,u⟩|⟨l,u⟩
      · exact .inr ⟨by rw [l,cut_top],decide_eq_true (m.high _ u hj)⟩
      · exact .inl (card j hj _ l u p hp)
  let F := G.filter (fun p => x p a.1 = e.tag)
  have num : F.card ≤ ∑ j ∈ S e.tag, freq G (treffer c j) a.1 := by
    have all (p) (hp : p ∈ F) : c (cut p a.1) ∈ S e.tag := by
      rw [← (mem_filter.mp hp).2]
      exact (mem_group.mp (r.hit p a.1 ar)).2
    rw [card_eq_sum_card_fiberwise all]
    refine sum_le_sum fun j _ => card_le_card ?_
    intro p hp
    obtain ⟨h,hh⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_filter.mp h).1,
      mem_treffer.mpr ⟨(mem_group.mp (r.hit p a.1 ar)).1,hh⟩⟩
  have fin := (Nat.mul_le_mul_left (binom (e.q-e.p) (a.1-e.p)) num)
  rw [mul_sum] at fin
  have b := fin.trans (sum_le_sum bound)
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,← Nat.mul_assoc,Nat.mul_comm _ 5] at b
  have z := b.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 5 (m.small _)))
  simp only [amount,ite_true,Bool.false_eq_true,ite_false,beq_iff_eq,← sum_filter,
    sum_const,nsmul_eq_mul,Nat.cast_id]
  exact (Nat.mul_comm _ _).le.trans (by
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left a.2 z).trans (by rw [← Nat.mul_assoc,Nat.mul_comm _ G.card]))

theorem addAll {α β : Type} (G : Finset α) (R : List β) (f g : α → β → ℕ)
    (h : ∀ a ∈ R, ∑ p ∈ G, f p a ≤ ∑ p ∈ G, g p a) :
    (∑ p ∈ G, (R.map (f p)).sum) ≤ ∑ p ∈ G, (R.map (g p)).sum := by
  induction R with
  | nil => simp
  | cons a R ih =>
    simp only [List.map_cons,List.sum_cons,sum_add_distrib]
    exact Nat.add_le_add (h a (by simp)) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem exclude (m : Model s c P L H S) (v : E.all (valid s) = true)
    (ok : test s E s.R (fun _ => 0) = true) : False := by
  obtain ⟨x,r,h⟩ := readWords m ok
  have b : (∑ p : Perm s, costs s true (x p) E) ≤ ∑ p : Perm s, costs s false (x p) E := by
    refine addAll _ E (fun p => charge s true (x p)) (fun p => charge s false (x p)) ?_
    intro z hz
    unfold charge
    rw [← sum_filter,← sum_filter]
    exact addAll (matchesAt x z) z.fees (fun p => amount s true (x p) z)
      (fun p => amount s false (x p) z) (one m r (List.all_eq_true.mp v _ hz))
  exact b.not_gt (sum_lt_sum_of_nonempty univ_nonempty fun p _ => of_decide_eq_true (h p))
end Kern.ZN.Wort
