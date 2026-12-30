/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLMehrWeg
import ExplicitBound.ZLListen

open Finset
namespace ZL.Acht.Mehr
variable {d k B0 n C : ℕ} {c : Finset (Fin d) → Fin k} {K L P : Finset (Fin k)}
  {T : Finset (Fin d)} {u : Fin k → Fin d} {f : Fin 8 → Fin d}
  {a b : Fin k} {A g E U : G} {y : X} {m : X → ℕ} {l r : List G}

def Vorschrift (E g : G) (y : X) (A : G) (n : ℕ) : Prop :=
  Bedingung (R E g) (B g) y A n ∨ Bedingung (B g) (R E g) y A n
instance : Decidable (Vorschrift E g y A n) := by unfold Vorschrift; infer_instance

def Muss (E g : G) (v : X → ℕ) : Prop :=
  ∀ y A n, Vorschrift E g y A n → n ≤ n * v y + anzahl v A

def Stark (E : G) (C : ℕ) (g : G) : Prop :=
  ∀ (m : X → ℕ) (u v : ℕ), (∀ x, m x ≤ 1) → Muss E g m →
    Grenze m 3 u → Grenze m 4 v → 10+C ≤ u+v

def Zeile (E g : G) (n : ℕ) (r : Reihe) (ls : List (List X)) : Prop :=
  (∀ a ∈ r, a.2.Nodup ∧ Vorschrift E g a.1 a.2.toFinset n) ∧
  (r.flatMap Prod.snd).Perm ls.flatten
instance (E g : G) (n : ℕ) (r : Reihe) (ls : List (List X)) :
    Decidable (Zeile E g n r ls) := by unfold Zeile; infer_instance

theorem reihen (h : Muss E g m) (n : ℕ) (r : Reihe) (ls : List (List X))
    (ok : Zeile E g n r ls) :
    r.length * n ≤ n * wert m (r.map Prod.fst) + block m ls := by
  obtain ⟨alle,p⟩ := ok
  rw [block_eq,show wert m ls.flatten = wert m (r.flatMap Prod.snd) from (p.map m).sum_eq.symm]
  clear p
  induction r with
  | nil => simp [wert]
  | cons a t ih =>
    obtain ⟨nd,reg⟩ := alle a (by simp)
    have step := h _ _ _ reg
    rw [← wert_eq _ nd] at step
    have old := ih (fun z hz => alle z (List.mem_cons_of_mem _ hz))
    simp only [wert,List.length_cons,List.map_cons,List.sum_cons,List.flatMap_cons,
      List.map_append,List.sum_append,Nat.add_mul,Nat.one_mul,Nat.mul_add] at step old ⊢
    omega

theorem paarfarben (h : Nummer K u T f a b) (s : Sterne c K u T)
    (sub : g ⊆ E) (es : E ⊆ innen.powersetCard 2) (col : Farbe c f a b E g) :
    Paare c f (R E g) a ∧ Paare c f (B g) b := by
  have st (z : Fin 8) (v : Fin k) (hz : z ∉ innen) (hv : v ∈ K) (eq : f z = u v) :
      Paare c f (stern z) v := by
    intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    have ne : z ≠ i := fun same => hz (same ▸ hi)
    have mem : f i ∈ T := h.frei ▸ mem_image_of_mem f hi
    exact ⟨by simp [ne],by simp [eq,s.farbe _ hv _ mem]⟩
  constructor
  · intro e he
    rcases mem_union.mp he with hi|hi
    · obtain ⟨em,ng⟩ := mem_sdiff.mp hi
      exact ⟨(mem_powersetCard.mp (es em)).2,(col _ em).trans (ite_eq_right ng)⟩
    · exact st 6 a (by decide) (by simp [h.namen]) h.rot e hi
  · intro e he
    rcases mem_union.mp he with hi|hi
    · exact ⟨(mem_powersetCard.mp (es (sub hi))).2,(col _ (sub hi)).trans (ite_eq_left hi)⟩
    · exact st 7 b (by decide) (by simp [h.namen]) h.blau e hi

theorem muss (m : Minimal B0 c P L) (h : Nummer K u T f a b)
    (s : Sterne c K u T) (t : T.card = 6)
    (sub : g ⊆ E) (es : E ⊆ innen.powersetCard 2) (col : Farbe c f a b E g) :
    Muss E g (marke c L K f) := by
  have inj := (h.ganz s t).1
  obtain ⟨r,z⟩ := paarfarben h s sub es col
  have kl : K ⊆ L := (m.sterneTot s (Subset.refl _) t.ge).trans sdiff_subset
  intro y A n reg
  rcases reg with rw|bw
  · exact zahlung m inj r z h.namen kl h.ab rw
  · exact zahlung m inj z r (by rw [h.namen,pair_comm]) kl h.ab.symm bw

theorem direkt_stark (h : Direkt E C g U) : Stark E C g := by
  intro m u v _ pf wu wv
  have y6 (y) (hy : y ∈ U) : y.card = 6 := (h.2 y hy).1
  have vier : gut 4 U := by
    constructor
    · intro y hy
      have := card_sdiff_add_card_inter y rand
      have := card_le_card (inter_subset_right (s₁ := y) (s₂ := rand))
      have : rand.card = 2 := by decide
      have := y6 _ hy
      omega
    · intro y hy z hz yz
      exact eq_of_subset_of_card_le yz ((y6 _ hz).le.trans (y6 _ hy).ge)
  have drei : gut 3 U := ⟨fun y hy => (by decide : 3 ≤ 4).trans (vier.1 y hy),vier.2⟩
  have low : 10+C ≤ 2*anzahl m U := by
    apply h.1.trans
    apply Nat.mul_le_mul_left
    have le (y) (hy : y ∈ U) : 1 ≤ m y := by
      simpa [anzahl] using pf y ∅ 1 (Or.inl (h.2 _ hy))
    simpa [anzahl] using sum_le_sum le
  have := wu.2 U drei
  have := wv.2 U vier
  omega

theorem rest {w : List G} (h : synchron (zeug E C l) r w)
    (eng : ∀ g ∈ l, Stark E C g) : ∀ g ∈ r, Stark E C g := by
  intro g hg
  obtain ⟨A,p⟩ := partner h hg
  unfold zeug at p
  split at p
  · exact eng _ (of_decide_eq_true p)
  · exact direkt_stark (of_decide_eq_true p)

def Breit (c : Finset (Fin d) → Fin k) (L K : Finset (Fin k)) (u : Fin k → Fin d)
    (T : Finset (Fin d)) (C : ℕ) : Prop :=
  ∃ A G : Finset (Finset (Fin d)), Wahl c (K.image u) T 3 A ∧ Wahl c (K.image u) T 4 G ∧
    (∀ X ∈ A, c X ∈ L \ K) ∧ (∀ X ∈ G, c X ∈ L \ K) ∧ C ≤ (A.card-5)+(G.card-5)

theorem breit (m : Minimal B0 c P L) (s : Sterne c K u T) (t : T.card = 6)
    (es : E ⊆ innen.powersetCard 2) (weg : Weg c K u T ∅ E r)
    (stark : ∀ g ∈ r, Stark E C g) : Breit c L K u T C := by
  obtain ⟨f,a,b,g,h,hg,sub,_,farbe⟩ := weg
  let z := marke c L K f
  obtain ⟨A,aa,wa⟩ := groesste z 3
  obtain ⟨Q,qq,wq⟩ := groesste z 4
  have low := stark g hg z _ _ (by intro x; unfold z marke; split <;> decide)
    (muss m h s t sub es farbe) wa wq
  obtain ⟨A',a1,a2,a3⟩ := h.zeuge s t aa L
  obtain ⟨Q',q1,q2,q3⟩ := h.zeuge s t qq L
  refine ⟨A',Q',a1,q1,a2,q2,?_⟩
  rw [a3,q3]
  unfold z at low
  omega

end ZL.Acht.Mehr
