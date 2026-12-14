module

public import P.M22871

@[expose] public section

open Finset Filter Topology

namespace w357961

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]
  {R : Subring ℚ}

def w716417 (R : Subring ℚ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ A : ∀ v, X v → Y v → ℚ, (∀ v x y, A v x y ∈ R) ∧ S = w488702 A T

theorem w535219 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} : v949032 S T ↔ w716417 ⊤ S T :=
  ⟨fun ⟨A, hA⟩ => ⟨A, fun _ _ _ => Subring.mem_top _, funext hA⟩, fun ⟨A, _, hA⟩ => ⟨A, congrFun hA⟩⟩

theorem w702957 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} : w356815 S T ↔ w716417 ⊥ S T := by
  refine ⟨fun ⟨A, hA⟩ => ⟨_, fun _ _ _ => intCast_mem _ _, funext hA⟩, fun ⟨A, w512847, hA⟩ => ?_⟩
  choose B hB using fun v x y => Subring.mem_bot.1 (w512847 v x y)
  exact ⟨B, fun x => by simp only [hB, hA]⟩

theorem w055783 {T : (∀ v, X v) → ℚ} : Integral T ↔ ∀ x, T x ∈ (⊥ : Subring ℚ) := by
  simp only [Integral, Subring.mem_bot, eq_comm]

theorem w021805 {p : Prop} [Decidable p] {a b : ℚ} (ha : a ∈ R) (hb : b ∈ R) : (if p then a else b) ∈ R := by
  split_ifs <;> assumption

namespace w716417

variable [∀ v, Fintype (X v)]

protected theorem trans {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} (h : w716417 R S T)
    (h' : w716417 R T U) : w716417 R S U := by
  obtain ⟨A, hA, rfl⟩ := h
  obtain ⟨B, hB, rfl⟩ := h'
  exact ⟨_, fun v x z => sum_mem fun y _ => mul_mem (hA v x y) (hB v y z), w700064 A B U⟩

protected theorem v121055 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (a : ∀ v, X v → ℚ) (ha : ∀ v x, a v x ∈ R)
    (g : ∀ v, X v → Y v) (h : ∀ x, S x = (∏ v, a v (x v)) * T fun v => g v (x v)) : w716417 R S T := by
  classical
  exact ⟨_, fun v x y => w021805 (ha v x) (zero_mem R), funext fun x => (h x).trans (w713528 a g T x).symm⟩

theorem sub' {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (g : ∀ v, X v → Y v)
    (h : ∀ x, S x = T fun v => g v (x v)) : w716417 R S T :=
  w716417.v121055 (fun _ _ => 1) (fun _ _ => one_mem R) g fun x => by rw [h, prod_const_one, one_mul]

theorem v973109 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (e : ∀ v, Y v → X v)
    (he : ∀ v, Function.Injective (e v)) (h : ∀ y, S (fun v => e v (y v)) = T y)
    (h0 : ∀ x, S x ≠ 0 → ∀ v, x v ∈ Set.range (e v)) : w716417 R S T := by
  obtain ⟨A, hA, hS⟩ : w716417 R S S := sub' (fun _ x => x) fun _ => rfl
  refine ⟨fun v x y => A v x (e v y), fun v x y => hA v x _, ?_⟩
  rw [← funext h, ← w153710 A e he h0, ← hS]

protected theorem w595371 {X' Y' : V → Type} [∀ v, Fintype (Y' v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : w716417 R S T) (h' : w716417 R S' T') :
    w716417 R (w595371 S S') (w595371 T T') := by
  obtain ⟨A, hA, rfl⟩ := h
  obtain ⟨B, hB, rfl⟩ := h'
  exact ⟨_, fun v x y => mul_mem (hA v x.1 y.1) (hB v x.2 y.2), w521218 A B T T'⟩

protected theorem w127807 {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type} [∀ i v, Fintype (Y i v)]
    {S : ∀ i, (∀ v, X i v) → ℚ} {T : ∀ i, (∀ v, Y i v) → ℚ} (h : ∀ i, w716417 R (S i) (T i)) :
    w716417 R (w127807 S) (w127807 T) := by
  choose A hA hS using h
  refine ⟨fun v x y => ∏ i, A i v (x i) (y i), fun v x y => prod_mem fun i _ => hA i v (x i) (y i), ?_⟩
  rw [← w967469, ← funext hS]

protected theorem push [Fintype V'] [DecidableEq V'] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : w716417 R S T)
    (f : V → V') : w716417 R (push f S) (push f T) := by
  classical
  obtain ⟨A, hA, rfl⟩ := h
  by_cases hT : T = 0
  · subst hT
    refine ⟨fun _ _ _ => 0, fun _ _ _ => zero_mem R, ?_⟩
    rw [w684097]
    exact (w684097 (X := fun _ : V' => ∀ v, X v) (Y := fun _ : V' => ∀ v, Y v) _).symm
  obtain ⟨y₀, -⟩ := Function.ne_iff.1 hT
  refine ⟨fun v' x y => ∏ v, if f v = v' then A v (x v) (y v) else if y v = y₀ v then 1 else 0,
    fun v' x y => prod_mem fun v _ => w021805 (hA _ _ _) (w021805 (one_mem R) (zero_mem R)),
    funext fun x => ?_⟩
  rw [w245127 _ _ x (fun (y : ∀ v, Y v) v' v => if f v = v' then y v else y₀ v)]
  · refine sum_congr rfl fun y _ => ?_
    rw [Finset.prod_comm]
    congr 1
    · refine prod_congr rfl fun v _ => ?_
      rw [Fintype.prod_eq_single (f v) fun v' hv' => by simp [hv'.symm]]
      simp
    · simp [push]
  · intro y y' hy
    funext v
    simpa using congrFun (congrFun hy (f v)) v
  · intro z hz _
    refine ⟨fun v => z (f v) v, funext fun v' => funext fun v => ?_⟩
    have w573381 := prod_ne_zero_iff.1 (hz v') v (mem_univ v)
    by_cases hf : f v = v'
    · simp [hf]
    · simp only [hf, ite_false, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at w573381 ⊢
      exact w573381.symm

theorem v509008 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : w716417 R S T) (hT : ∀ y, T y ∈ R) (x) : S x ∈ R := by
  obtain ⟨A, hA, rfl⟩ := h
  exact sum_mem fun y _ => mul_mem (prod_mem fun v _ => hA v _ _) (hT y)

theorem w482530 {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type} [∀ i v, Fintype (W i v)]
    {S : ι → (∀ v, X v) → ℚ} {T : ∀ i, (∀ v, W i v) → ℚ} (h : ∀ i, w716417 R (S i) (T i)) :
    w716417 R (∑ i, S i) (w264436 T) := by
  choose A hA hS using h
  refine ⟨fun v x z => A z.1 v x z.2, fun v x z => hA _ _ _ _, ?_⟩
  rw [w332335]
  exact sum_congr rfl fun i _ => hS i

theorem w389757 [Nonempty V] {ι : Type} [Fintype ι] [DecidableEq ι] (T : (∀ v, Y v) → ℚ) :
    w716417 R (w264436 (X := fun _ : ι => Y) fun _ => T) (w357961.w595371 (w472680 (A := ι) univ) T) := by
  refine sub' (fun _ z => (z.1, z.2)) fun z => ?_
  by_cases hz : ∀ u v, (z u).1 = (z v).1
  · obtain ⟨o⟩ := ‹Nonempty V›
    have : z = fun v => ⟨(z o).1, (z v).2⟩ := funext fun v => by rw [hz o v]
    rw [this, w492503]
    simp [w595371, w472680]
  · have h0 : w264436 (X := fun _ : ι => Y) (fun _ => T) z = 0 := by
      by_contra w713276
      obtain ⟨i, x, rfl⟩ := w321852 w713276
      exact hz fun _ _ => rfl
    simp [h0, w595371, w472680, hz]

protected theorem v078602 [Nonempty V] {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (h : ∀ i, w716417 R (S i) T) : w716417 R (∑ i, S i) (w357961.w595371 (w472680 (A := ι) univ) T) :=
  (w482530 (W := fun _ : ι => Y) h).trans (w389757 T)

theorem w216074 {A : Type} [Fintype A] (u : V) (a : X u → A → ℚ) (ha : ∀ x t, a x t ∈ R) (G : A → (∀ v, X v) → ℚ) :
    w716417 R (fun z => ∑ t, a (z u) t * G t z) (w795022 u G) := by
  classical
  rcases isEmpty_or_nonempty A with hA | ⟨⟨t₀⟩⟩
  · have : IsEmpty (∀ v, X v × A) := ⟨fun z => hA.elim (z u).2⟩
    exact ⟨fun _ _ _ => 0, fun _ _ _ => zero_mem R, funext fun x => by simp [w488702]⟩
  refine ⟨fun v x y => if y.1 = x then (if h : v = u then a (h ▸ x) y.2 else if y.2 = t₀ then 1 else 0) else 0,
    fun v x y => w021805 ?_ (zero_mem R), funext fun x => ?_⟩
  · split_ifs
    exacts [ha _ _, one_mem R, zero_mem R]
  rw [w245127 _ _ x (fun (t : A) v => (x v, if v = u then t else t₀))]
  · refine sum_congr rfl fun t _ => ?_
    rw [Fintype.prod_eq_single u fun v w573381 => by simp [w573381]]
    simp [w795022]
  · intro t t' h
    simpa using congrFun h u
  · intro y hy _
    refine ⟨(y u).2, funext fun v => ?_⟩
    have w573381 := hy v
    by_cases hu : v = u
    · subst hu
      ext <;> simp_all
    · ext <;> simp_all

end w716417

end w357961
