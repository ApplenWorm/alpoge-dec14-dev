module
public import Q.M38425
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

namespace w552359
open Finset Filter
set_option linter.unusedSectionVars false

lemma w216611 {x y C : ℝ} (e : ℕ) (hy : 0 < y)
    (h : ∀ n : ℕ, x ^ n ≤ C * ((n:ℝ) + 1) ^ e * y ^ n) : x ≤ y := by
  by_contra! hxy
  have hr := (one_lt_div hy).2 hxy
  have hr0 := zero_lt_one.trans hr
  refine absurd (ge_of_tendsto' (((tendsto_pow_const_div_const_pow_of_one_lt e hr).comp
    (tendsto_add_atTop_nat 1)).const_mul (C * (x / y))) fun n => (?_ : (1:ℝ) ≤ _)) (by norm_num)
  have h' := (div_le_iff₀ (pow_pos hy n)).2 (h n)
  simp only [Function.comp]
  rw [mul_div_assoc', le_div_iff₀ (pow_pos hr0 _), one_mul, pow_succ', div_pow]
  push_cast
  linarith [mul_le_mul_of_nonneg_left h' hr0.le]

variable {K V X Y Z : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
  [Fintype Z] [Inhabited V] {φ : w662671 K V → ℝ}

noncomputable def w317477 (K X : Type) [Field K] (u v w : V) (x : V → X) : K :=
  v777704 (x u = x v ∧ x u = x w)

noncomputable def g (φ : w662671 K V → ℝ) (u v w : V) : ℝ :=
  Real.log (φ (w482155 (w317477 K Bool u v w))) / Real.log 2
noncomputable def d (φ : w662671 K V → ℝ) (u v : V) : ℝ := g φ u v v

lemma w467740.w106685 (h : w467740 φ) (hc : Fintype.card X ≤ Fintype.card Y) (u v w) :
    φ (w482155 (w317477 K X u v w)) ≤ φ (w482155 (w317477 K Y u v w)) := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  exact h.v121055 (fun _ => f) fun x => by simp [w317477]

lemma w467740.w989186 (h : w467740 φ) (n u v w) :
    φ (w482155 (w317477 K (Fin n → X) u v w)) = φ (w482155 (w317477 K X u v w)) ^ n := by
  rw [← h.pow]
  congr
  funext z
  simp only [w857491, w317477, w781523, funext_iff, forall_and]

lemma w467740.w214152 (h : w467740 φ) [Nonempty X] (u v w) : 1 ≤ φ (w482155 (w317477 K X u v w)) :=
  h.v207317 _ (fun _ => Classical.arbitrary X) (by simp [w317477])

lemma w467740.v881741 (h : w467740 φ) (u v w) : 0 ≤ g φ u v w :=
  div_nonneg (Real.log_nonneg (h.w214152 (X := Bool) u v w)) (by positivity)
lemma w467740.w147118 (h : w467740 φ) (u v) : 0 ≤ d φ u v := h.v881741 u v v

lemma w467740.w807288 (h : w467740 φ) (u v w) : φ (w482155 (w317477 K Bool u v w)) = 2 ^ g φ u v w :=
  (Real.rpow_logb two_pos (by norm_num) (by linarith [h.w214152 (X := Bool) u v w])).symm

private lemma w742869 {a b c : ℝ} {N : ℕ} (hN : N ≠ 0) (hb : 0 < b) (hc : 0 ≤ c)
    (ha : ∀ n k : ℕ, N ^ n ≤ 2 ^ k → a ^ n ≤ c ^ k)
    (hb' : ∀ n k : ℕ, 2 ^ k ≤ N ^ n → c ^ k ≤ b ^ n) : a ≤ b :=
  w216611 0 hb fun n => by
    simpa using (ha n _ (Nat.lt_pow_succ_log_self one_lt_two _).le).trans ((pow_succ' c _).trans_le
      (mul_le_mul_of_nonneg_left (hb' n _ (Nat.pow_log_le_self 2 (pow_ne_zero n hN))) hc))

lemma w467740.w546453 (h : w467740 φ) [Nonempty X] (u v w) :
    φ (w482155 (w317477 K X u v w)) = (Fintype.card X : ℝ) ^ g φ u v w := by
  have m {Y Z : Type} [Fintype Y] [Fintype Z] (hc : Fintype.card Y ≤ Fintype.card Z) :=
    And.intro (h.w106685 hc u v w)
      (Real.rpow_le_rpow (by positivity) (Nat.cast_le.2 hc) (h.v881741 u v w))
  have p (n k : ℕ) := m (Y := Fin k → Bool) (Z := Fin n → X)
  have q (n k : ℕ) := m (Y := Fin n → X) (Z := Fin k → Bool)
  simp [h.w989186, h.w807288, ← Real.rpow_pow_comm, imp_and, forall_and] at p q
  exact le_antisymm
    (w742869 Fintype.card_ne_zero (Real.rpow_pos_of_pos (Nat.cast_pos.2 Fintype.card_pos) _)
      (by positivity) q.1 p.2)
    (w742869 Fintype.card_ne_zero (zero_lt_one.trans_le (h.w214152 u v w)) (by positivity)
      q.2 p.1)

lemma w467740.w101718 (h : w467740 φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (u v w) :
    φ (w482155 (w317477 K X u v w)) ≤ 2 ^ (r * g φ u v w) := by
  cases isEmpty_or_nonempty X
  · rw [show w317477 K X u v w = 0 from funext fun x => isEmptyElim (x default), h.zero]
    positivity
  · rw [h.w546453, Real.rpow_mul zero_le_two]
    exact Real.rpow_le_rpow (by positivity) hr (h.v881741 u v w)

lemma w467740.w348379 (h : w467740 φ) {r : ℝ} (hr : 2 ^ r ≤ (Fintype.card X : ℝ)) (u v w) :
    2 ^ (r * g φ u v w) ≤ φ (w482155 (w317477 K X u v w)) := by
  have : Nonempty X :=
    Fintype.card_pos_iff.1 (by exact_mod_cast (Real.rpow_pos_of_pos two_pos r).trans_le hr)
  rw [h.w546453, Real.rpow_mul zero_le_two]
  exact Real.rpow_le_rpow (by positivity) hr (h.v881741 u v w)

lemma w900100 {a b : ℝ} (h : (2:ℝ) ^ a ≤ 2 ^ b) : a ≤ b :=
  (Real.rpow_le_rpow_left_iff one_lt_two).1 h

lemma v949032.move (u v : V) (G : X → (V → Y) → K) : v949032 (w795022 u G) (w595371 (w317477 K X u v v) (w795022 v G)) := by
  rcases eq_or_ne u v with rfl | huv
  · exact v949032.sub' (fun _ p => (p.1, p)) fun z => by simp [w595371, w795022, w317477]
  · exact (v949032.w585529 v (fun _ _ => 1) (G := fun t z => v777704 ((z u).1 = t) * G t fun w => (z w).2)
      fun z => by simp [w795022]).trans
      (v949032.sub' (fun w p => (if w = u then p.2.1 else p.1, p.1, p.2.2)) fun z => by
        simp [w795022, w595371, w317477, Ne.symm huv])

lemma w467740.move (h : w467740 φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (u v : V)
    (G : X → (V → Y) → K) : φ (w482155 (w795022 u G)) ≤ 2 ^ (r * d φ u v) * φ (w482155 (w795022 v G)) :=
  (h.v163401 (v949032.move u v G)).trans <| (h.mul' _ _).trans_le <|
    mul_le_mul_of_nonneg_right (h.w101718 hr u v v) (h.v479103 _)

lemma v866139 (u v) : d φ u v = d φ v u := by
  unfold d g w317477
  simp only [and_self, eq_comm]

lemma w467740.w471543 (h : w467740 φ) (u) : d φ u u = 0 := by
  simp [d, g, le_antisymm ((h.v121055 (fun _ => @id Bool) fun x => by simp [w317477]).trans
    (h.w033326 u fun _ : Bool => (1:K))) (h.w214152 (X := Bool) u u u)]

lemma w467740.w217815 (h : w467740 φ) (u v) : d φ u v ≤ 1 := by
  have := h.v812981 (G := w317477 K Bool u v v)
    (fun b x => v777704 (x u = b) * v777704 (x v = b))
    (fun x => by simp only [w317477, Fintype.sum_bool]; cases x u <;> cases x v <;> simp)
    fun b => (h.v163401 (v949032.v807956 u (fun t => v777704 (t = b)) (fun _ t => t) fun x => rfl)).trans
      (h.w033326 v fun t : Bool => v777704 (t = b))
  exact w900100 ((h.w807288 u v v).symm.trans_le (by simpa using this))

lemma w467740.w881442 (h : w467740 φ) (u v w) : d φ u w ≤ d φ u v + d φ v w := by
  let G (s : Bool) (z : V → Bool) : K := v777704 (s = z w)
  have h2 : φ (w482155 (w795022 v G)) ≤ 2 ^ d φ v w := by
    rcases eq_or_ne v w with rfl | hvw
    · rw [h.w471543, Real.rpow_zero]; exact h.w033326 v fun p : Bool × Bool => v777704 (p.1 = p.2)
    · exact (h.v121055 (fun t p => if t = v then p.1 else p.2) fun z => by
        simp [w317477, w795022, G, Ne.symm hvw]).trans (h.w807288 v w w).le
  refine w900100 ((h.w807288 u w w).symm.trans_le ?_)
  rw [Real.rpow_add two_pos]
  exact ((h.v121055 (fun _ b => (b, b)) fun x => by simp [w317477, w795022, G]).trans
    (h.move (r := 1) (by simp) u v G)).trans (by rw [one_mul]; gcongr)

lemma w467740.v301926 (h : w467740 φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (p q : V) (a b : Y → X → K) :
    φ (w482155 fun z : V → Y => ∑ i, a (z p) i * b (z q) i) ≤ 2 ^ (r * d φ p q) :=
  (h.v163401 (v949032.w216074 p a fun t z => b (z q) t)).trans ((h.move hr p q _).trans
    (mul_le_of_le_one_right (by positivity) (h.w033326 q fun pr : X × Y => b pr.2 pr.1)))

end w552359
