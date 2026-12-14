module
public import Q.M38425
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

namespace w552359
open Finset Filter
set_option linter.unusedSectionVars false

lemma w216611 {x y C : ℝ} (e : ℕ) (hy : 0 < y)
    (h : ∀ n : ℕ, x ^ n ≤ C * ((n:ℝ) + 1) ^ e * y ^ n) : x ≤ y := by
  by_contra hc
  have hr : 1 < x / y := (one_lt_div hy).2 (not_le.1 hc)
  have := ((tendsto_pow_const_div_const_pow_of_one_lt e hr).comp
    (tendsto_add_atTop_nat 1)).const_mul (C * (x / y))
  rw [mul_zero] at this
  refine absurd (ge_of_tendsto' (b := 1) this fun n => ?_) (by norm_num)
  have hx : 0 < x := hy.trans (not_le.1 hc)
  simp only [Function.comp, Nat.cast_add, Nat.cast_one]
  rw [mul_div_assoc', one_le_div (by positivity), pow_succ, mul_right_comm, div_pow]
  gcongr
  rw [div_le_iff₀ (by positivity)]; exact h n

variable {K V X Y Z : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y] [Fintype Z]
  [Inhabited V] {φ : w662671 K V → ℝ}

noncomputable def w317477 (K X : Type) [Field K] (u v w : V) (x : V → X) : K :=
  v777704 (x u = x v ∧ x u = x w)

noncomputable def g (φ : w662671 K V → ℝ) (u v w : V) : ℝ :=
  Real.log (φ (w482155 (w317477 K Bool u v w))) / Real.log 2
noncomputable def d (φ : w662671 K V → ℝ) (u v : V) : ℝ := g φ u v v

lemma w467740.w106685 (h : w467740 φ) (hc : Fintype.card X ≤ Fintype.card Y) (u v w) :
    φ (w482155 (w317477 K X u v w)) ≤ φ (w482155 (w317477 K Y u v w)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  exact h.v163401 (v949032.sub' (fun _ => e) fun x => by simp [w317477])

lemma w467740.w989186 (h : w467740 φ) (n u v w) :
    φ (w482155 (w317477 K (Fin n → X) u v w)) = φ (w482155 (w317477 K X u v w)) ^ n := by
  rw [← h.pow]; congr 2; ext z
  simp [w317477, w857491, w781523, funext_iff, forall_and]

lemma w467740.w214152 (h : w467740 φ) [Nonempty X] (u v w) : 1 ≤ φ (w482155 (w317477 K X u v w)) :=
  h.v207317 _ (fun _ => Classical.arbitrary X) (by simp [w317477])

lemma w467740.v881741 (h : w467740 φ) (u v w) : 0 ≤ g φ u v w :=
  div_nonneg (Real.log_nonneg (h.w214152 u v w)) (Real.log_nonneg one_le_two)
lemma w467740.w147118 (h : w467740 φ) (u v) : 0 ≤ d φ u v := h.v881741 ..

lemma w467740.w807288 (h : w467740 φ) (u v w) : φ (w482155 (w317477 K Bool u v w)) = 2 ^ g φ u v w := by
  rw [g, Real.rpow_def_of_pos two_pos, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne',
    Real.exp_log (one_pos.trans_le (h.w214152 u v w))]

lemma w467740.w546453 (h : w467740 φ) [Nonempty X] (u v w) :
    φ (w482155 (w317477 K X u v w)) = (Fintype.card X : ℝ) ^ g φ u v w := by
  have hq : 0 < Fintype.card X := Fintype.card_pos
  have hg := h.v881741 u v w
  have e : ∀ (a : ℝ) (n : ℕ), 0 ≤ a → (a ^ g φ u v w) ^ n = (a ^ n) ^ g φ u v w := fun a n ha => by
    rw [← Real.rpow_mul_natCast ha, ← Real.rpow_natCast_mul ha, mul_comm]
  refine le_antisymm (w216611 (C := 2 ^ g φ u v w) 0 (by positivity) fun n => ?_)
    (w216611 (C := 2 ^ g φ u v w) 0 (one_pos.trans_le (h.w214152 u v w)) fun n => ?_)
  all_goals
    have h1 := Nat.pow_log_le_self 2 (pow_pos hq n).ne'
    have h2 := (Nat.lt_pow_succ_log_self one_lt_two (Fintype.card X ^ n)).le
    generalize Nat.log 2 _ = k at h1 h2
    rw [← h.w989186, pow_zero, mul_one, e _ _ (by positivity)]
  · refine (h.w106685 (Y := Fin (k + 1) → Bool) (by simpa using h2) u v w).trans ?_
    rw [h.w989186, h.w807288, pow_succ', e _ _ two_pos.le]
    gcongr; exact_mod_cast h1
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (h.w106685 (X := Fin k → Bool) (by simpa using h1) u v w) (by positivity))
    rw [h.w989186, h.w807288, ← pow_succ', e _ _ two_pos.le]
    gcongr; exact_mod_cast h2

lemma w467740.w101718 (h : w467740 φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (u v w) :
    φ (w482155 (w317477 K X u v w)) ≤ 2 ^ (r * g φ u v w) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · rw [Subsingleton.elim (w317477 K X u v w) 0, h.zero]; positivity
  · rw [h.w546453, Real.rpow_mul two_pos.le]
    exact Real.rpow_le_rpow (by positivity) hr (h.v881741 ..)

lemma w467740.w348379 (h : w467740 φ) {r : ℝ} (hr : 2 ^ r ≤ (Fintype.card X : ℝ)) (u v w) :
    2 ^ (r * g φ u v w) ≤ φ (w482155 (w317477 K X u v w)) := by
  have : Nonempty X := Fintype.card_pos_iff.1 (by
    have : (0:ℝ) < Fintype.card X := lt_of_lt_of_le (by positivity) hr
    exact_mod_cast this)
  rw [h.w546453, Real.rpow_mul two_pos.le]
  exact Real.rpow_le_rpow (by positivity) hr (h.v881741 ..)

lemma w900100 {a b : ℝ} (h : (2:ℝ) ^ a ≤ 2 ^ b) : a ≤ b :=
  (Real.rpow_le_rpow_left_iff one_lt_two).1 h

lemma v949032.move (u v : V) (G : X → (V → Y) → K) : v949032 (w795022 u G) (w595371 (w317477 K X u v v) (w795022 v G)) := by
  classical
  by_cases huv : u = v
  · subst huv
    exact v949032.sub' (fun _ s => (s.1, s)) fun x => by simp [w595371, w317477]
  · refine v949032.trans (T := w795022 v fun (t : X) (z : V → X × Y) =>
      v777704 ((z u).1 = t) * G t fun w => (z w).2) ?_ ?_
    · exact v949032.w585529 v (fun _ _ => (1:K)) fun z => by simp [w795022]
    · exact v949032.sub' (fun w s => (if w = v then s.1 else s.2.1, s.1, s.2.2)) fun x => by
        simp [w595371, w317477, w795022, huv]

lemma w467740.move (h : w467740 φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (u v : V)
    (G : X → (V → Y) → K) : φ (w482155 (w795022 u G)) ≤ 2 ^ (r * d φ u v) * φ (w482155 (w795022 v G)) := by
  refine (h.v163401 (v949032.move u v G)).trans ?_
  rw [h.mul']
  exact mul_le_mul_of_nonneg_right (h.w101718 hr ..) (h.v479103 _)

lemma v866139 (u v) : d φ u v = d φ v u := by
  unfold d g; congr 4; ext x; simp only [w317477]; congr 1; grind

lemma w467740.w471543 (h : w467740 φ) (u) : d φ u u = 0 := by
  refine le_antisymm (w900100 ?_) (h.w147118 ..)
  rw [d, ← h.w807288, Real.rpow_zero]
  convert h.w033326 u fun _ : Bool => (1:K) using 3; ext; simp [w317477]

lemma w467740.w217815 (h : w467740 φ) (u v) : d φ u v ≤ 1 := by
  refine w900100 ?_
  rw [d, ← h.w807288, Real.rpow_one]
  refine (h.v812981 (fun (b : Bool) x => (if x u = b then 1 else 0) * if x v = b then 1 else 0)
    (fun x => ?_) (b := 1) fun b => ?_).trans (by simp)
  · simp only [w317477]; cases x u <;> cases x v <;> simp
  · refine le_trans ?_ (h.w033326 v fun s => if s = b then 1 else 0)
    exact h.v163401 (v949032.v807956 u (fun s => if s = b then 1 else 0) (fun _ s => s) fun x => rfl)

lemma w467740.w881442 (h : w467740 φ) (u v w) : d φ u w ≤ d φ u v + d φ v w := by
  refine w900100 ?_
  have := h.move (X := Bool) (r := 1) (by simp) u v fun s (z : V → Bool) => v777704 (s = z w)
  rw [Real.rpow_add two_pos, d, d, d, ← h.w807288 u w, ← h.w807288 v w]
  refine (h.v163401 (v949032.sub' (fun _ s => (s, s)) fun x => by simp [w317477, w795022])).trans
    (this.trans ?_)
  rw [one_mul, d]
  gcongr
  by_cases w573381 : v = w
  · subst w573381
    exact (h.w033326 v fun s : Bool × Bool => v777704 (s.1 = s.2)).trans (h.w214152 ..)
  · exact h.v163401 (v949032.sub' (fun t s => if t = w then s.2 else s.1) fun x => by
      simp [w317477, w795022, w573381])

lemma w467740.v301926 (h : w467740 φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (p q : V) (a b : Y → X → K) :
    φ (w482155 fun z : V → Y => ∑ i, a (z p) i * b (z q) i) ≤ 2 ^ (r * d φ p q) := by
  refine (h.v163401 (v949032.w216074 p a fun i z => b (z q) i)).trans 
    ((h.move hr p q fun i z => b (z q) i).trans ?_)
  exact mul_le_of_le_one_right (by positivity) (h.w033326 q fun s : X × Y => b s.2 s.1)

end w552359
