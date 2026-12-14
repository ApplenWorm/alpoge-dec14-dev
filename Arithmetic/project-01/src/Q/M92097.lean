module
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Q.M17382
public import Q.M58372
public import Q.M64183
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace w451774.w207321
open Finset Filter Topology v921748
variable {K : Type} [Field K] {Z : Type} {D : Z → Z → ℝ}

lemma v609327 (h : Spec K Z D) : ∃ (Y : Type) (E : Y → Y → ℝ) (i : Z → Y) (m : Z → Z → ℝ → Y), Spec K Y E ∧
    (∀ u v, E (i u) (i v) = D u v) ∧ (∀ x y, ∀ r ∈ Set.Icc (0:ℝ) 1, M.v445937 E (i x) (i y) r (m x y r)) ∧
    ∀ x y, ∀ r ∈ Set.Icc (0:ℝ) 1, ∀ r' ∈ Set.Icc (0:ℝ) 1, E (m x y r) (m x y r') = |r - r'| * D x y := by
  have I := w453991 K
  obtain ⟨Y, E, i, m, w512847, hi, m1, w066881, -⟩ := I.sat h
  refine ⟨Y, E, i, m, w512847, hi, m1, fun x v r hr r' hr' => le_antisymm (w066881 x v r hr r' hr') ?_⟩
  have a1 := (m1 x v r hr).1; have a2 := (m1 x v r' hr').1
  rw [hi] at a1 a2
  rw [← abs_of_nonneg (I.o153732 h x v), ← abs_mul, abs_le]
  constructor <;> linarith [I.w881442 w512847 (i x) (m x v r) (m x v r'), I.w881442 w512847 (i x) (m x v r') (m x v r),
    I.comm w512847 (m x v r) (m x v r')]

lemma cat (h : Spec K Z D) {x v r c} (hr : r ∈ Set.Icc (0:ℝ) 1) (e : M.v445937 D x v r c) (z) :
    D c z ^ 2 ≤ (1 - r) * D x z ^ 2 + r * D v z ^ 2 - r * (1 - r) * D x v ^ 2 := by
  have I := w453991 K
  rcases (I.o153732 h x v).eq_or_lt with w702372 | w702372
  · rw [M.v445937, ← w702372, mul_zero, mul_zero] at e
    have a := pow_le_pow_left₀ (I.o153732 h ..) ((I.w881442 h c x z).trans_eq (by rw [I.comm h c, e.1, zero_add])) 2
    have b := pow_le_pow_left₀ (I.o153732 h ..) ((I.w881442 h c v z).trans_eq (by rw [e.2, zero_add])) 2
    rw [← w702372]; nlinarith [hr.1, hr.2]
  obtain ⟨Y, E, i, m, hY, hi, m1, w066881⟩ := v609327 h
  have eq : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ c, M.v445937 D x v s c → E (m x v s) (i z) = D c z := fun s hs c e => by
    have := I.v584265 hY (c := i c) (by simpa only [M.v445937, hi] using e) (m1 x v s hs)
    linarith [hi c z, I.w881442 hY (i c) (m x v s) (i z), I.w881442 hY (m x v s) (i c) (i z), I.comm hY (i c) (m x v s)]
  have w130284 : ContinuousOn (fun s => E (m x v s) (i z)) (Set.Icc 0 1) :=
    (LipschitzOnWith.of_le_add_mul' (D x v) fun s a t b => by
      rw [Real.dist_eq, mul_comm, ← w066881 x v s a t b, add_comm]; exact I.w881442 hY ..).continuousOn
  refine le_of_forall_pos_le_add fun ε ε0 => ?_
  obtain ⟨s, a, w382937⟩ := isCompact_Icc.exists_isMaxOn ⟨r, hr⟩ ((w130284.pow 2).add (g := fun s => s * (1 - s) *
    (D x v ^ 2 - ε) - (1 - s) * D x z ^ 2 - s * D v z ^ 2) (by fun_prop))
  rw [isMaxOn_iff] at w382937
  simp only [Pi.add_apply, Pi.pow_apply] at w382937
  have k := w382937 r hr
  rw [eq r hr c e] at k
  have : r * (1 - r) * ε ≤ ε := mul_le_of_le_one_left ε0.le (by linarith [hr.2, sq_nonneg r])
  rcases a.1.eq_or_lt with rfl | s0
  · rw [eq 0 a x (by simp [M.v445937, I.self h])] at k; linarith
  rcases a.2.eq_or_lt with rfl | s1
  · rw [eq 1 a v (by simp [M.v445937, I.self h])] at k; linarith
  obtain ⟨σ, w118748, H⟩ : ∃ σ, 0 < σ ∧ ∀ t ∈ Set.Icc (-1:ℝ) 2, s + t * σ ∈ Set.Icc (0:ℝ) 1 := by
    have := mul_pos s0 (sub_pos.2 s1)
    exact ⟨s * (1 - s) / 2, by positivity, fun t b => ⟨by nlinarith [b.1], by nlinarith [b.2]⟩⟩
  have := w608327 hY (γ := fun t => m x v (s + t * σ)) (mul_pos w118748 w702372) (fun s a t b => by
    rw [w066881 _ _ _ (H s a) _ (H t b), add_sub_add_left_eq_sub, ← sub_mul, abs_mul, abs_of_pos w118748, mul_assoc]) (i z)
  rw [zero_mul, add_zero] at this
  linarith [w382937 _ (H 1 (by norm_num)), w382937 _ (H (-1) (by norm_num)), mul_pos (mul_pos w118748 w118748) ε0]

end w451774.w207321
