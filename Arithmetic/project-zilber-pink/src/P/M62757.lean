import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import P.M54600
import P.M71333

noncomputable section
namespace w439130.v819083
open NumberField Matrix w439130.V w439130.V.w618655 w439130.v274497.w434779
open w439130.v274497 (w868657 order)

namespace w596160
variable {F σ ι ι' : Type} [Field F] [Fintype σ] [DecidableEq σ]

def w928602 (x : ι → F) (v : σ → ι → F) (I : σ → ι) : Matrix σ σ F :=
  Matrix.of fun s t => v s (I t) / x (I t)

theorem w907872 (x : ι → F) (v : σ → ι → F) (I : σ → ι) :
    (w928602 x v I).det = w015344 x v I := rfl

theorem w867504 {x : ι → F} {v : σ → ι → F} {I : σ → ι} (hj : w015344 x v I ≠ 0) (t : σ) :
    x (I t) ≠ 0 := by
  intro ht
  apply hj
  refine Matrix.det_eq_zero_of_column_eq_zero t fun s => ?_
  simp [ht]

omit [DecidableEq σ] in
theorem w929101 {x : ι → F} {v : σ → ι → F} {x' : ι' → F} {v' : σ → ι' → F} {f : ι → ι'}
    (hf : ∀ l, x l ≠ 0 → x' (f l) = x l ∧ ∀ s, v' s (f l) = v s l) {I : σ → ι}
    (hx : ∀ t, x (I t) ≠ 0) (C : Matrix σ σ F) (a t : σ) :
    (C * Matrix.of v') a (f (I t)) / x' (f (I t)) = (C * w928602 x v I) a t := by
  obtain ⟨h1, h2⟩ := hf _ (hx t)
  simp only [Matrix.mul_apply, Matrix.of_apply, w928602, h1, h2, Finset.sum_div, mul_div_assoc]

variable {x : ι → F} {v : σ → ι → F} {x' : ι' → F} {v' : σ → ι' → F} {f : ι → ι'} {I : σ → ι}

theorem w526877 (w : AbsoluteValue F ℝ) (hf : ∀ l, x l ≠ 0 → x' (f l) = x l ∧ ∀ s, v' s (f l) = v s l)
    (hj : w015344 x v I ≠ 0) (C : Matrix σ σ F) (hC : C.det ≠ 0) (hb : ∀ a l, w ((C * Matrix.of v') a l / x' l) ≤ 1) :
    Real.log (w (w015344 x v I)) - (Fintype.card σ : ℝ) ^ 2 ≤ -Real.log (w C.det) := by
  set n := Fintype.card σ
  have hM : ∀ a t, w ((C * w928602 x v I) a t) ≤ 1 := fun a t => by
    rw [← w929101 hf (w867504 hj) C a t]
    exact hb _ _
  have w557112 := Matrix.det_le hM
  rw [Matrix.det_mul, w907872, one_pow, nsmul_eq_mul, mul_one, map_mul] at w557112
  have hfac : (n.factorial : ℝ) ≤ Real.exp ((n : ℝ) ^ 2) := by
    calc (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
      _ ≤ Real.exp (n : ℝ) ^ n := by
          gcongr
          linarith [Real.add_one_le_exp (n : ℝ)]
      _ = Real.exp ((n : ℝ) ^ 2) := by rw [← Real.exp_nat_mul, sq]
  have w463900 := (Real.log_le_iff_le_exp (mul_pos (w.pos hC) (w.pos hj))).2 (w557112.trans hfac)
  rw [Real.log_mul (w.pos hC).ne' (w.pos hj).ne'] at w463900
  linarith

open Classical in
theorem v598742 [NumberField F] (hR : w564828.v879065.w623690) (w : FinitePlace F)
    (hf : ∀ l, x l ≠ 0 → x' (f l) = x l ∧ ∀ s, v' s (f l) = v s l) (hj : w015344 x v I ≠ 0) (C : Matrix σ σ F)
    (hC : C.det ≠ 0) (hL : ∀ a, w868657 w x' ((C * Matrix.of v') a)) :
    Real.log (w (w015344 x v I)) - (if ∃ t, w (x (I t)) ≠ 1 then w724445 w else 0) ≤ -Real.log (w C.det) := by
  have hx := w867504 hj
  choose c hc using hL
  set g : σ → F := fun t => (order w (x (I t)) : F)
  set R : ℝ := if ∃ t, w (x (I t)) ≠ 1 then (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) else 1
  have hA : ∀ a t, w ((C * w928602 x v I - vecMulVec c g) a t) ≤ 1 := fun a t => by
    have h := (hc a).2 (f (I t))
    rwa [w929101 hf hx C a t, (hf _ (hx t)).1] at h
  have hR1 : 1 ≤ R := by
    simp only [R]
    split_ifs
    exacts [Nat.one_le_cast.2 (HeightOneSpectrum.one_lt_absNorm _).le, le_rfl]
  have hg : ∀ a t, w (c a * g t) ≤ R := fun a t => by
    by_cases h : ∃ t, w (x (I t)) ≠ 1
    · simp only [R, h, ↓reduceIte, map_mul]
      exact (mul_le_of_le_one_right (apply_nonneg _ _) (w562421 w _)).trans (hc a).1
    · have e := w105172 w (hx t)
      rw [not_not.1 fun h' => h ⟨t, h'⟩, Real.log_one, eq_comm, neg_eq_zero] at e
      have h0 : g t = 0 := Int.cast_eq_zero.2 (Int.cast_eq_zero.1 ((mul_eq_zero.1 e).resolve_right (w719291 w).ne'))
      rw [h0, mul_zero, map_zero]
      exact zero_le_one.trans hR1
  set e := Fintype.equivFin σ
  have key := hR F w.1 _ (reindex e e (C * w928602 x v I - vecMulVec c g)) (c ∘ e.symm) (g ∘ e.symm) R
    (FinitePlace.add_le w) hR1 (fun a k => hA _ _) (fun a k => hg _ _)
  have heq : reindex e e (C * w928602 x v I - vecMulVec c g) + vecMulVec (c ∘ e.symm) (g ∘ e.symm) =
      reindex e e (C * w928602 x v I) := by
    ext a k
    simp [vecMulVec_apply]
  rw [heq, det_reindex_self, det_mul, w907872, map_mul] at key
  have w463900 := Real.log_le_log (mul_pos (w.1.pos hC) (w.1.pos hj)) key
  rw [Real.log_mul (w.1.pos hC).ne' (w.1.pos hj).ne'] at w463900
  have hR' : Real.log R = if ∃ t, w (x (I t)) ≠ 1 then w724445 w else 0 := by
    simp only [R]
    split_ifs
    exacts [rfl, Real.log_one]
  rw [← hR']
  change Real.log (w C.det) + Real.log (w (w015344 x v I)) ≤ _ at w463900
  linarith

end w596160

open w596160 Classical in
theorem w842784 : w596160 := by
  intro hR F σ ι ι' _ _ _ _ _ x v x' v' f a b hf ha hb
  set T : FinitePlace F → ℝ := fun w => Real.log (w (w015344 x v (b w))) -
    if ∃ i, w (x (b w i)) ≠ 1 then w724445 w else 0 with hT
  have hfin : (Function.support T).Finite :=
    ((Set.finite_iUnion fun I : σ → ι => w941083 (w015344 x v I)).union
      (Set.finite_iUnion fun l => w941083 (x l))).subset fun w hw => by
      by_contra hnot
      simp only [Set.mem_union, Set.mem_iUnion, Function.mem_support, not_or, not_exists, not_not] at hnot
      have h2 : ¬ ∃ i, w (x (b w i)) ≠ 1 := fun ⟨i, hi⟩ =>
        hi (Real.eq_one_of_pos_of_log_eq_zero (w.1.pos (w867504 (hb w) i)) (hnot.2 _))
      exact hw (by simp only [hT, hnot.1, h2, ↓reduceIte, sub_zero])
  refine ⟨hfin.toFinset, T, fun w => Real.log (w (w015344 x v (a w))) - (Fintype.card σ : ℝ) ^ 2,
    fun w hw => by simpa using hw, ?_, fun C hC =>
      ⟨fun w => v598742 hR w hf (hb w) C hC, fun w => w526877 w.1 hf (ha w) C hC⟩⟩
  have hsum : w449595 (w015344 x v) (fun I s => x (I s)) a b =
      ∑ w : InfinitePlace F, w.mult * Real.log (w (w015344 x v (a w))) + ∑ w ∈ hfin.toFinset, T w := by
    rw [← finsum_eq_sum T hfin, w449595]
    exact congrArg _ (finsum_congr fun w => by simp only [hT, w724445]; congr)
  rw [mul_sub, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Module.finrank_pos.ne'), hsum]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  linarith

end w439130.v819083
