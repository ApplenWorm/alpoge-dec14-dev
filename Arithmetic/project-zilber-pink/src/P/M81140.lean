import Mathlib
import P.M65216

namespace v648205.w838313.v821188

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Complex MeasureTheory

open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
private theorem w361983 (w : InfinitePlace K) (φ : K →+* ℂ) (h : InfinitePlace.mk φ = w)
    (x : K) : (φ x).re = (w.embedding x).re := by
  subst h
  rcases embedding_mk_eq φ with h | h
  · rw [h]
  · rw [h, ComplexEmbedding.conjugate_coe_eq, Complex.conj_re]

private theorem w272817 (x : K) :
    ((Algebra.trace ℚ K x : ℚ) : ℝ) = ∑ w : InfinitePlace K, (w.mult : ℝ) * (w.embedding x).re := by
  have h1 : (((Algebra.trace ℚ K x : ℚ) : ℂ)) = ∑ σ : K →ₐ[ℚ] ℂ, σ x := by
    have := trace_eq_sum_embeddings (K := ℚ) (L := K) ℂ (x := x)
    rw [← this]
    simp
  have h2 : ((Algebra.trace ℚ K x : ℚ) : ℝ) = (∑ σ : K →ₐ[ℚ] ℂ, σ x).re := by
    rw [← h1]
    simp
  rw [h2, Complex.re_sum]
  rw [← Fintype.sum_equiv (RingHom.equivRatAlgHom K ℂ) (fun φ : K →+* ℂ => (φ x).re)
    (fun σ => (σ x).re) (fun _ => by simp [RingHom.equivRatAlgHom_apply])]
  rw [← Finset.sum_fiberwise Finset.univ InfinitePlace.mk (fun φ : K →+* ℂ => (φ x).re)]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [Finset.sum_congr rfl (fun φ hφ => w361983 w φ (Finset.mem_filter.mp hφ).2 x),
    Finset.sum_const, card_filter_mk_eq, nsmul_eq_mul]

theorem w220426 (a b : K) :
    v137121 K (mixedEmbedding K a) (mixedEmbedding K b) = ((Algebra.trace ℚ K (a * b) : ℚ) : ℝ) := by
  rw [w272817, sum_eq_sum_add_sum]
  unfold v137121
  congr 1
  · refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [mixedEmbedding_apply_isReal, mixedEmbedding_apply_isReal, mult_isReal, Nat.cast_one,
      one_mul, ← map_mul, ← embedding_of_isReal_apply w.2, Complex.ofReal_re]
  · refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [mixedEmbedding_apply_isComplex, mixedEmbedding_apply_isComplex, mult_isComplex, ← map_mul]
    norm_num

theorem w736189 (A : Finset {v : InfinitePlace K // v.IsReal})
    (y : InfinitePlace K → ℝ) (a : K) :
    w290733 K A y (mixedEmbedding K a) = (∏ v ∈ A, ((embedding_of_isReal v.2 a : ℝ) : ℂ)) *
      exp (-((Real.pi * ∑ v : InfinitePlace K, (v.mult : ℝ) * y v * v a ^ 2 : ℝ) : ℂ)) := by
  have key : (∑ v : {v : InfinitePlace K // v.IsReal}, y v.1 * (embedding_of_isReal v.2 a) ^ 2 +
      ∑ w : {w : InfinitePlace K // w.IsComplex}, 2 * y w.1 * ‖w.1.embedding a‖ ^ 2) =
      ∑ v : InfinitePlace K, (v.mult : ℝ) * y v * v a ^ 2 := by
    rw [sum_eq_sum_add_sum (fun v : InfinitePlace K => (v.mult : ℝ) * y v * v a ^ 2)]
    congr 1
    · refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [mult_isReal, Nat.cast_one, one_mul, ← norm_embedding_of_isReal v.2 a, Real.norm_eq_abs,
        sq_abs]
    · refine Finset.sum_congr rfl (fun w _ => ?_)
      rw [mult_isComplex, norm_embedding_eq]
      norm_num
  unfold w290733
  simp only [mixedEmbedding_apply_isReal, mixedEmbedding_apply_isComplex]
  rw [key]

theorem w142223 {ι : Type*} [Fintype ι] (x₀ β : mixedSpace K) (t : ι → ℝ)
    (e : ι → mixedSpace K) :
    v137121 K (x₀ + ∑ i, t i • e i) β = v137121 K x₀ β + ∑ i, t i * v137121 K (e i) β := by
  unfold v137121
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
    Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul, add_mul,
    Finset.sum_mul, Complex.add_re, Complex.re_sum, mul_add, Finset.mul_sum, Finset.sum_add_distrib,
    mul_assoc, Complex.re_ofReal_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (v : {v : InfinitePlace K // v.IsReal}) (i : ι) => t i * ((e i).1 v * β.1 v))]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (w : {w : InfinitePlace K // w.IsComplex}) (i : ι) =>
        2 * (t i * ((e i).2 w * β.2 w).re))]
  have : ∀ i w, 2 * (t i * ((e i).2 w * β.2 w).re) = t i * (2 * ((e i).2 w * β.2 w).re) :=
    fun _ _ => by ring
  simp only [this]
  ring

theorem w847593 (β : mixedSpace K) : Continuous fun z ↦ v137121 K z β := by
  unfold v137121
  fun_prop

end v648205.w838313.v821188
