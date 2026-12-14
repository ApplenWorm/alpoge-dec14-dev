module
public import P.M08967

@[expose] public section

noncomputable section
namespace w439130.w859866
open Polynomial NumberField IsDedekindDomain

namespace w141758

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
theorem w172569 (g : (𝓞 F)[X]) (a b : 𝓞 F) (hb : b ≠ 0) :
    ((w439130.w000119.w009707 (w366142 g) a b : 𝓞 F) : F) =
      (b : F) ^ (g.natDegree + 1) * aeval ((a : F) / b) g := by
  have hb' : (b : F) ≠ 0 := by exact_mod_cast hb
  rw [aeval_eq_sum_range, Finset.mul_sum]
  simp only [w439130.w000119.w009707, w366142, MvPolynomial.eval_mul, MvPolynomial.eval_X, map_sum,
    MvPolynomial.eval_C, map_pow, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  rw [hk, Nat.add_sub_cancel_left, Algebra.smul_def, div_pow]
  field_simp
  ring

theorem v470819 (v : HeightOneSpectrum (𝓞 F)) (x : 𝓞 F) :
    v.valuation F (x : F) = v.intValuation x :=
  v.valuation_of_algebraMap x

theorem w560758 (g : (𝓞 F)[X]) (a b : 𝓞 F) (hb : b ≠ 0) (v : HeightOneSpectrum (𝓞 F))
    (h : v.intValuation (w439130.w000119.w009707 (w366142 g) a b) <
      max (v.intValuation a) (v.intValuation b) ^ (g.natDegree + 1)) :
    1 < v.valuation F ((a : F) / b) ∨ v.valuation F (aeval ((a : F) / b) g) < 1 := by
  have hb' : (b : F) ≠ 0 := by exact_mod_cast hb
  rcases lt_or_ge (v.intValuation b) (v.intValuation a) with hlt | hle
  · left
    by_contra hn
    rw [not_lt] at hn
    have hmul : v.valuation F (a : F) = v.valuation F ((a : F) / b) * v.valuation F (b : F) := by
      rw [← map_mul, div_mul_cancel₀ _ hb']
    rw [v470819, v470819] at hmul
    exact absurd (hmul ▸ mul_le_of_le_one_left' hn) (not_le.2 hlt)
  · right
    rw [max_eq_right hle] at h
    by_contra hn
    rw [not_lt] at hn
    have key := congrArg (v.valuation F) (w172569 g a b hb)
    rw [map_mul, map_pow, v470819, v470819] at key
    exact absurd (key ▸ le_mul_of_one_le_right' hn) (not_le.2 h)

theorem w419427 (g : (𝓞 F)[X]) (x : F) (hg : aeval x g ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | 1 < v.valuation F x ∨ v.valuation F (aeval x g) < 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) x).union
    (HeightOneSpectrum.Support.finite (𝓞 F) (aeval x g)⁻¹)).subset ?_
  rintro v (w573381 | w573381)
  · exact Or.inl w573381
  · right
    show 1 < v.valuation F (aeval x g)⁻¹
    by_contra hn
    rw [not_lt] at hn
    have h1 : v.valuation F (aeval x g) * v.valuation F (aeval x g)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hg, map_one]
    have h2 : v.valuation F (aeval x g) * v.valuation F (aeval x g)⁻¹ < 1 :=
      calc v.valuation F (aeval x g) * v.valuation F (aeval x g)⁻¹ ≤ v.valuation F (aeval x g) * 1 := by
            gcongr
        _ < 1 := by rw [mul_one]; exact w573381
    rw [h1] at h2
    exact lt_irrefl 1 h2

end w141758

open w141758 in
theorem w799200 : w141758 := by
  intro F _ _ g a b hb hg
  unfold w439130.w000119.w708932 w602507
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  set Q : Set (HeightOneSpectrum (𝓞 F)) :=
    {v | 1 < v.valuation F ((a : F) / b) ∨ v.valuation F (aeval ((a : F) / b) g) < 1}
  set P : Set (HeightOneSpectrum (𝓞 F)) :=
    {v | v.intValuation (w439130.w000119.w009707 (w366142 g) a b) <
      max (v.intValuation a) (v.intValuation b) ^ (g.natDegree + 1)}
  have hQ : Q.Finite := w419427 g _ hg
  have hPQ : P ⊆ Q := fun v w573381 => w560758 g a b hb v w573381
  have hP : P.Finite := hQ.subset hPQ
  show ∑ᶠ v ∈ P, Real.log (Ideal.absNorm v.asIdeal) ≤ ∑ᶠ v ∈ Q, Real.log (Ideal.absNorm v.asIdeal)
  rw [finsum_mem_eq_finite_toFinset_sum _ hP, finsum_mem_eq_finite_toFinset_sum _ hQ]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun v w573381 => hQ.mem_toFinset.2 (hPQ (hP.mem_toFinset.1 w573381)))
    fun v _ _ => Real.log_natCast_nonneg _

end w439130.w859866
