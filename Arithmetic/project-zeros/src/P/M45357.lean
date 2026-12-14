import Mathlib
import P.M33870
import P.M00242
import P.M72012
import P.M64010
import P.M87026
import P.M91060
import P.M85823

namespace v648205

namespace w838313

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma w858870 (S : Set K) (W W' : K → ℂ) (h : ∀ x ∈ S, W x = W' x)
    (s : ℂ) : w801888 S W s = w801888 S W' s := by
  unfold w801888
  congr 1
  funext x
  rw [h x x.2.1]

theorem w270045 (K : Type*) [Field K] [NumberField K] :
    ∃ (n : ℕ) (J : Fin n → FractionalIdeal (𝓞 K)⁰ K) (σ : Equiv.Perm (Fin n)),
      (∀ i, J i ≠ 0) ∧
      (∀ s : ℂ, 1 < s.re → dedekindZeta K s = ((Units.torsionOrder K : ℕ) : ℂ)⁻¹ *
        ∑ i, ((FractionalIdeal.absNorm (J i : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) ^ s *
          w801888 (J i : Set K) (fun _ ↦ 1) s) ∧
      (∀ i, ∀ s : ℂ, 1 < s.re → w801888 (v394382 (J i : Set K)) (fun _ ↦ 1) s =
        (((FractionalIdeal.absNorm (J i : FractionalIdeal (𝓞 K)⁰ K) *
          |(discr K : ℚ)| * FractionalIdeal.absNorm (J (σ i) : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ)) ^ s *
          w801888 (J (σ i) : Set K) (fun _ ↦ 1) s) := by
  classical
  have hsurj : ∀ C : ClassGroup (𝓞 K), ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = C :=
    fun C ↦ ClassGroup.mk0_surjective C
  choose R hR using hsurj
  set e := Fintype.equivFin (ClassGroup (𝓞 K)) with he
  set J : Fin (Fintype.card (ClassGroup (𝓞 K))) → (Ideal (𝓞 K))⁰ := fun i ↦ R (e.symm i) with w094489
  have w531709 : Function.Bijective fun i ↦ ClassGroup.mk0 (J i) := by
    have : (fun i ↦ ClassGroup.mk0 (J i)) = e.symm := funext fun i ↦ hR _
    rw [this]
    exact e.symm.bijective
  have w173942 : ∀ i, (J i : Ideal (𝓞 K)) ≠ ⊥ := fun i ↦ by
    simpa using nonZeroDivisors.coe_ne_zero (J i)
  have hN : ∀ i, (Ideal.absNorm (J i : Ideal (𝓞 K)) : ℚ) ≠ 0 := fun i h ↦
    w173942 i (Ideal.absNorm_eq_zero_iff.mp (by exact_mod_cast h))
  obtain ⟨σ, hσ⟩ := w670003 J w531709
  refine ⟨Fintype.card (ClassGroup (𝓞 K)), fun i ↦ ((J i : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K),
    σ, fun i ↦ FractionalIdeal.coeIdeal_ne_zero.mpr (w173942 i), ?_, ?_⟩
  · intro s hs
    have hcop : ∀ i, IsCoprime (J i : Ideal (𝓞 K)) (w043154.v122109 K).modulus := fun i ↦ by
      have h1 : (w043154.v122109 K).modulus = ⊤ := rfl
      rw [h1, ← Ideal.one_eq_top]
      exact isCoprime_one_right
    rw [← w043154.w618041 (K := K) s, w827436 (w043154.v122109 K) J w531709 hcop hs]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [FractionalIdeal.coeIdeal_absNorm]
    push_cast
    congr 1
    refine w858870 _ _ _ (fun x hx ↦ ?_) s
    obtain ⟨a, -, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hx
    rw [show algebraMap (𝓞 K) K a = (a : K) from rfl, w592078]
    show w563351 (w043154.v122109 K) a / 1 * w194233 ∅ (a : K) = 1
    rw [w157133, div_one, mul_one, w563351]
    by_cases ha : a = 0
    · simp [ha, w043154.v122109]
    · simp [ha, w043154.v122109, w157133]
  · intro i s hs
    obtain ⟨α, hα, w637352⟩ := hσ i
    have w713276 : ((J i : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
      FractionalIdeal.coeIdeal_ne_zero.mpr (w173942 i)
    have habs := w302410 _ w713276
    rw [w637352, map_mul, FractionalIdeal.absNorm_span_singleton, FractionalIdeal.coeIdeal_absNorm,
      FractionalIdeal.coeIdeal_absNorm] at habs
    rw [w067889 _ w713276, w637352, w533441 α hα (J (σ i)) s,
      FractionalIdeal.coeIdeal_absNorm, FractionalIdeal.coeIdeal_absNorm]
    congr 1
    set q : ℚ := (Ideal.absNorm (J i : Ideal (𝓞 K)) : ℚ) * |(discr K : ℚ)| *
      (Ideal.absNorm (J (σ i) : Ideal (𝓞 K)) : ℚ) with hq
    have hdisc : (|(discr K : ℚ)|) ≠ 0 := by
      have := discr_ne_zero K
      positivity
    have w036682 : |Algebra.norm ℚ α| = q⁻¹ := by
      rw [hq]
      have h2 := hN (σ i)
      field_simp at habs ⊢
      linarith [habs]
    have hcast : ((|(Algebra.norm ℚ α : ℝ)| : ℝ) : ℂ) = ((q⁻¹ : ℚ) : ℂ) := by
      rw [← w036682, ← Complex.ofReal_ratCast, Rat.cast_abs]
    rw [hcast, Rat.cast_inv, Complex.inv_cpow, Complex.cpow_neg, inv_inv]
    have w190203 : (0 : ℝ) ≤ (q : ℝ) := by rw [hq]; positivity
    rw [show ((q : ℚ) : ℂ) = ((q : ℝ) : ℂ) by push_cast; rfl, Complex.arg_ofReal_of_nonneg w190203]
    exact Real.pi_pos.ne

end w838313

end v648205
