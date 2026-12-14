module
public import P.M24388
import Mathlib.Algebra.Order.Chebyshev

public section

noncomputable section
namespace w439130.w979832.w424628
open UnitAddTorus MeasureTheory

private lemma w572443 (I : Finset ℤ) (a : ℤ → ℂ) : Continuous (w113133 I a) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (mFourier _).continuous

private lemma w805699 (I : Finset ℤ) (a : ℤ → ℂ) :
    Integrable fun t => ‖w113133 I a t‖ ^ 8 :=
  ((w572443 I a).norm.pow 8).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma w907800 {J : ℕ} {I : Finset ℤ} {P : Fin J → Finset ℤ} (a : ℤ → ℂ)
    (hdisj : ∀ j k, j ≠ k → Disjoint (P j) (P k)) (hsub : ∀ j, P j ⊆ I) (hcov : ∀ n ∈ I, ∃ j, n ∈ P j)
    (t : UnitAddTorus (Fin 2)) : w113133 I a t = ∑ j, w113133 (P j) a t := by
  classical
  have hI : I = Finset.univ.biUnion P := by
    ext n
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨hcov n, fun ⟨j, hj⟩ => hsub j hj⟩
  have hpd : (↑(Finset.univ : Finset (Fin J)) : Set (Fin J)).PairwiseDisjoint P :=
    fun j _ k _ hjk => hdisj j k hjk
  rw [hI]
  exact Finset.sum_biUnion hpd

private lemma w745222 {J : ℕ} (z : Fin J → ℂ) :
    ‖∑ j, z j‖ ^ 8 ≤ (J : ℝ) ^ 7 * ∑ j, ‖z j‖ ^ 8 := by
  calc ‖∑ j, z j‖ ^ 8 ≤ (∑ j, ‖z j‖) ^ 8 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 8
    _ ≤ (J : ℝ) ^ 7 * ∑ j, ‖z j‖ ^ 8 := by
      simpa using pow_sum_le_card_mul_sum_pow (s := Finset.univ) (f := fun j => ‖z j‖)
        (fun j _ => norm_nonneg _) 7

theorem w102606 : w636504 := by
  intro J I P a hdisj hsub hcov
  calc ∫ t, ‖w113133 I a t‖ ^ 8 ≤ ∫ t, (J : ℝ) ^ 7 * ∑ j, ‖w113133 (P j) a t‖ ^ 8 := by
        refine integral_mono (w805699 I a) ?_ fun t => ?_
        · exact (integrable_finsetSum _ fun j _ => w805699 (P j) a).const_mul _
        · rw [w907800 a hdisj hsub hcov t]
          exact w745222 _
    _ = (J : ℝ) ^ 7 * ∑ j, ∫ t, ‖w113133 (P j) a t‖ ^ 8 := by
        rw [integral_const_mul, integral_finsetSum _ fun j _ => w805699 (P j) a]

end w439130.w979832.w424628
