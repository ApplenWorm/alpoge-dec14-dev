module
public import P.M08967

@[expose] public section

noncomputable section
namespace w439130.w859866
open Polynomial NumberField IsDedekindDomain

namespace w313880

variable {F : Type} [Field F] [NumberField F]

theorem w451559 (v : HeightOneSpectrum (𝓞 F)) :
    0 ≤ Real.log (Ideal.absNorm v.asIdeal) := by
  apply Real.log_nonneg
  have h : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr h

theorem w384698 (g : (𝓞 F)[X]) (x : F) : 0 ≤ w602507 g x :=
  div_nonneg (finsum_nonneg fun v => finsum_nonneg fun _ => w451559 v) (Nat.cast_nonneg _)

theorem w316282 : 0 ≤ w439130.v896959.w627752 F := by
  unfold w439130.v896959.w627752
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact add_nonneg zero_le_one (Real.log_nonneg h)

theorem w763949 (x : F) : ∃ a b : 𝓞 F, b ≠ 0 ∧ x = (a : F) / b := by
  obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
  exact ⟨a, b, nonZeroDivisors.ne_zero hb, h.symm⟩

end w313880

theorem w260718 : w313880 := fun _ _ _ =>
  ⟨w313880.w384698, w313880.w316282, w313880.w763949⟩

end w439130.w859866
