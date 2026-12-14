module

public import P.M82919
public import P.M41335
public import P.M43301
public import P.M34660
public import P.M24581

@[expose] public section

namespace w920300.v335278

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

namespace EulerProduct

theorem w436781 (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact v.isPrime.ne_top
  omega

theorem w944137 (v : HeightOneSpectrum (𝓞 K)) {s : ℂ} (hs : 1 < s.re) :
    ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ < 1 := by
  have h2 := w436781 v
  rw [Complex.norm_natCast_cpow_of_pos (by omega)]
  apply Real.rpow_lt_one_of_one_lt_of_neg
  · exact_mod_cast (by omega : 1 < Ideal.absNorm v.asIdeal)
  · simp only [Complex.neg_re]
    linarith

end EulerProduct

open EulerProduct

theorem w434123 [IsGalois K L] {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ Gal(L/K) V)
    (P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ) (hP : ∀ v, w969198 ρ v (P v)) {s : ℂ}
    (hs : 1 < s.re) :
    HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
      (Complex.exp (w258296 (w682963 ρ) s)) := by
  choose Q hQ w715335 σ hσ A hA w239323 using hP
  have key : ∀ v, (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹ =
      Complex.exp (∑' j, w365565 (w682963 ρ) s (v, j)) := by
    intro v
    have hz := w944137 v hs
    have w462571 : ∀ k : ℕ, ∀ x, ((A v ^ k) x : V) = ρ (σ v ^ k) x := by
      intro k
      induction k with
      | zero => intro x; simp
      | succ k ih =>
        intro x
        rw [pow_succ', Module.End.mul_apply, hA v, ih, pow_succ', map_mul, Module.End.mul_apply]
    have hAn : A v ^ orderOf (σ v) = 1 := by
      ext x
      rw [w462571, pow_orderOf_eq_one, map_one]
      rfl
    obtain ⟨w, hw, w865760⟩ := w377328 (A v) (orderOf (σ v))
      (orderOf_pos (σ v)) hAn hz
    have w220495 : (fun j : ℕ => w365565 (w682963 ρ) s (v, j)) = fun j : ℕ =>
        LinearMap.trace ℂ _ (A v ^ (j + 1)) * ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ (j + 1) /
          ((j : ℂ) + 1) := by
      funext j
      simp only [w365565]
      rw [w236791 ρ v (Q v) (hQ v) (w715335 v) (σ v) (hσ v) (A v) (hA v) (j + 1) (by omega),
        show -(((j : ℂ) + 1) * s) = ((j + 1 : ℕ) : ℂ) * (-s) by push_cast; ring,
        Complex.cpow_nat_mul]
    rw [w220495, hw.tsum_eq, w865760, w239323 v]
  rw [show (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) =
      fun v => Complex.exp (∑' j, w365565 (w682963 ρ) s (v, j)) from funext key]
  exact w773874 (w365565 (w682963 ρ) s) (w133070 (w682963 ρ) hs)

end w920300.v335278
