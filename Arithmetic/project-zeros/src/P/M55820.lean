import Mathlib
import P.M33870
import P.M20871
import P.M96595
import P.M51919
import P.M63431

namespace v648205.w538264.w107924

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem w812139 {n : ℕ} (hn : 3 ≤ n) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (v : InfinitePlace K) : v.IsComplex := by
  by_contra h
  have hr : v.IsReal := not_isComplex_iff_isReal.mp h
  set ψ : K →+* ℝ := embedding_of_isReal hr with hψ
  have hp : IsPrimitiveRoot (ψ ζ) n := hζ.map_of_injective ψ.injective
  have w143865 : n ≠ 0 := by omega
  have h1 : |ψ ζ| ^ n = 1 := by rw [← abs_pow, hp.pow_eq_one, abs_one]
  have h2 : |ψ ζ| = 1 := (pow_eq_one_iff_of_nonneg (abs_nonneg _) w143865).mp h1
  have h3 : ψ ζ ^ 2 = 1 := by rw [← sq_abs, h2, one_pow]
  have h4 : n ∣ 2 := (hp.pow_eq_one_iff_dvd 2).mp h3
  have h5 := Nat.le_of_dvd (by norm_num) h4
  omega

end

end v648205.w538264.w107924
