module

public import P.M42143

@[expose] public section

namespace w883580.w129986

theorem w241114 {a : ℕ → ℂ} {C : ℝ} (hC : ∀ n, n.Prime → ‖a n‖ ≤ C) {w : ℂ}
    (hw : 1 < w.re) :
    HasDerivAt (fun z : ℂ => ∑' p : Nat.Primes, a p * (p : ℂ) ^ (-z))
      (-∑' p : Nat.Primes, (a p * (Real.log p : ℂ)) * (p : ℂ) ^ (-w)) w := by
  have hf : (fun z : ℂ => ∑' p : Nat.Primes, a p * (p : ℂ) ^ (-z)) = LSeries (w392381 a) := by
    funext z
    exact w024507 a z
  have hg : ∑' p : Nat.Primes, (a p * (Real.log p : ℂ)) * (p : ℂ) ^ (-w) =
      LSeries (w392381 fun n => a n * (Real.log n : ℂ)) w :=
    w024507 (fun n => a n * (Real.log n : ℂ)) w
  have hl : LSeries.logMul (w392381 a) = w392381 fun n => a n * (Real.log n : ℂ) := by
    funext n
    simp only [LSeries.logMul, w392381]
    split_ifs
    · rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n)]
      ring
    · simp
  have hab : LSeries.abscissaOfAbsConv (w392381 a) < w.re :=
    (w202043 hC).trans_lt (by exact_mod_cast hw)
  rw [hf, hg, ← hl]
  exact LSeries_hasDerivAt hab

end w883580.w129986
