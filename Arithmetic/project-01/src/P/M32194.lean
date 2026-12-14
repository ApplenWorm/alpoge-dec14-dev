module
public import P.M72878

@[expose] public section

noncomputable section
namespace w439130.v875870.w110534
open NumberField Module w439130.v875870

variable {F : Type} [Field F] [NumberField F]
private lemma w479527 (v : FinitePlace F) (n : ℕ) : v (n : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  simpa using FinitePlace.norm_le_one F v.maximalIdeal (n : 𝓞 F)

private lemma w829253 (v : FinitePlace F) (N : ℕ+) : 0 < v ((N : ℕ) : F) :=
  FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr N.ne_zero)

private lemma w043060 (v : InfinitePlace F) (N : ℕ+) :
    w877358.bound (Sum.inl v : w877358 F) N = ((N : ℕ) : ℝ) ^ v.mult := by
  have h1 : (1 : ℝ) ≤ ((N : ℕ) : ℝ) ^ v.mult := one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr N.ne_zero)
  simp only [w877358.bound, w877358.norm, InfinitePlace.map_natCast]
  exact max_eq_left ((inv_le_one_of_one_le₀ h1).trans h1)

private lemma w673868 (v : FinitePlace F) (N : ℕ+) :
    w877358.bound (Sum.inr v : w877358 F) N = (v ((N : ℕ) : F))⁻¹ := by
  have h0 := w829253 v N
  have h1 := w479527 v (N : ℕ)
  simp only [w877358.bound, w877358.norm]
  exact max_eq_right (h1.trans (one_le_inv₀ h0 |>.mpr h1))

theorem w694509 (w : w877358 F) (N : ℕ+) : 1 ≤ w.bound N := by
  rcases w with v | v
  · rw [w043060]
    exact one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr N.ne_zero)
  · rw [w673868]
    exact (one_le_inv₀ (w829253 v N)).mpr (w479527 v _)

theorem w899996 (w : w877358 F) (N N' : ℕ+) : w.bound (N * N') = w.bound N * w.bound N' := by
  rcases w with v | v
  · simp only [w043060, PNat.mul_coe, Nat.cast_mul, mul_pow]
  · simp only [w673868, PNat.mul_coe, Nat.cast_mul, map_mul, mul_inv]

theorem w735406 (w : w877358 F) : 0 ≤ w.w370835 := by
  rcases w with v | v
  · exact le_rfl
  · exact Real.log_natCast_nonneg _

theorem w399022 (w : w877358 F) (N : ℕ+) (h : w.bound N ≠ 1) : w.w370835 ≤ Real.log (w.bound N) := by
  rcases w with v | v
  · exact Real.log_nonneg (w694509 _ N)
  · rw [w673868] at h ⊢
    have hN : ((N : ℕ) : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
    have key := FinitePlace.apply_mul_absNorm_pow_eq_one v hN
    simp only [map_natCast] at key
    set m := multiplicity v.maximalIdeal.asIdeal (Ideal.span {((N : ℕ) : 𝓞 F)})
    have hm : m ≠ 0 := by
      rintro hm
      rw [hm, pow_zero, mul_one] at key
      exact h (by rw [key, inv_one])
    have hinv : (v ((N : ℕ) : F))⁻¹ = (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ m :=
      inv_eq_of_mul_eq_one_right key
    have hA : (1 : ℝ) ≤ Ideal.absNorm v.maximalIdeal.asIdeal := by
      exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
    rw [hinv]
    exact Real.log_le_log (by linarith) (le_self_pow₀ hA hm)
end w439130.v875870.w110534
