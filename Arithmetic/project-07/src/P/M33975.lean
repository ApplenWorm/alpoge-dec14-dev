module

public import P.M86719
public import P.M11376
public import P.M45506
public import P.M48498
public import P.M64854
public import P.M92808
public import P.M45615

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

open scoped MatrixGroups

noncomputable section

namespace w243448

theorem w742355 (m k : ℕ) :
    ∃ P : ℤ[X], ∀ τ,
      (w875505 m τ).coeff k = (P.map (Int.castRingHom ℂ)).eval (w695924 τ) := by
  obtain ⟨P₁, hint, h₁⟩ := w341257 m k
  obtain ⟨P₂, h₂⟩ := w145882 m k
  have hP : P₁ = P₂.map (algebraMap ℚ ℂ) := w358098 fun τ ↦ by rw [← h₁, h₂]
  have hl : P₁ ∈ Polynomial.lifts (Int.castRingHom ℂ) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    obtain ⟨z, hz⟩ := w351335 (hint n)
      ⟨P₂.coeff n, by rw [hP, Polynomial.coeff_map]; rfl⟩
    exact ⟨z, by simp [hz]⟩
  obtain ⟨P, w022361⟩ := Polynomial.mem_lifts _ |>.mp hl
  exact ⟨P, fun τ ↦ by rw [w022361, h₁]⟩

def w093415 (m k : ℕ) : ℤ[X] :=
  (w742355 m k).choose

theorem w506849 (m k : ℕ) (τ : ℍ) :
    (w875505 m τ).coeff k =
      ((w093415 m k).map (Int.castRingHom ℂ)).eval (w695924 τ) :=
  (w742355 m k).choose_spec τ

def w249286 (m : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range ((w579006 m).card + 1), X ^ k * w093415 m k

theorem w209591 (m : ℕ) (τ : ℍ) :
    ((w249286 m).map (Int.castRingHom ℂ)).eval (w695924 τ) =
      ∏ x ∈ w579006 m, (w695924 τ - w695924 (w476284 x τ)) := by
  have w728137 : ∏ x ∈ w579006 m, (w695924 τ - w695924 (w476284 x τ)) =
      (w875505 m τ).eval (w695924 τ) := by
    simp [w875505, Polynomial.eval_prod]
  rw [w728137, Polynomial.eval_eq_sum_range (p := w875505 m τ), w252229]
  simp only [w249286, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [w506849, mul_comm]

theorem w343928 {m : ℕ} (hm : 0 < m) (hsq : ¬IsSquare m) :
    IsUnit (w249286 m).leadingCoeff := by
  obtain ⟨a, c, hc, he⟩ := w910249 hm hsq
  obtain ⟨w795580, hcoeff⟩ := w905002
    (P := (w249286 m).map (Int.castRingHom ℂ))
    (fun τ ↦ (w209591 m τ).symm) he
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have hc0 : c 0 ≠ 0 := by
    intro h
    simp [h] at hc
  have w695990 : ((w249286 m).map (Int.castRingHom ℂ)).natDegree = a :=
    le_antisymm w795580 (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact hc0))
  rw [Polynomial.natDegree_map_eq_of_injective hinj] at w695990
  have hlc : (((w249286 m).leadingCoeff : ℤ) : ℂ) = c 0 := by
    rw [Polynomial.leadingCoeff, w695990, ← hcoeff, Polynomial.coeff_map]
    rfl
  have h1 : |((w249286 m).leadingCoeff : ℝ)| = 1 := by
    rw [← hc, ← hlc, Complex.norm_intCast]
  have h2 : |(w249286 m).leadingCoeff| = 1 := by exact_mod_cast h1
  rw [Int.isUnit_iff]
  rcases abs_eq zero_le_one |>.mp h2 with h | h
  · exact Or.inl h
  · exact Or.inr h

theorem w893647 (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : ¬IsSquare A.det)
    (τ : ℍ) (hτ : (A 0 0 * τ + A 0 1 : ℂ) = τ * (A 1 0 * τ + A 1 1)) :
    IsIntegral ℤ (w695924 τ) := by
  classical
  have w557112 : A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := Matrix.det_fin_two A
  have hy : 0 < τ.im := τ.im_pos
  have w795422 := congrArg Complex.re hτ
  have w588651 := congrArg Complex.im hτ
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    Complex.add_im, Complex.mul_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, zero_mul,
    sub_zero, add_zero] at w795422 w588651
  have hc : A 1 0 ≠ 0 := by
    intro hc0
    have w697155 : ((A 1 0 : ℤ) : ℝ) = 0 := by exact_mod_cast hc0
    rw [w697155] at w795422 w588651
    have w437290 : ((A 0 0 : ℤ) : ℝ) = A 1 1 := by
      have : (((A 0 0 : ℤ) : ℝ) - A 1 1) * τ.im = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact absurd h hy.ne'
    have hb : ((A 0 1 : ℤ) : ℝ) = 0 := by linear_combination w795422 - τ.re * w437290
    apply hA
    refine ⟨A 0 0, ?_⟩
    rw [w557112, hc0]
    have h1 : A 0 0 = A 1 1 := by exact_mod_cast w437290
    have h2 : A 0 1 = 0 := by exact_mod_cast hb
    rw [h1, h2]
    ring
  have hcR : ((A 1 0 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hc
  have hx : ((A 0 0 : ℤ) : ℝ) - A 1 1 = 2 * A 1 0 * τ.re := by
    have : (((A 0 0 : ℤ) : ℝ) - A 1 1 - 2 * A 1 0 * τ.re) * τ.im = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hy.ne'
  have h4 : 4 * ((A.det : ℤ) : ℝ) =
      (((A 0 0 : ℤ) : ℝ) + A 1 1) ^ 2 + 4 * ((A 1 0 : ℤ) : ℝ) ^ 2 * τ.im ^ 2 := by
    rw [w557112]
    push_cast
    have hb : ((A 0 1 : ℤ) : ℝ) = -(A 1 0) * (τ.re ^ 2 + τ.im ^ 2) := by
      linear_combination w795422 - τ.re * hx
    rw [hb]
    have : ((A 0 0 : ℤ) : ℝ) = A 1 1 + 2 * A 1 0 * τ.re := by linarith
    rw [this]
    ring
  have w647476 : 0 < A.det := by
    have : (0 : ℝ) < 4 * ((A.det : ℤ) : ℝ) := by
      rw [h4]
      have : 0 < ((A 1 0 : ℤ) : ℝ) ^ 2 * τ.im ^ 2 := by positivity
      nlinarith [sq_nonneg (((A 0 0 : ℤ) : ℝ) + A 1 1)]
    have : (0 : ℝ) < ((A.det : ℤ) : ℝ) := by linarith
    exact_mod_cast this
  set m := A.det.toNat with hm
  have w806463 : (m : ℤ) = A.det := Int.toNat_of_nonneg w647476.le
  have hm0 : 0 < m := by omega
  have hsq : ¬IsSquare m := by
    rintro ⟨r, hr⟩
    apply hA
    exact ⟨r, by rw [← w806463, hr]; push_cast; ring⟩
  obtain ⟨γ, x, hxm, hγ⟩ := w470507 A w647476
  have hden : ((A 1 0 : ℂ) * τ + A 1 1) ≠ 0 := by
    intro h0
    have := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, zero_mul, add_zero, Complex.zero_im] at this
    rcases mul_eq_zero.mp this with h | h
    · exact hcR h
    · exact hy.ne' h
  have hfix : γ • w476284 x τ = τ := by
    apply UpperHalfPlane.ext
    rw [hγ τ, div_eq_iff hden, hτ]
  have w610183 : w695924 τ = w695924 (w476284 x τ) := by
    calc w695924 τ = w695924 (γ • w476284 x τ) := by rw [hfix]
      _ = w695924 (w476284 x τ) := w280800 γ _
  have w432456 : ((w249286 m).map (Int.castRingHom ℂ)).eval (w695924 τ) = 0 := by
    rw [w209591]
    exact Finset.prod_eq_zero hxm (by rw [w610183, sub_self])
  obtain ⟨u, hu⟩ := w343928 hm0 hsq
  refine ⟨Polynomial.C (↑u⁻¹ : ℤ) * w249286 m, ?_, ?_⟩
  · exact Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← hu]; simp)
  · rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, ← Polynomial.eval_map, algebraMap_int_eq, w432456,
      mul_zero]

end w243448
