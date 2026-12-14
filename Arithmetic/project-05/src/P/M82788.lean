import P.M18191

open w403962.w732699
namespace w595962

open Matrix

variable {g h k j n r s t t' : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ} {R : Subring ℂ}
    {x z : w340506 (Fin h)}
  {B B' : w340506 (Fin h) → w340506 (Fin h) → ℝ} {F G : w340506 (Fin h) →
    ℂ} {v w : w340506 (Fin h) →ₗ[ℝ] w340506 (Fin h)}

theorem w094033.v863220 [IsLocalRing R] (hF : w094033 W R r t B F) (hW : w021954 W)
    (b : v377743 r W κ R) (hr : 2 ≤ r)
    (ht : Even (t + r)) (hB : ∀ a c, B a c = ((r ^ j) ^ 2 : ℕ) * w040172 a c)
    (hz : v129616 R (w512159 W κ (r ^ 2) z) ν) : F z / ν ^ (r ^ j) ^ 2 ∈ R := by
  have r₀ : r ≠ 0 := by omega
  have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  have r₂ : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  have n₁ : ((r ^ j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ r₀)
  have : NeZero (r ^ 2 * r ^ j) := ⟨by positivity⟩
  obtain ⟨G, hG⟩ : ∃ G : w340506 (Fin h) → ℂ, G = fun x => F (((r ^ j : ℕ) : ℝ)⁻¹ • x) :=
    ⟨_, rfl⟩
  have w499379 : w547856 W 1 G := by
    obtain ⟨f, f₁, f₂⟩ := hF.w479072 hW hB
    refine ⟨fun w => f (((r ^ j : ℕ) : ℂ)⁻¹ • w), by fun_prop, fun x => ?_⟩
    simp only [hG, f₂, w731808, Prod.smul_fst, w985513, smul_dotProduct,
      dotProduct_smul, smul_eq_mul,
      Complex.ofReal_inv, Complex.ofReal_natCast]
    congr 2
    push_cast
    field_simp
  have period : ∀ l, w007435 (((r ^ 2 * r ^ j : ℕ) : ℤ) • l) G = G :=
    fun l => funext fun x => by
    have e : ((r ^ j : ℕ) : ℝ)⁻¹ • w099752 (((r ^ 2 * r ^ j : ℕ) : ℤ) • l) =
      r ^ 2 • w099752 l := by
      rw [w896139, Int.cast_natCast, Nat.cast_mul, mul_comm, mul_smul,
        inv_smul_smul₀ n₁, Nat.cast_smul_eq_nsmul]
    have p := hF.period l (((r ^ j : ℕ) : ℝ)⁻¹ • x)
    have e' : B (r ^ 2 • w099752 l) (((r ^ j : ℕ) : ℝ)⁻¹ • x) = w040172
      (w099752 (((r ^ 2 * r ^ j : ℕ) : ℤ) • l)) x := by
      rw [hB, w896139, ← Nat.cast_smul_eq_nsmul ℝ, w478646,
        w478646, w844390]
      push_cast
      field_simp
    obtain ⟨k, hk⟩ : Even (t + (r ^ 2 * r ^ j) ^ 2) := by
      rw [← pow_add, ← pow_mul]
      simpa [Nat.even_add, Nat.even_pow] using ht
    simp only [w007435, hG, Pi.smul_apply, smul_eq_mul, w360844, smul_add,
      Complex.ofReal_one, one_mul]
    rw [e, ← e', p, ← w667545, w664586, ← mul_assoc, ← w928827,
      w205253 (t := 0) (k * (l.1 ⬝ᵥ l.2)), w922061,
      one_mul]
    have hk' : (t : ℂ) + (r ^ 2 * r ^ j) ^ 2 = k + k := by exact_mod_cast hk
    simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    linear_combination (l.1 ⬝ᵥ l.2 : ℤ) * hk'
  have e := congrFun (w929528 (m := r ^ 2 * r ^ j) (F := G)) (r ^ j • z)
  rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← inv_mul_eq_iff_eq_mul₀ (by simp [r₀]),
    show G (r ^ j • z) = F z by
      rw [hG, ← Nat.cast_smul_eq_nsmul ℝ]; exact congrArg F (inv_smul_smul₀ n₁ z)] at e
  have inv : ((r ^ 2 * r ^ j : ℕ) : ℂ)⁻¹ ∈ R := by
    simpa [← inv_pow] using R.mul_mem (R.pow_mem b.1 j) (R.pow_mem b.1 2)
  rw [← e, mul_div_assoc, Finset.sum_div]
  refine R.mul_mem (by
    simpa [mul_comm, mul_pow] using R.mul_mem (R.pow_mem inv h) (R.pow_mem inv h))
    (R.sum_mem fun c _ => ?_)
  obtain ⟨a, ha⟩ := w579983 hW w499379 period c
  obtain ⟨l, y, hy, one⟩ := b.v066753 (w853369 c)
  have u : w221534 (v422919 r l) := w899225 (w545310 l) r₀
  have h₁ : w377745 c G (v422919 r l) ∈ R := by
    rw [w377745, Finset.sum_apply]
    refine R.sum_mem fun d _ => R.mul_mem (by
      simpa using b.w811787 (w853369 c)
        (w545310 _) (-2))
      (R.mul_mem (by simpa using b.2.1 ((w881019 d).1 ⬝ᵥ (w881019 d).2 : ℤ))
        (R.mul_mem (by
          simpa using b.w811787 (w545310 _) u 1) ?_))
    rw [hG]
    convert hF.value (j + 1) (l + (r : ℤ) • w881019 d) using 2
    rw [v422919, v422919, w340534, w896139, Int.cast_natCast, pow_succ r j,
      Nat.cast_mul, mul_inv, mul_smul,
      smul_add (r : ℝ)⁻¹, inv_smul_smul₀ r₁]
  convert R.mul_mem
    (R.mul_mem (R.mul_mem hy (b.w811787 (w853369 c) u
    (-1))) h₁)
    (b.w648556 hW hr hz j (w881019 c)) using 1
  have h₂ : w244397 ((-1 : ℤ) * w040172 (w680086 c) (v422919 r l)) * w244397
    ((1 : ℝ) * w040172 (w680086 c) (v422919 r l)) = 1 := by
    simp [← w928827, w922061]
  rw [ha, w512159,
    show v422919 (r ^ 2 * r ^ j) (w881019 c) = w680086 c
    from (w881204 c).symm]
  simp only [Pi.smul_apply, smul_eq_mul]
  generalize w360844 1 (w680086 c) (w498431 W) (r ^ j • z) = T
  rw [w360844, add_comm _ (w680086 c)]
  linear_combination (-a * T / ν ^ (r ^ j) ^ 2) * (one + y * κ * w498431 W
    (w680086 c + v422919 r l) * h₂)

end w595962
