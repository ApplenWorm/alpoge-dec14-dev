import Mathlib
set_option autoImplicit false

namespace w341306.w881619
open NumberField IsDedekindDomain
section
variable {K : Type} [Field K] (O : ValuationSubring K)
theorem v791575 {x : K} (x0 : x ≠ 0) (a : x ∈ O) (b : x⁻¹ ∈ O) : O.valuation x = 1 :=
  (O.valuation_eq_one_iff ⟨x, a⟩).1 (.of_mul_eq_one ⟨_, b⟩ (Subtype.ext (mul_inv_cancel₀ x0)))
theorem w215329 {b x : K} (h : O.valuation b = 1) (m : b * x ∈ O) : x ∈ O := by
  rwa [← O.valuation_le_one_iff, map_mul, h, one_mul, O.valuation_le_one_iff] at m
theorem v236714 {x y : ℕ} (h : O.valuation ((x * y : ℕ) : K) = 1) : O.valuation (x : K) = 1 ∧ O.valuation (y : K) = 1 := by
  have l := fun z : ℕ => (O.valuation_le_one_iff _).2 (natCast_mem O z)
  rw [Nat.cast_mul, map_mul] at h
  exact ⟨eq_one_of_one_le_mul_left (l x) (l y) h.ge, eq_one_of_one_le_mul_right (l x) (l y) h.ge⟩
theorem lift {n : ℕ} (m : GL (Fin n) K) (h : ∀ i j, m.val i j ∈ O ∧ (m⁻¹).val i j ∈ O) : ∃ m₀ : GL (Fin n) O, m₀.val.map O.subtype = m.val := by
  have e : ∀ a b : Matrix (Fin n) (Fin n) O, a.map O.subtype * b.map O.subtype = 1 → a * b = 1 := fun a b q =>
    Matrix.map_injective O.subtype_injective (Matrix.map_mul.trans (q.trans (Matrix.map_one _ (map_zero _) (map_one _)).symm))
  exact ⟨⟨.of fun i j => ⟨_, (h i j).1⟩, .of fun i j => ⟨_, (h i j).2⟩, e _ _ m.mul_inv, e _ _ m.inv_mul⟩, rfl⟩
theorem w443571 (K : Type) [Field K] : ∃ s : Kˣ →* GL (Fin 1) K, ∀ γ : GL (Fin 1) K, ∃ α : Kˣ, ∀ a,
    ((s a)⁻¹ * γ).val 0 0 = (α * a⁻¹ : Kˣ) ∧ (γ⁻¹ * s a).val 0 0 = ((α * a⁻¹ : Kˣ) : K)⁻¹ := by
  have e : ∀ m : GL (Fin 1) K, m.val 0 0 = (Matrix.GeneralLinearGroup.det m : Kˣ) := fun m => (Matrix.det_fin_one m.val).symm
  refine ⟨Units.map (Matrix.scalar (Fin 1)).toMonoidHom, fun γ => ⟨Matrix.GeneralLinearGroup.det γ, fun a => ?_⟩⟩
  have d : Matrix.GeneralLinearGroup.det (Units.map (Matrix.scalar (Fin 1)).toMonoidHom a) = a := Units.ext ((e _).symm.trans (by simp))
  rw [e, e, map_mul, map_mul, map_inv, map_inv, d, mul_comm, ← Units.val_inv_eq_inv_val, mul_inv, inv_inv]
  exact ⟨rfl, rfl⟩
theorem w033074 [CharZero K] {N e : ℕ} (h : IsIntegral ℤ ((N : K) ^ e * ((N + 1 : ℕ) : K)⁻¹)) : N = 0 := by
  have : IsIntegral ℤ ((N : ℚ) ^ e * ((N + 1 : ℕ) : ℚ)⁻¹) := (isIntegral_algebraMap_iff (B := K)).1 (by simpa using h)
  obtain ⟨z, q⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral this
  rw [eq_mul_inv_iff_mul_eq₀ (Nat.cast_ne_zero.2 N.succ_ne_zero), eq_intCast] at q
  have d : N + 1 ∣ N ^ e := Int.natCast_dvd_natCast.1 (Dvd.intro_left z (by exact_mod_cast q))
  simpa using Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_right e (by simp)) d
variable [NumberField K]
theorem v187697 (T : Finset K) : ∃ S : Finset (HeightOneSpectrum (𝓞 K)), ∀ v ∉ S, ∀ x ∈ T, x ∈ (v.valuation K).valuationSubring :=
  ⟨(T.finite_toSet.biUnion fun x _ => HeightOneSpectrum.Support.finite (R := 𝓞 K) x).toFinset, fun _ h _ m =>
    (Valuation.mem_valuationSubring_iff _ _).2 (not_lt.1 fun l => h ((Set.Finite.mem_toFinset _).2 (Set.mem_biUnion m l)))⟩
theorem w225675 (S : Finset (HeightOneSpectrum (𝓞 K))) : 0 < ∏ w ∈ S, Ideal.absNorm w.asIdeal ∧ 1 ≤ |(discr K : ℝ)| ∧
    Real.log (∏ w ∈ S, Ideal.absNorm w.asIdeal : ℕ) = ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) := by
  have n : ∀ w : HeightOneSpectrum (𝓞 K), Ideal.absNorm w.asIdeal ≠ 0 := fun w => mt Ideal.absNorm_eq_zero_iff.1 w.ne_bot
  refine ⟨Finset.prod_pos fun w _ => Nat.pos_of_ne_zero (n w), by exact_mod_cast Int.one_le_abs (discr_ne_zero K), ?_⟩
  rw [Nat.cast_prod, Real.log_prod fun w _ => Nat.cast_ne_zero.2 (n w)]
end

theorem w553964 {b D : ℝ} {c : ℕ} (p : 0 < b) (d : 1 ≤ D) (h : b ≤ (c + 1) * D ^ c) : Real.log b ≤ c * (1 + Real.log D) := by
  have := Real.log_le_sub_one_of_pos (x := c + 1) (by positivity)
  have := Real.log_le_log p h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at this
  linarith
theorem v952775 {c₁ c₂ b b' P : ℕ} (c : ℕ) {D : ℝ} (d : 1 ≤ D) (p : 0 < b) (p' : 0 < b') (q : 0 < P) (h : b ≤ c₁ * D ^ c₁) (h' : b' ≤ c₂ * D ^ c₂) :
    ∃ H : ℝ, 1 ≤ H ∧ c * ((b * b' * P : ℕ) * D) ^ c ≤ H ∧ Real.log H ≤ c * (1 + c₁ + c₂) * (1 + Real.log P + Real.log D) := by
  have o : 1 ≤ (b * b' * P : ℕ) * D := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 (Nat.mul_pos (Nat.mul_pos p p') q)) d
  have o' : 1 ≤ (c + 1) * ((b * b' * P : ℕ) * D) ^ c := one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ o)
  refine ⟨_, o', by gcongr; simp, (w553964 (one_pos.trans_le o') o le_rfl).trans ?_⟩
  have a := w553964 (c := c₁) (Nat.cast_pos.2 p) d (h.trans (by gcongr; simp))
  have a' := w553964 (c := c₂) (Nat.cast_pos.2 p') d (h'.trans (by gcongr; simp))
  have s := Real.log_natCast_nonneg P
  rw [mul_assoc (c : ℝ), Real.log_mul (by positivity) (by positivity), Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  gcongr
  nlinarith [mul_nonneg (c₁.cast_nonneg (α := ℝ)) s, mul_nonneg (c₂.cast_nonneg (α := ℝ)) s]

end w341306.w881619
