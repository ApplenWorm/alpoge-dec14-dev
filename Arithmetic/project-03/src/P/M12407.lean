module
public import P.M08474
public import P.M04194

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

private def w976289 {M : ℕ} (q : Fin g → Fin M) : Fin g → ℤ := fun j => ((q j : ℕ) : ℤ)

private lemma w874886 (u v : Fin g → ℤ) : w905737 (u + v) = w905737 u + w905737 v := by
  ext j; simp [w905737]

private lemma w050937 (u v : Fin g → ℤ) : w905737 (u - v) = w905737 u - w905737 v := by
  ext j; simp [w905737]

private lemma w187563 (m : ℤ) (u : Fin g → ℤ) :
    w905737 (m • u) = (m : ℂ) • w905737 u := by
  ext j; simp [w905737]

private lemma w578155 (u : Fin g → ℤ) : w905737 (-u) = -w905737 u := by
  ext j; simp [w905737]

private lemma w685267 : w905737 (0 : Fin g → ℤ) = 0 := by
  ext j; simp [w905737]

private lemma w324327 (u v : Fin g → ℤ) :
    w905737 u ⬝ᵥ w905737 v = ((u ⬝ᵥ v : ℤ) : ℂ) := by
  simp [w905737, dotProduct]

private lemma w025869 {M : ℕ} (a : Fin g → Fin M) :
    w927379 M a = (M : ℂ)⁻¹ • w905737 (w976289 a) := by
  ext j; simp [w927379, w905737, w976289, div_eq_inv_mul]

private lemma w083053 {M : ℕ} [NeZero M] (a : Fin g → Fin M)
    (u m : Fin g → ℤ) :
    w927379 M a ⬝ᵥ w905737 (u + (M : ℤ) • m) =
      w927379 M a ⬝ᵥ w905737 u + ((w976289 a ⬝ᵥ m : ℤ) : ℂ) := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  rw [w874886, w187563, dotProduct_add, dotProduct_smul]
  congr 1
  rw [w025869, smul_dotProduct, w324327]
  simp only [smul_eq_mul, Int.cast_natCast]
  field_simp

private lemma w649710 (x : ℂ) (k : ℤ) : exp (x + k * (2 * Real.pi * I)) = exp x := by
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma w142227 {M : ℕ} [NeZero M] (t : ℤ) :
    ∑ k : Fin M, exp (2 * Real.pi * I * (((k : ℕ) : ℂ) / M * t)) =
      if (M : ℤ) ∣ t then (M : ℂ) else 0 := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  set ζ : ℂ := exp (2 * Real.pi * I * t / M) with hζ
  have w220495 : ∀ k : Fin M, exp (2 * Real.pi * I * (((k : ℕ) : ℂ) / M * t)) = ζ ^ (k : ℕ) := by
    intro k
    rw [hζ, ← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [w220495]
  rw [Fin.sum_univ_eq_sum_range (fun k => ζ ^ k)]
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  split_ifs with hdvd
  · obtain ⟨s, hs⟩ := hdvd
    have h1 : ζ = 1 := by
      rw [hζ, show (2 * Real.pi * I * t / M : ℂ) = s * (2 * Real.pi * I) by
        rw [hs, div_eq_iff hM]; push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I s
    simp [h1]
  · have w713276 : ζ ≠ 1 := by
      intro h1
      rw [hζ, Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      apply hdvd
      refine ⟨n, ?_⟩
      have h2 : (2 * Real.pi * I) * (t : ℂ) = (2 * Real.pi * I) * ((M : ℂ) * n) := by
        rw [div_eq_iff hM] at hn
        rw [hn]
        ring
      exact_mod_cast mul_left_cancel₀ hpi h2
    have w875972 : ζ ^ M = 1 := by
      rw [hζ, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      exact ⟨t, by field_simp⟩
    rw [geom_sum_eq w713276, w875972, sub_self, zero_div]

private lemma w977311 {M : ℕ} [NeZero M] (t : Fin g → ℤ) :
    ∑ a : Fin g → Fin M, exp (2 * Real.pi * I * (w927379 M a ⬝ᵥ w905737 t)) =
      if ∀ j, (M : ℤ) ∣ t j then (M : ℂ) ^ g else 0 := by
  have w728137 : ∀ a : Fin g → Fin M, exp (2 * Real.pi * I * (w927379 M a ⬝ᵥ w905737 t)) =
      ∏ j, exp (2 * Real.pi * I * (((a j : ℕ) : ℂ) / M * t j)) := by
    intro a
    rw [← Complex.exp_sum, ← Finset.mul_sum]
    rfl
  simp_rw [w728137]
  rw [← Fintype.prod_sum (fun j (k : Fin M) => exp (2 * Real.pi * I * (((k : ℕ) : ℂ) / M * t j)))]
  simp_rw [w142227]
  split_ifs with h
  · simp [h]
  · push Not at h
    obtain ⟨j, hj⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

private lemma w383439 {M : ℕ} [NeZero M] (q : Fin g → Fin M) :
    (∀ j, (M : ℤ) ∣ w976289 q j) ↔ q = 0 := by
  constructor
  · intro h
    funext j
    have hlt : |w976289 q j| < M := by
      rw [abs_of_nonneg (by simp [w976289])]
      simp [w976289]
    have h0 := Int.eq_zero_of_abs_lt_dvd (h j) hlt
    apply Fin.ext
    simp only [w976289] at h0
    simp only [Pi.zero_apply, Fin.val_zero]
    exact_mod_cast h0
  · rintro rfl j
    simp [w976289]

private lemma w739933 {M : ℕ} (hM : 0 < M) (u : Fin g → ℤ) (j : Fin g) :
    w976289 (w915798 M hM u) j = u j % (M : ℤ) := by
  simp only [w976289, w915798]
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hM.ne'))

private lemma w048287 {M : ℕ} [NeZero M] (φ : (Fin g → ℤ) → ℂ)
    (hφ : ∀ u m, φ (u + (M : ℤ) • m) = φ u) (t : Fin g → ℤ) :
    ∑ q : Fin g → Fin M, φ (w976289 q + t) = ∑ q : Fin g → Fin M, φ (w976289 q) := by
  have hM : 0 < M := NeZero.pos M
  have key : ∀ u, φ u = φ (w976289 (w915798 M hM u)) := by
    intro u
    have hu : u = w976289 (w915798 M hM u) + (M : ℤ) • (fun j => u j / (M : ℤ)) := by
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, w739933]
      exact (Int.emod_add_mul_ediv (u j) M).symm
    conv_lhs => rw [hu]
    exact hφ _ _
  refine Fintype.sum_bijective (fun q => w915798 M hM (w976289 q + t)) ?_ _ _
    (fun q => key _)
  refine (Finite.injective_iff_bijective).mp fun q q' h => ?_
  funext j
  have h1 := congrArg (fun r : Fin g → Fin M => w976289 r j) h
  simp only [w739933, Pi.add_apply] at h1
  have h2 : w976289 q j % (M : ℤ) = w976289 q' j % (M : ℤ) :=
    Int.ModEq.add_right_cancel' (t j) h1
  have hq : ∀ r : Fin g → Fin M, 0 ≤ w976289 r j ∧ w976289 r j < M := fun r => by
    simp [w976289]
  rw [Int.emod_eq_of_lt (hq q).1 (hq q).2, Int.emod_eq_of_lt (hq q').1 (hq q').2] at h2
  apply Fin.ext
  simp only [w976289] at h2
  exact_mod_cast h2


private def w231814 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (f : (Fin g → ℂ) → ℂ)
    (q p : Fin g → ℤ) (z : Fin g → ℂ) : ℂ :=
  exp (Real.pi * I * (w905737 p ⬝ᵥ τ *ᵥ w905737 p) + 2 * Real.pi * I * M * (w905737 p ⬝ᵥ z)) *
    f (z + (M : ℂ)⁻¹ • (w905737 q + τ *ᵥ w905737 p))

private lemma w342091 {M : ℕ} [NeZero M] {τ : Matrix (Fin g) (Fin g) ℂ}
    {f : (Fin g → ℂ) → ℂ} (hf : w182735 (M ^ 2) τ f) (q p n : Fin g → ℤ) (z : Fin g → ℂ) :
    w231814 M τ f (q + (M : ℤ) • n) p z = w231814 M τ f q p z := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  unfold w231814
  have hz : z + (M : ℂ)⁻¹ • (w905737 (q + (M : ℤ) • n) + τ *ᵥ w905737 p) =
      (z + (M : ℂ)⁻¹ • (w905737 q + τ *ᵥ w905737 p)) + w905737 n := by
    rw [w874886, w187563]
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_natCast]
    field_simp
    ring
  rw [hz, ((hf.2 n _).1)]

private lemma w492206 {M : ℕ} [NeZero M] {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) {f : (Fin g → ℂ) → ℂ} (hf : w182735 (M ^ 2) τ f) (q p n : Fin g → ℤ)
    (z : Fin g → ℂ) :
    w231814 M τ f q (p + (M : ℤ) • n) z = w231814 M τ f q p z := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  unfold w231814
  have hz : z + (M : ℂ)⁻¹ • (w905737 q + τ *ᵥ w905737 (p + (M : ℤ) • n)) =
      (z + (M : ℂ)⁻¹ • (w905737 q + τ *ᵥ w905737 p)) + τ *ᵥ w905737 n := by
    rw [w874886, w187563, mulVec_add, mulVec_smul]
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_natCast]
    field_simp
    ring
  rw [hz, ((hf.2 n _).2), ← mul_assoc, ← Complex.exp_add]
  congr 1
  rw [← w649710 _ ((M : ℤ) * (n ⬝ᵥ q))]
  congr 1
  have hs := w121944 hτ (w905737 p) (w905737 n)
  rw [w874886, w187563]
  simp only [dotProduct_add, add_dotProduct, mulVec_add, mulVec_smul, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, Int.cast_natCast, Int.cast_mul,
    ← w324327, Nat.cast_pow]
  rw [hs]
  field_simp
  ring

private lemma w011136 {M : ℕ} [NeZero M] (τ : Matrix (Fin g) (Fin g) ℂ)
    (f : (Fin g → ℂ) → ℂ) (q p q₀ : Fin g → ℤ) (z : Fin g → ℂ) :
    w231814 M τ f q p (z + (M : ℂ)⁻¹ • w905737 q₀) = w231814 M τ f (q + q₀) p z := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  unfold w231814
  have hz : z + (M : ℂ)⁻¹ • w905737 q₀ + (M : ℂ)⁻¹ • (w905737 q + τ *ᵥ w905737 p) =
      z + (M : ℂ)⁻¹ • (w905737 (q + q₀) + τ *ᵥ w905737 p) := by
    rw [w874886]
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hz]
  congr 1
  rw [← w649710 _ (-(p ⬝ᵥ q₀))]
  congr 1
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, w324327, Int.cast_neg]
  field_simp
  ring

private lemma w666217 {M : ℕ} [NeZero M] {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (f : (Fin g → ℂ) → ℂ) (q p n : Fin g → ℤ) (z : Fin g → ℂ) :
    w231814 M τ f q p (z + (M : ℂ)⁻¹ • (τ *ᵥ w905737 n)) =
      exp (-(Real.pi * I * (w905737 n ⬝ᵥ τ *ᵥ w905737 n) +
        2 * Real.pi * I * M * (w905737 n ⬝ᵥ z))) * w231814 M τ f q (p + n) z := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  unfold w231814
  have hz : z + (M : ℂ)⁻¹ • (τ *ᵥ w905737 n) + (M : ℂ)⁻¹ • (w905737 q + τ *ᵥ w905737 p) =
      z + (M : ℂ)⁻¹ • (w905737 q + τ *ᵥ w905737 (p + n)) := by
    rw [w874886, mulVec_add]
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hz, ← mul_assoc, ← Complex.exp_add]
  congr 2
  have hs := w121944 hτ (w905737 p) (w905737 n)
  rw [w874886]
  simp only [dotProduct_add, add_dotProduct, mulVec_add, dotProduct_smul, smul_eq_mul]
  rw [hs]
  field_simp
  ring

private lemma w914433 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    {f : (Fin g → ℂ) → ℂ} (hf : Differentiable ℂ f) (q p : Fin g → ℤ) :
    Differentiable ℂ (w231814 M τ f q p) := by
  have w745081 : Differentiable ℂ fun z : Fin g → ℂ => w905737 p ⬝ᵥ z := by
    unfold dotProduct; fun_prop
  unfold w231814
  exact (((w745081.const_mul _).const_add _).cexp).mul (hf.comp (differentiable_id.add_const _))

private def w896178 {M : ℕ} (a : Fin g → Fin M) (q : Fin g → ℤ) : ℂ :=
  exp (-(2 * Real.pi * I * (w927379 M a ⬝ᵥ w905737 q)))

private lemma w673115 {M : ℕ} [NeZero M] (a : Fin g → Fin M)
    (u m : Fin g → ℤ) : w896178 a (u + (M : ℤ) • m) = w896178 a u := by
  unfold w896178
  rw [w083053, ← w649710 _ (w976289 a ⬝ᵥ m)]
  congr 1
  ring

private lemma w244966 {M : ℕ} (a : Fin g → Fin M) (u n : Fin g → ℤ) :
    w896178 a (u - n) =
      exp (2 * Real.pi * I * (w927379 M a ⬝ᵥ w905737 n)) * w896178 a u := by
  unfold w896178
  rw [← Complex.exp_add, w050937, dotProduct_sub]
  congr 1
  ring

private def w433003 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (f : (Fin g → ℂ) → ℂ)
    (a b : Fin g → Fin M) (z : Fin g → ℂ) : ℂ :=
  ∑ q : Fin g → Fin M, ∑ p : Fin g → Fin M,
    w896178 a (w976289 q) * w896178 b (-w976289 p) *
      w231814 M τ f (w976289 q) (w976289 p) z

private lemma w386266 {M : ℕ} [NeZero M] {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ)
    {f : (Fin g → ℂ) → ℂ} (hf : w182735 (M ^ 2) τ f) (a b : Fin g → Fin M) :
    ∃ s : ℂ, ∀ z, w433003 M τ f a b z = s * w304546 M τ ((M : ℂ) • z) (a, b) := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  set H : (Fin g → ℂ) → ℂ := fun w => w433003 M τ f a b ((M : ℂ)⁻¹ • w) with hH
  have hdiff : Differentiable ℂ H := by
    have hS := fun q p => (w914433 M τ hf.1 q p).comp
      (differentiable_id.const_smul ((M : ℂ)⁻¹))
    simp only [hH, w433003]
    refine Differentiable.fun_sum fun q _ => Differentiable.fun_sum fun p _ => ?_
    exact (hS _ _).const_mul _
  have h₁ : ∀ (n : Fin g → ℤ) (w : Fin g → ℂ), H (w + w905737 n) =
      exp (2 * Real.pi * I * (w927379 M a ⬝ᵥ w905737 n)) * H w := by
    intro n w
    simp only [hH, w433003, smul_add, w011136, Finset.mul_sum]
    have := w048287 (M := M) (fun u => ∑ p : Fin g → Fin M,
      w896178 a (u - n) * w896178 b (-w976289 p) *
        w231814 M τ f u (w976289 p) ((M : ℂ)⁻¹ • w)) (fun u m => by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [w342091 hf, add_sub_right_comm, w673115]) n
    simp only [add_sub_cancel_right] at this
    rw [this]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
    rw [w244966]
    ring
  have h₂ : ∀ (n : Fin g → ℤ) (w : Fin g → ℂ), H (w + τ *ᵥ w905737 n) =
      exp (-(Real.pi * I * (w905737 n ⬝ᵥ τ *ᵥ w905737 n)) -
        2 * Real.pi * I * (w905737 n ⬝ᵥ (w + w927379 M b))) * H w := by
    intro n w
    simp only [hH, w433003, smul_add, w666217 hτ.1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have := w048287 (M := M) (fun u =>
      w896178 a (w976289 q) * w896178 b (-(u - n)) *
        w231814 M τ f (w976289 q) u ((M : ℂ)⁻¹ • w)) (fun u m => by
          rw [w492206 hτ.1 hf, add_sub_right_comm, neg_add, ← smul_neg,
            w673115]) n
    simp only [add_sub_cancel_right] at this
    have w354342 : exp (-(Real.pi * I * (w905737 n ⬝ᵥ τ *ᵥ w905737 n)) -
        2 * Real.pi * I * (w905737 n ⬝ᵥ (w + w927379 M b))) =
        exp (-(Real.pi * I * (w905737 n ⬝ᵥ τ *ᵥ w905737 n) +
          2 * Real.pi * I * M * (w905737 n ⬝ᵥ (M : ℂ)⁻¹ • w))) *
        exp (2 * Real.pi * I * (w927379 M b ⬝ᵥ w905737 (-n))) := by
      rw [← Complex.exp_add]
      congr 1
      rw [w578155, dotProduct_neg, dotProduct_add, dotProduct_smul, dotProduct_comm
        (w927379 M b)]
      simp only [smul_eq_mul]
      field_simp
      ring
    set E := exp (-(Real.pi * I * (w905737 n ⬝ᵥ τ *ᵥ w905737 n) +
      2 * Real.pi * I * M * (w905737 n ⬝ᵥ (M : ℂ)⁻¹ • w))) with hE
    calc _ = E * ∑ p : Fin g → Fin M, w896178 a (w976289 q) *
          w896178 b (-w976289 p) *
            w231814 M τ f (w976289 q) (w976289 p + n) ((M : ℂ)⁻¹ • w) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          ring
      _ = _ := by
          rw [this, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [show -(w976289 p - n) = -w976289 p - -n by abel, w244966]
          rw [w354342]
          ring
  obtain ⟨s, hs⟩ := w159796 w847109 hτ (w927379 M a)
    (w927379 M b) hdiff h₁ h₂
  refine ⟨s, fun z => ?_⟩
  have hz := hs ((M : ℂ) • z)
  simp only [hH, smul_smul, inv_mul_cancel₀ hM, one_smul] at hz
  rw [hz, w824486]


private lemma w761706 {M : ℕ} [NeZero M] (τ : Matrix (Fin g) (Fin g) ℂ)
    (f : (Fin g → ℂ) → ℂ) (z : Fin g → ℂ) :
    ∑ a : Fin g → Fin M, ∑ b : Fin g → Fin M, w433003 M τ f a b z =
      (M : ℂ) ^ g * (M : ℂ) ^ g * f z := by
  have hχ : ∀ q : Fin g → Fin M, ∑ a : Fin g → Fin M, w896178 a (w976289 q) =
      if q = 0 then (M : ℂ) ^ g else 0 := by
    intro q
    have h : ∀ a : Fin g → Fin M, w896178 a (w976289 q) =
        exp (2 * Real.pi * I * (w927379 M a ⬝ᵥ w905737 (-w976289 q))) := by
      intro a
      unfold w896178
      rw [w578155, dotProduct_neg, mul_neg]
    simp_rw [h, w977311]
    simp only [Pi.neg_apply, Int.dvd_neg, w383439]
  have hψ : ∀ p : Fin g → Fin M, ∑ b : Fin g → Fin M, w896178 b (-w976289 p) =
      if p = 0 then (M : ℂ) ^ g else 0 := by
    intro p
    have h : ∀ b : Fin g → Fin M, w896178 b (-w976289 p) =
        exp (2 * Real.pi * I * (w927379 M b ⬝ᵥ w905737 (w976289 p))) := by
      intro b
      unfold w896178
      rw [w578155, dotProduct_neg, mul_neg, neg_neg]
    simp_rw [h, w977311, w383439]
  have h0 : w231814 M τ f (w976289 (0 : Fin g → Fin M)) (w976289 (0 : Fin g → Fin M)) z =
      f z := by
    have hr : w976289 (0 : Fin g → Fin M) = 0 := by
      funext j
      simp [w976289]
    simp [w231814, hr, w685267]
  calc _ = ∑ a : Fin g → Fin M, ∑ q : Fin g → Fin M, ∑ b : Fin g → Fin M,
        ∑ p : Fin g → Fin M,
          w896178 a (w976289 q) * w896178 b (-w976289 p) *
          w231814 M τ f (w976289 q) (w976289 p) z :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ q : Fin g → Fin M, ∑ a : Fin g → Fin M, ∑ b : Fin g → Fin M,
        ∑ p : Fin g → Fin M,
          w896178 a (w976289 q) * w896178 b (-w976289 p) *
          w231814 M τ f (w976289 q) (w976289 p) z := Finset.sum_comm
    _ = ∑ q : Fin g → Fin M, ∑ a : Fin g → Fin M, ∑ p : Fin g → Fin M,
        ∑ b : Fin g → Fin M,
          w896178 a (w976289 q) * w896178 b (-w976289 p) *
          w231814 M τ f (w976289 q) (w976289 p) z :=
        Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ q : Fin g → Fin M, ∑ p : Fin g → Fin M,
        (∑ a : Fin g → Fin M, w896178 a (w976289 q)) *
          (∑ b : Fin g → Fin M, w896178 b (-w976289 p)) *
            w231814 M τ f (w976289 q) (w976289 p) z := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
    _ = _ := by
        simp only [hχ, hψ]
        rw [Fintype.sum_eq_single 0 fun q hq => by simp [hq]]
        rw [Fintype.sum_eq_single 0 fun p hp => by simp [hp]]
        simp only [↓reduceIte, h0]

theorem w522263 {M : ℕ} [NeZero M]
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) {f : (Fin g → ℂ) → ℂ}
    (hf : w182735 (M ^ 2) τ f) :
    f ∈ Submodule.span ℂ
      (Set.range fun c : w935068 g M => fun z => w304546 M τ ((M : ℂ) • z) c) := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  have w462571 : (M : ℂ) ^ g * (M : ℂ) ^ g ≠ 0 := mul_ne_zero (pow_ne_zero _ hM) (pow_ne_zero _ hM)
  choose s hs using w386266 hτ hf
  have hf' : f = ∑ a : Fin g → Fin M, ∑ b : Fin g → Fin M,
      (((M : ℂ) ^ g * (M : ℂ) ^ g)⁻¹ * s a b) •
        fun z => w304546 M τ ((M : ℂ) • z) (a, b) := by
    funext z
    have h := w761706 (M := M) τ f z
    simp only [hs] at h
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc f z = (((M : ℂ) ^ g * (M : ℂ) ^ g)⁻¹ * ((M : ℂ) ^ g * (M : ℂ) ^ g)) * f z := by
          rw [inv_mul_cancel₀ w462571, one_mul]
      _ = ((M : ℂ) ^ g * (M : ℂ) ^ g)⁻¹ * ∑ a : Fin g → Fin M, ∑ b : Fin g → Fin M,
          s a b * w304546 M τ ((M : ℂ) • z) (a, b) := by rw [mul_assoc, ← h]
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          ring
  rw [hf']
  exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(a, b), rfl⟩)


end w439130.w611278
