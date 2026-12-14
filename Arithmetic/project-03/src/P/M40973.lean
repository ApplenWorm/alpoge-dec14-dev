module
public import P.M09399

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130
open NumberField

namespace w835641

theorem w322959 {f : Polynomial ℤ} {d n : ℕ} (hf : f.Monic) (hd : f.natDegree = d) (hn : n < d) :
    (Polynomial.X ^ n : Polynomial ℤ) %ₘ f = Polynomial.X ^ n := by
  apply (Polynomial.modByMonic_eq_self_iff hf).2
  rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hf.ne_zero, hd]
  exact_mod_cast hn

theorem w992761 {f : Polynomial ℤ} {d : ℕ} (hf : f.Monic) (hd : f.natDegree = d) (w110546 : 1 ≤ d)
    (p : Polynomial ℤ) : (p %ₘ f).natDegree < d := by
  have h1 : f ≠ 1 := by
    rintro rfl
    simp at hd
    omega
  exact hd ▸ Polynomial.natDegree_modByMonic_lt p hf h1

theorem w917880 {f r : Polynomial ℤ} {d : ℕ} (hf : f.Monic) (hd : f.natDegree = d) (w110546 : 1 ≤ d)
    (hr : r.natDegree < d) :
    (Polynomial.X * r) %ₘ f = Polynomial.X * r - Polynomial.C (r.coeff (d - 1)) * f := by
  have h := Polynomial.modByMonic_eq_of_dvd_sub hf
    (show f ∣ Polynomial.X * r - (Polynomial.X * r - Polynomial.C (r.coeff (d - 1)) * f) from
      ⟨Polynomial.C (r.coeff (d - 1)), by ring⟩)
  rw [h]
  apply (Polynomial.modByMonic_eq_self_iff hf).2
  rw [Polynomial.degree_eq_natDegree hf.ne_zero, hd, Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
  rcases Nat.lt_or_ge (k + 1) (d + 1) with h' | h'
  · have hk : k = d - 1 := by omega
    have w578897 : k + 1 = f.natDegree := by omega
    rw [w578897, hf.coeff_natDegree, hk]
    ring
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : r.natDegree < k),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < k + 1)]
    ring

theorem w180693 (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa using abs_sub_le a 0 b

theorem w371864 {f : Polynomial ℤ} {d : ℕ} {E : ℝ} (hf : f.Monic) (hd : f.natDegree = d) (w110546 : 1 ≤ d)
    (w076856 : 0 ≤ E) (hE : ∀ i, |(f.coeff i : ℝ)| ≤ E) :
    ∀ n b, |((((Polynomial.X ^ n : Polynomial ℤ) %ₘ f).coeff b : ℤ) : ℝ)| ≤ (1 + E) ^ (n + 1 - d) := by
  have w074969 : (1 : ℝ) ≤ 1 + E := by linarith
  have small : ∀ n, n < d → ∀ b,
      |((((Polynomial.X ^ n : Polynomial ℤ) %ₘ f).coeff b : ℤ) : ℝ)| ≤ (1 + E) ^ (n + 1 - d) := by
    intro n hn b
    rw [w322959 hf hd hn, Polynomial.coeff_X_pow]
    refine le_trans ?_ (one_le_pow₀ w074969)
    split_ifs <;> simp
  intro n
  induction n with
  | zero => exact small 0 (by omega)
  | succ n ih =>
    by_cases hn : n + 1 < d
    · exact small _ hn
    · intro b
      have w157548 : (Polynomial.X ^ (n + 1) : Polynomial ℤ) %ₘ f
          = (Polynomial.X * ((Polynomial.X ^ n : Polynomial ℤ) %ₘ f)) %ₘ f := by
        apply Polynomial.modByMonic_eq_of_dvd_sub hf
        refine ⟨Polynomial.X * ((Polynomial.X ^ n : Polynomial ℤ) /ₘ f), ?_⟩
        have := Polynomial.modByMonic_add_div (Polynomial.X ^ n : Polynomial ℤ) f
        linear_combination (-Polynomial.X) * this
      rw [w157548, w917880 hf hd w110546 (w992761 hf hd w110546 _), Polynomial.coeff_sub,
        Polynomial.coeff_C_mul]
      have hX : |((((Polynomial.X * ((Polynomial.X ^ n : Polynomial ℤ) %ₘ f)).coeff b) : ℤ) : ℝ)|
          ≤ (1 + E) ^ (n + 1 - d) := by
        rcases b with _ | b
        · rw [Polynomial.coeff_X_mul_zero, Int.cast_zero, abs_zero]
          positivity
        · rw [Polynomial.coeff_X_mul]
          exact ih b
      have w354342 : n + 1 + 1 - d = (n + 1 - d) + 1 := by omega
      rw [w354342, pow_succ]
      push_cast
      calc _ ≤ |((((Polynomial.X * ((Polynomial.X ^ n : Polynomial ℤ) %ₘ f)).coeff b) : ℤ) : ℝ)|
              + |((((Polynomial.X ^ n : Polynomial ℤ) %ₘ f).coeff (d - 1) : ℤ) : ℝ)|
                * |((f.coeff b : ℤ) : ℝ)| := by
            rw [← abs_mul]; exact w180693 _ _
        _ ≤ (1 + E) ^ (n + 1 - d) + (1 + E) ^ (n + 1 - d) * E :=
            add_le_add hX (mul_le_mul (ih _) (hE _) (abs_nonneg _) (by positivity))
        _ = (1 + E) ^ (n + 1 - d) * (1 + E) := by ring

def w651691 (f : Polynomial ℤ) (d : ℕ) (i j a : Fin d) : ℤ :=
  ((Polynomial.X ^ ((a : ℕ) + j) : Polynomial ℤ) %ₘ f).coeff i

def w451496 (f : Polynomial ℤ) (d : ℕ) (m : Fin d → ℤ) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun i j => ∑ a, m a * w651691 f d i j a

def w150869 (f : Polynomial ℤ) (d : ℕ) : MvPolynomial (Fin d) ℤ :=
  ∑ σ : Equiv.Perm (Fin d), ∑ φ ∈ Fintype.piFinset (fun _ : Fin d => (Finset.univ : Finset (Fin d))),
    MvPolynomial.C (((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ∏ i, w651691 f d (σ i) i (φ i)) *
      ∏ i, MvPolynomial.X (φ i)

theorem w984116 (f : Polynomial ℤ) (d : ℕ) (m : Fin d → ℤ) :
    MvPolynomial.eval m (w150869 f d) = (w451496 f d m).det := by
  rw [Matrix.det_apply]
  simp only [w150869, w451496, map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X,
    Matrix.of_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_univ_sum, Units.smul_def, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

theorem w614733 (f : Polynomial ℤ) (d : ℕ) : (w150869 f d).totalDegree ≤ d := by
  unfold w150869
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ => ?_)
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun φ _ => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  simp [MvPolynomial.totalDegree_X]

theorem w221928 {d : ℕ} (φ : Fin d → Fin d) (e : Fin d →₀ ℕ) :
    |(((∏ i, MvPolynomial.X (φ i) : MvPolynomial (Fin d) ℤ).coeff e : ℤ) : ℝ)| ≤ 1 := by
  obtain ⟨s, hs⟩ : ∃ s, (∏ i, MvPolynomial.X (φ i) : MvPolynomial (Fin d) ℤ)
      = MvPolynomial.monomial s 1 := by
    refine Finset.prod_induction _ (fun q => ∃ s, q = MvPolynomial.monomial s (1 : ℤ)) ?_ ?_ ?_
    · rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
      exact ⟨s + t, by rw [MvPolynomial.monomial_mul_monomial, one_mul]⟩
    · exact ⟨0, by rw [← MvPolynomial.C_apply, MvPolynomial.C_1]⟩
    · intro i _
      exact ⟨Finsupp.single _ 1, rfl⟩
  rw [hs, MvPolynomial.coeff_monomial]
  split_ifs <;> simp

theorem w117455 (f : Polynomial ℤ) (d : ℕ) (T : ℝ) (w404670 : 0 ≤ T)
    (hT : ∀ i j a, |(w651691 f d i j a : ℝ)| ≤ T) (e : Fin d →₀ ℕ) :
    |((w150869 f d).coeff e : ℝ)| ≤ ((d.factorial * d ^ d : ℕ) : ℝ) * T ^ d := by
  have ha : ∀ σ : Equiv.Perm (Fin d), ∀ φ : Fin d → Fin d,
      |(((MvPolynomial.C (((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ∏ i, w651691 f d (σ i) i (φ i)) *
        ∏ i, MvPolynomial.X (φ i) : MvPolynomial (Fin d) ℤ).coeff e : ℤ) : ℝ)| ≤ T ^ d := by
    intro σ φ
    rw [MvPolynomial.coeff_C_mul, Int.cast_mul, abs_mul]
    have h2 : |((((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ∏ i, w651691 f d (σ i) i (φ i) : ℤ) : ℝ)| ≤ T ^ d := by
      rw [Int.cast_mul, Int.cast_prod, abs_mul, Finset.abs_prod]
      have hs : |((((Equiv.Perm.sign σ : ℤˣ) : ℤ)) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hs, one_mul]
      calc ∏ i, |(w651691 f d (σ i) i (φ i) : ℝ)| ≤ ∏ _i : Fin d, T := by
            gcongr with i hi
            exact hT _ _ _
        _ = T ^ d := by simp
    calc _ ≤ T ^ d * 1 := mul_le_mul h2 (w221928 φ e) (abs_nonneg _) (by positivity)
      _ = T ^ d := mul_one _
  unfold w150869
  simp only [MvPolynomial.coeff_sum, Int.cast_sum]
  calc _ ≤ ∑ σ : Equiv.Perm (Fin d),
        ∑ φ ∈ Fintype.piFinset (fun _ : Fin d => (Finset.univ : Finset (Fin d))), T ^ d := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun φ _ => ha σ φ)
    _ = _ := by
        rw [Finset.sum_const, Finset.sum_const, Fintype.card_piFinset, Finset.card_univ,
          Fintype.card_perm]
        simp
        ring

theorem w154476 {A : Type} [CommRing A] (θ : A) {f : Polynomial ℤ} {d : ℕ} (hf : f.Monic)
    (hd : f.natDegree = d) (w110546 : 1 ≤ d) (w432456 : Polynomial.aeval θ f = 0) (n : ℕ) :
    θ ^ n = ∑ i : Fin d, ((Polynomial.X ^ n : Polynomial ℤ) %ₘ f).coeff i • θ ^ (i : ℕ) := by
  have h := congrArg (Polynomial.aeval θ) (Polynomial.modByMonic_add_div (Polynomial.X ^ n : Polynomial ℤ) f)
  rw [map_add, map_mul, w432456, zero_mul, add_zero, map_pow, Polynomial.aeval_X] at h
  rw [← h, Polynomial.aeval_eq_sum_range' (w992761 hf hd w110546 _), Finset.sum_range]

theorem w800354 {A : Type} [CommRing A] (θ : A) {f : Polynomial ℤ} {d : ℕ} (hf : f.Monic)
    (hd : f.natDegree = d) (w110546 : 1 ≤ d) (w432456 : Polynomial.aeval θ f = 0) (m : Fin d → ℤ) (j : Fin d) :
    (∑ a : Fin d, m a • θ ^ (a : ℕ)) * θ ^ (j : ℕ) = ∑ i : Fin d, w451496 f d m i j • θ ^ (i : ℕ) := by
  calc (∑ a : Fin d, m a • θ ^ (a : ℕ)) * θ ^ (j : ℕ)
      = ∑ a : Fin d, m a • θ ^ ((a : ℕ) + j) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [smul_mul_assoc, pow_add]
    _ = ∑ a : Fin d, ∑ i : Fin d, (m a * w651691 f d i j a) • θ ^ (i : ℕ) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [w154476 θ hf hd w110546 w432456 ((a : ℕ) + j), Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul]
        rfl
    _ = ∑ i : Fin d, w451496 f d m i j • θ ^ (i : ℕ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [w451496, Matrix.of_apply, Finset.sum_smul]

theorem v812545 (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F) {f : Polynomial ℤ}
    (hf : f.Monic) (hd : f.natDegree = d) (w110546 : 1 ≤ d) (w432456 : Polynomial.aeval θ f = 0)
    (hrank : Module.finrank ℚ F = d) (hind : LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ)))
    (m : Fin d → ℤ) :
    Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ)) = (w451496 f d m).det := by
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := FaithfulSMul.algebraMap_injective (𝓞 F) F
  have w603313 : LinearIndependent ℤ (fun a : Fin d => (algebraMap (𝓞 F) F θ) ^ (a : ℕ)) := by
    have h := hind.map' (algebraMap (𝓞 F) F).toAddMonoidHom.toIntLinearMap
      (LinearMap.ker_eq_bot.2 hinj)
    convert h using 1
    funext a
    simp
  have w647452 : LinearIndependent ℚ (fun a : Fin d => (algebraMap (𝓞 F) F θ) ^ (a : ℕ)) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).1 w603313
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let B : Module.Basis (Fin d) ℚ F := basisOfLinearIndependentOfCardEqFinrank w647452 (by simp [hrank])
  have hB : ∀ a, B a = (algebraMap (𝓞 F) F θ) ^ (a : ℕ) := fun a => by simp [B]
  have hx : ∀ j, algebraMap (𝓞 F) F (∑ a : Fin d, m a • θ ^ (a : ℕ)) * B j
      = ∑ i : Fin d, ((w451496 f d m i j : ℤ) : ℚ) • B i := by
    intro j
    rw [hB j, ← map_pow, ← map_mul, w800354 θ hf hd w110546 w432456 m j, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, map_pow, hB i]
    exact (Int.cast_smul_eq_zsmul ℚ _ _).symm
  have hM : Algebra.leftMulMatrix B (algebraMap (𝓞 F) F (∑ a : Fin d, m a • θ ^ (a : ℕ)))
      = (w451496 f d m).map (Int.cast : ℤ → ℚ) := by
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul, hx, B.repr_sum_self]
    simp
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_norm_int, Algebra.norm_eq_matrix_det B, hM]
  have := RingHom.map_det (Int.castRingHom ℚ) (w451496 f d m)
  simpa using this.symm

theorem w145181 (F : Type) [Field F] [NumberField F] (d : ℕ) {f : Polynomial ℤ} (hf : f.Monic)
    (hd : f.natDegree = d) (w110546 : 1 ≤ d) (w604654 : ∀ i, v023688 (f.coeff i) ≤ w066321 d * w959740 F)
    (e : Fin d →₀ ℕ) : v023688 ((w150869 f d).coeff e) ≤ w148855 d * w959740 F := by
  have hX1 : 1 ≤ w959740 F := by
    unfold w959740
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
    linarith [Real.log_nonneg h1]
  have hc0 : 0 ≤ (w066321 d : ℝ) * w959740 F := by positivity
  have w400209 : 1 ≤ Real.exp ((w066321 d : ℝ) * w959740 F) := by linarith [Real.add_one_le_exp ((w066321 d : ℝ) * w959740 F)]
  have hE : ∀ i, |(f.coeff i : ℝ)| ≤ Real.exp ((w066321 d : ℝ) * w959740 F) := fun i =>
    (le_max_right _ _).trans ((Real.log_le_iff_le_exp (by positivity)).1 (w604654 i))
  have w857782 : (1 : ℝ) ≤ (1 + Real.exp ((w066321 d : ℝ) * w959740 F)) ^ (d - 1) := one_le_pow₀ (by linarith)
  have hell : ∀ i j a, |(w651691 f d i j a : ℝ)| ≤ (1 + Real.exp ((w066321 d : ℝ) * w959740 F)) ^ (d - 1) := by
    intro i j a
    have hi := i.isLt
    have hj := j.isLt
    have ha := a.isLt
    unfold w651691
    exact (w371864 hf hd w110546 (by linarith) hE _ _).trans (pow_le_pow_right₀ (by linarith) (by omega))
  have hc := w117455 f d _ (by linarith) hell e
  have hK1 : (1 : ℝ) ≤ ((d.factorial * d ^ d : ℕ) : ℝ) := by
    have : 0 < d.factorial * d ^ d := Nat.mul_pos (Nat.factorial_pos d) (pow_pos (by omega) d)
    exact_mod_cast this
  have w182131 : ((d.factorial * d ^ d : ℕ) : ℝ) ≤ (d : ℝ) ^ (2 * d) := by
    have : d.factorial * d ^ d ≤ d ^ (2 * d) := by
      rw [two_mul, pow_add]
      exact Nat.mul_le_mul_right _ (Nat.factorial_le_pow d)
    exact_mod_cast this
  have w040200 : 1 ≤ ((d.factorial * d ^ d : ℕ) : ℝ) * ((1 + Real.exp ((w066321 d : ℝ) * w959740 F)) ^ (d - 1)) ^ d :=
    one_le_mul_of_one_le_of_one_le hK1 (one_le_pow₀ w857782)
  have hD1 : (1 : ℝ) ≤ d := by exact_mod_cast w110546
  have w913212 : Real.log ((d.factorial * d ^ d : ℕ) : ℝ) ≤ 2 * (d : ℝ) ^ 2 := by
    calc Real.log ((d.factorial * d ^ d : ℕ) : ℝ) ≤ Real.log ((d : ℝ) ^ (2 * d)) :=
          Real.log_le_log (by linarith) w182131
      _ = ((2 * d : ℕ) : ℝ) * Real.log d := Real.log_pow _ _
      _ ≤ ((2 * d : ℕ) : ℝ) * ((d : ℝ) - 1) := by
          gcongr
          exact Real.log_le_sub_one_of_pos (by linarith)
      _ ≤ 2 * (d : ℝ) ^ 2 := by push_cast; nlinarith
  have w138262 : Real.log (1 + Real.exp ((w066321 d : ℝ) * w959740 F)) ≤ 1 + (w066321 d : ℝ) * w959740 F := by
    calc Real.log (1 + Real.exp ((w066321 d : ℝ) * w959740 F))
        ≤ Real.log (2 * Real.exp ((w066321 d : ℝ) * w959740 F)) := Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 2 + (w066321 d : ℝ) * w959740 F := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_exp]
      _ ≤ 1 + (w066321 d : ℝ) * w959740 F := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
          linarith
  have w823810 : 0 ≤ Real.log (1 + Real.exp ((w066321 d : ℝ) * w959740 F)) := Real.log_nonneg (by linarith)
  unfold v023688
  calc Real.log (max 1 |((w150869 f d).coeff e : ℝ)|)
      ≤ Real.log (((d.factorial * d ^ d : ℕ) : ℝ) * ((1 + Real.exp ((w066321 d : ℝ) * w959740 F)) ^ (d - 1)) ^ d) :=
        Real.log_le_log (by positivity) (max_le w040200 hc)
    _ = Real.log ((d.factorial * d ^ d : ℕ) : ℝ)
        + (d : ℝ) * (((d - 1 : ℕ) : ℝ) * Real.log (1 + Real.exp ((w066321 d : ℝ) * w959740 F))) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    _ ≤ 2 * (d : ℝ) ^ 2 + (d : ℝ) * (((d : ℝ) - 1) * (1 + 16 * ((d : ℝ) + 1) ^ 3 * w959740 F)) := by
        have w798568 : (w066321 d : ℝ) = 16 * ((d : ℝ) + 1) ^ 3 := by unfold w066321; push_cast; ring
        rw [Nat.cast_sub w110546, Nat.cast_one]
        have w468875 : Real.log (1 + Real.exp ((w066321 d : ℝ) * w959740 F)) ≤ 1 + 16 * ((d : ℝ) + 1) ^ 3 * w959740 F := by
          calc _ ≤ 1 + (w066321 d : ℝ) * w959740 F := w138262
            _ = _ := by rw [w798568]
        have w579870 : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith
        gcongr
    _ ≤ (3 * (d : ℝ) ^ 2 + 16 * (d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 3) * w959740 F := by
        have h3 : 0 ≤ (d : ℝ) * ((d : ℝ) + 1) ^ 3 * w959740 F := by positivity
        have h4 : 0 ≤ (d : ℝ) ^ 2 * (w959740 F - 1) := mul_nonneg (sq_nonneg _) (by linarith)
        nlinarith
    _ ≤ (w148855 d : ℝ) * w959740 F := by
        have w627955 : (w148855 d : ℝ) = 16 * ((d : ℝ) + 2) ^ 5 := by unfold w148855; push_cast; ring
        rw [w627955]
        have w724196 : 16 * ((d : ℝ) + 2) ^ 5 - (3 * (d : ℝ) ^ 2 + 16 * (d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 3)
            = 112 * (d : ℝ) ^ 4 + 592 * (d : ℝ) ^ 3 + 1261 * (d : ℝ) ^ 2 + 1280 * (d : ℝ) + 512 := by ring
        have hp0 : 0 ≤ 112 * (d : ℝ) ^ 4 + 592 * (d : ℝ) ^ 3 + 1261 * (d : ℝ) ^ 2 + 1280 * (d : ℝ) + 512 := by
          positivity
        exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)

end w835641

open w835641 in
theorem w425011 : w744537 := by
  intro F _ _ d θ f Δ co hT
  have w110546 : 1 ≤ d := by
    have h0 : 0 < Module.finrank ℚ F := Module.finrank_pos
    rw [hT.rank] at h0
    omega
  refine ⟨w150869 f d, w614733 f d, fun e => w145181 F d hT.monic hT.w351132 w110546 hT.w769716 e, fun m => ?_⟩
  rw [w984116, v812545 F d θ hT.monic hT.w351132 w110546 hT.root hT.rank hT.indep m]

end w439130
