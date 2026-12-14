import P.M82290
import P.M47652
import P.M10432

set_option autoImplicit false
noncomputable section
namespace w581521.w418758
open Matrix w810138 w810138.w994896
open scoped Kronecker
variable {g : ℕ}
section
variable {R : Type} [CommRing R] {x y : v460876 g R}
def v201174 (x : v460876 g R) : v460876 g R := -J (Fin g) R * xᵀ * J (Fin g) R
theorem w689833 (x : v460876 g R) : xᵀ * J (Fin g) R = J (Fin g) R * v201174 x := by
  rw [v201174, ← mul_assoc, ← mul_assoc, mul_neg, J_squared, neg_neg, one_mul]
theorem w620601 (h : xᵀ * J (Fin g) R = J (Fin g) R * y) : v201174 x = y := by
  rw [v201174, mul_assoc, h, ← mul_assoc, neg_mul, J_squared, neg_neg, one_mul]
theorem w288762 (x y : v460876 g R) : v201174 (x * y) = v201174 y * v201174 x :=
  w620601 (by rw [transpose_mul, mul_assoc, w689833, ← mul_assoc, w689833, mul_assoc])
theorem w647321 : v201174 (1 : v460876 g R) = 1 := w620601 (by simp)
theorem w149473 (x : v460876 g R) : v201174 (-x) = -v201174 x := by simp [v201174]
theorem w553165 (x : v460876 g R) : v201174 (v201174 x) = x := w620601 (by
  simpa [J_transpose] using (congrArg transpose (w689833 x)).symm)
theorem w106288 : w238469 x ↔ v201174 x = -x :=
  ⟨fun h => w620601 (by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left h), fun h => by rw [w238469, w689833, h, mul_neg, neg_add_cancel]⟩
theorem w833227 {Γ : Subring R} (h : x ∈ Γ.matrix) : v201174 x ∈ Γ.matrix := by
  have : J (Fin g) R ∈ Γ.matrix := by
    rw [← Matrix.map_J _ (Int.castRingHom R)]; exact fun i j => intCast_mem Γ _
  exact mul_mem (mul_mem (neg_mem this) fun i j => h j i) this
theorem w145215 {a a' b b' : v460876 g R} (h : x * a = b * x) (p : v201174 a = a') (q : v201174 b = b') : v201174 x * b' = a' * v201174 x := by
  rw [← p, ← q, ← w288762, ← h, w288762]
end
theorem w762776 (K : Type) [Field K] [CharZero K] (x : v460876 g ℚ) : w342685 K (v201174 x) = v201174 (w342685 K x) := by
  rw [v201174, v201174, map_mul, map_mul, map_neg, ← Matrix.map_J _ (Rat.castHom K)]; rfl
theorem w404164 (l1 : v804937) {τ₁ τ₂ : w300491 g} (h₁ : τ₁ ∈ w499241 g) (h₂ : τ₂ ∈ w499241 g) {ψ : v460876 g ℝ} (h : ψ * w040329 τ₁ = w040329 τ₂ * ψ) :
    ψᵀ * w814766 τ₂ = w814766 τ₁ * v201174 ψ := by
  have := w145215 h (w106288.1 ((l1 g).1 _ h₁).2.1) (w106288.1 ((l1 g).1 _ h₂).2.1)
  rw [w814766, w814766, ← mul_neg, ← mul_neg, ← mul_assoc, w689833, mul_assoc, this, mul_assoc]
def w367322 (δ : ℕ) (τ₁ τ₂ : w300491 g) : Prop := ∃ 𝔞 : Submodule ℚ (v460876 g ℚ), (∃ φ ∈ 𝔞, IsUnit φ) ∧
  (∀ φ ∈ 𝔞, w342685 ℝ φ * w040329 τ₁ = w040329 τ₂ * w342685 ℝ φ) ∧ ∀ T, w914793 T → ∃ φ ∈ 𝔞, w914793 ((δ : ℚ) • φ) ∧ ∀ ψ ∈ 𝔞, (v201174 ψ * φ).trace = (v201174 ψ * T).trace
theorem w367322.v089970 (w079641 : v972529) {δ : ℕ} {τ₁ τ₂ : w300491 g} (h₁ : τ₁ ∈ w499241 g) (h₂ : τ₂ ∈ w499241 g) (h : w367322 δ τ₁ τ₂) (γ₁ γ₂ : w467740 g) :
    w367322 δ (w810138.v089970 γ₁.1 τ₁) (w810138.v089970 γ₂.1 τ₂) := by
  obtain ⟨𝔞, ⟨φ, a, u⟩, b, c⟩ := h
  have k : ∀ γ : w467740 g, ∃ x : v460876 g ℚ, w914793 x ∧ w914793 (v201174 x) ∧ v201174 x * x = 1 ∧ ∀ τ ∈ w499241 g, w342685 ℝ x * w040329 τ = w040329 (w810138.v089970 γ.1 τ) * w342685 ℝ x :=
    fun γ => ⟨v886128 γ.1, w108499 _, w833227 (Γ := (Int.castRingHom ℚ).range) (w108499 _), by
      rw [v201174, mul_assoc, mul_assoc, ← mul_assoc _ᵀ, SymplecticGroup.mem_iff'.1 ((w079641 g).2.1 γ).1, neg_mul, J_squared, neg_neg],
      fun τ m => by rw [(w079641 g).1]; exact (w982188 w079641 ((w079641 g).2.1 γ).1 m).2⟩
  obtain ⟨x, x1, w838305, w862646, w023185⟩ := k γ₁
  obtain ⟨y, w223984, y2, w501625, w822701⟩ := k γ₂
  have w330657 := mul_eq_one_comm.1 w862646
  refine ⟨𝔞.map (LinearMap.mulLeft ℚ y ∘ₗ LinearMap.mulRight ℚ (v201174 x)), ⟨_, ⟨φ, a, rfl⟩, (IsUnit.of_mul_eq_one_right _ w501625).mul
    (u.mul (.of_mul_eq_one _ w862646))⟩, ?_, fun T z => ?_⟩
  · rintro _ ⟨φ, a, rfl⟩
    refine ((IsUnit.of_mul_eq_one_right _ w862646).map (w342685 ℝ)).mul_right_cancel ?_
    change w342685 ℝ (y * (φ * v201174 x)) * _ * _ = _ * w342685 ℝ (y * (φ * v201174 x)) * _
    rw [mul_assoc, ← w023185 _ h₁, ← mul_assoc, mul_assoc (w040329 _), ← map_mul, mul_assoc y, mul_assoc φ, w862646, mul_one, map_mul, mul_assoc,
      b φ a, ← mul_assoc, w822701 _ h₂, mul_assoc]
  · obtain ⟨φ, a, d, e⟩ := c _ (y2.mul (z.mul x1))
    refine ⟨_, ⟨φ, a, rfl⟩, by simpa using w223984.mul (d.mul w838305), ?_⟩
    rintro _ ⟨ψ, m, rfl⟩
    change (v201174 (y * (ψ * v201174 x)) * (y * (φ * v201174 x))).trace = (v201174 (y * (ψ * v201174 x)) * T).trace
    simp only [w288762, w553165, mul_assoc, ← mul_assoc (v201174 y) y, w501625, one_mul]
    rw [trace_mul_comm x, trace_mul_comm x]
    simp only [mul_assoc, w862646, mul_one, e ψ m]
theorem v655071 (l1 : v804937) (w079641 : v972529) (red : w810138.w883958) (s1 : v532899) (w624511 : w831177) (w886459 : w005260) (w407511 : w672972) (g : ℕ) : ∃ c : ℕ, ∀ δ, 0 < δ →
    ∀ τ₁ ∈ w499241 g, ∃ F : Finset (w300491 g), F.card ≤ (δ + 2) ^ c ∧ ∀ τ₂ ∈ w499241 g, w367322 δ τ₁ τ₂ → ∃ γ : w467740 g, w810138.v089970 γ.1 τ₂ ∈ F := by
  obtain ⟨c₀, c0, red⟩ := red g
  obtain ⟨c₁, c1, w886459⟩ := w886459 g c₀ c0
  obtain ⟨c₂, c2, s1⟩ := s1 (w613553 g) c₁ c1
  have w915672 := lt_min c1 c2
  obtain ⟨C, w537118⟩ := w581521.R.w537118 w407511 (w613553 g × w613553 g) (pow_pos w915672 2)
  obtain ⟨A, hA⟩ := exists_nat_ge C
  obtain ⟨c, hc⟩ := v024928 (((2 * (Polynomial.C A * (Polynomial.X * (Polynomial.X * Polynomial.C (Fintype.card (w613553 g × w613553 g))) + 1)) + 1) ^
    Fintype.card (w613553 g × w613553 g)) ^ Fintype.card (w613553 g × w613553 g))
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_ofNat, Polynomial.eval_one] at hc
  refine ⟨c, fun δ d0 τ₁ h₁ => ?_⟩
  obtain ⟨γ₁, r₁⟩ := red τ₁ h₁
  suffices H : w775528 _ fun τ => v354052 c₀ τ ∧ w367322 δ (w810138.v089970 γ₁.1 τ₁) τ by
    obtain ⟨F, a, b⟩ := H
    exact ⟨F, a.trans (hc δ), fun τ₂ h₂ i => (red τ₂ h₂).imp fun γ r => b _ ⟨r, i.v089970 w079641 h₁ h₂ _ _⟩⟩
  generalize w810138.v089970 γ₁.1 τ₁ = τ₁ at r₁
  generalize hX : A * (δ * (δ * Fintype.card (w613553 g × w613553 g)) + 1) = X
  have : ∀ τ, v354052 c₀ τ ∧ w367322 δ τ₁ τ → ∃ M : Matrix (w613553 g × w613553 g) (w613553 g × w613553 g) ℤ, (∀ p q, M p q ∈ Finset.Icc (-X : ℤ) X) ∧
      (∀ T w, w163463 M *ᵥ w = w340883 T → T * w040329 τ₁ = w040329 τ * T) ∧ ∃ φ w, IsUnit φ ∧ w163463 M *ᵥ w = w340883 φ := by
    rintro τ ⟨r, 𝔞, ⟨φ₀, a, u⟩, b, e⟩
    choose φ e1 e2 w694113 using fun q : w613553 g × w613553 g => e (w622489 (single q.1 q.2 1)) (w108499 _)
    choose Z w512847 using fun q => (e2 q).ex
    obtain ⟨P, hP⟩ : ∃ P : Matrix (w613553 g × w613553 g) (w613553 g × w613553 g) ℝ, P = Matrix.of fun p q => w340883 (w342685 ℝ (φ q)) p := ⟨_, rfl⟩
    have m1 : w163463 (Matrix.of fun p q : w613553 g × w613553 g => Z q p.1 p.2) = (δ : ℝ) • P := by
      ext p q
      simpa [w163463, w622489, hP, w340883] using congrArg (Rat.cast : ℚ → ℝ) (congrFun (congrFun (w512847 q) p.1) p.2)
    have p1 := ((l1 g).1 _ r₁.1).2.2.1
    have w := ((w624511 _ (w613553 g) _ _ _ w915672 ((w624511 _ (w613553 g) _ _ _ c1 (w886459 τ r).1).1 _ w915672 (min_le_left _ _))).2 _ _
      ((w624511 _ (w613553 g) _ _ _ c2 (s1 _ _ (w886459 τ₁ r₁).1).2).1 _ w915672 (min_le_right _ _))).1
    have w076372 := ((l1 g).1 _ r.1).2.2.1.kronecker p1.inv
    have k : ∀ ψ ∈ 𝔞, w340883 (w342685 ℝ ψ) ᵥ* (w814766 τ ⊗ₖ (w814766 τ₁)⁻¹ * P) = w340883 (w342685 ℝ ψ) ᵥ* (w814766 τ ⊗ₖ (w814766 τ₁)⁻¹) := fun ψ m => funext fun q => by
      have := w983309 p1 (w404164 l1 r₁.1 r.1 (b ψ m))
      rw [hP]
      refine (this (w342685 ℝ (φ q))).trans ?_
      rw [← w762776, ← map_mul, w012431, w694113 q ψ m, ← w012431, map_mul, w762776, ← this,
        show w340883 (w342685 ℝ (w622489 (single q.1 q.2 1))) = Pi.single q 1 by
          ext p
          by_cases o : q = p
          · subst o; simp [w340883, w622489]
          · have n : ¬(q.1 = p.1 ∧ q.2 = p.2) := fun k => o (Prod.ext k.1 k.2)
            simp [w340883, w622489, single_apply, n, Pi.single_eq_of_ne' o], mulVec_single_one]
      rfl
    generalize w814766 τ ⊗ₖ (w814766 τ₁)⁻¹ = G at w w076372 k
    have s : Gᵀ = G := w076372.1
    have w456038 : Pᵀ * (G * P) = Pᵀ * G := Matrix.ext fun p q => by
      have := congrFun (k _ (e1 p)) q
      rw [hP] at this ⊢; exact this
    have w475049 : Pᵀ * G = G * P := by
      have := congrArg transpose w456038
      rwa [transpose_mul, transpose_mul, transpose_transpose, s, mul_assoc, w456038, transpose_mul, s, transpose_transpose] at this
    obtain ⟨j, w630743, w367541⟩ := w581521.R.w075301 (w076372.isUnit.mul_left_cancel (by rw [← mul_assoc, ← w475049, mul_assoc, w456038]) : P * P = P)
    have w303567 : P * P = P := w076372.isUnit.mul_left_cancel (by rw [← mul_assoc, ← w475049, mul_assoc, w456038])
    have d1 : (δ : ℝ) ≠ 0 := by positivity
    refine ⟨Matrix.of fun p q => Z q p.1 p.2, fun p q => Finset.mem_Icc.2 (abs_le.1 ?_), fun T v h => ?_, _,
      (δ : ℝ)⁻¹ • w340883 (w342685 ℝ φ₀), u.map (w342685 ℝ), ?_⟩
    · have := w537118 G _ 1 1 _ (δ * (δ * Fintype.card (w613553 g × w613553 g)) + 1) (one_mul 1) (by simpa [w163463] using w) w076372.det_pos.ne'
        (by rw [m1, transpose_smul, smul_mul_assoc, w475049, mul_smul_comm]) (by positivity) (by
          rw [m1, smul_mul_assoc, mul_smul_comm, w303567, trace_smul, trace_smul, w367541, smul_eq_mul, smul_eq_mul]
          refine le_trans ?_ (le_add_of_nonneg_right zero_le_one); gcongr) p q
      rw [one_mul, mul_one] at this
      rw [← hX]
      exact_mod_cast this.trans (mul_le_mul_of_nonneg_right hA (by positivity))
    · have : T = ∑ q, (δ * v q) • w342685 ℝ (φ q) := Matrix.ext fun a b => (congrFun h (a, b)).symm.trans (by
        simp only [m1, hP, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, of_apply, w340883, smul_eq_mul, mul_right_comm])
      simp only [this, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, b _ (e1 _)]
    · rw [m1, smul_mulVec, mulVec_smul, smul_inv_smul₀ d1]
      have := k φ₀ a
      rw [← w475049, ← vecMul_vecMul, vecMul_transpose] at this
      exact vecMul_injective_of_isUnit w076372.isUnit this
  choose! f f1 f2 w207706 using this
  refine w618912 (w566025 fun _ => w566025 fun _ => ⟨Finset.Icc (-X : ℤ) X, by rw [Int.card_Icc]; omega, fun _ => id⟩) f f1
    fun τ τ' a b e => (l1 g).2.1 a.1.1 b.1.1 ?_
  obtain ⟨φ, w, u, k⟩ := w207706 τ a
  exact u.mul_right_cancel ((f2 τ a φ w k).symm.trans (f2 τ' b φ w (e ▸ k)))

end w581521.w418758
