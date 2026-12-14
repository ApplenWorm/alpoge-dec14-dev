import P.M70851
import P.M95504
import P.M83225
import P.M98241

set_option autoImplicit false
noncomputable section
namespace w175273.N
open Matrix Complex w581521 w581521.w234091.w236753
open w810138 (w300491 v460876 w499241 w040329 w805591 w073643 toC)
open w810138.v028199.w123946 (w732858 w061340 w489481 w365147)
variable {g : ℕ}

structure w373012 (D : w063846) (π : w300491 g → w295602 D.n ℝ) (n : w300491 g →ₗ[ℂ] w295602 D.n ℂ) : Prop where
  mem : ∀ τ ∈ w499241 g, π τ ∈ D.X
  nil : ∀ S, ad D.L ℂ (n S) ^ 3 = 0
  add : ∀ S S', D.e2 (n (S + S')) = D.e2 (n S) * D.e2 (n S')
  tr : ∀ τ ∈ w499241 g, ∀ τ' ∈ w499241 g, D.w062698 (n (τ' - τ)) (π τ) (π τ')
  int : ∀ S : w300491 g, S.IsSymm → (∀ i j, S i j ∈ (⊥ : Subring ℂ)) → ∀ i, n S i ∈ (⊥ : Subring ℂ)
  w236842 : ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ τ, w810138.v354052 c τ → ‖n τ + (2 * I) • v337716 (π τ)‖ ≤ C
  inj : ∀ τ ∈ w499241 g, ∀ S : w300491 g, S.IsSymm → D.pm (π τ) *ᵥ n S = 0 → S = 0

theorem w361507 {c : ℝ} (hc : 0 < c) {τ : w300491 g} (h : w810138.v354052 c τ) : w810138.v028199.w135607 (c * c) τ := fun m => by
  refine le_trans ?_ (h.2.2.2.1 m)
  rw [mul_assoc, Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (h.2.1 a) (sq_nonneg _)) hc.le

def v708981 : Matrix (Fin g) (Fin g) ℝ →+* w300491 g := ofRealHom.mapMatrix
theorem w545803 (τ : w300491 g) : τ = v708981 (τ.map re) + I • v708981 (τ.map im) ∧ toC (w040329 τ) = fromBlocks (v708981 (τ.map re) * v708981 (τ.map im)⁻¹)
    (-(v708981 (τ.map im) + v708981 (τ.map re) * v708981 (τ.map im)⁻¹ * v708981 (τ.map re))) (v708981 (τ.map im)⁻¹) (-(v708981 (τ.map im)⁻¹ * v708981 (τ.map re))) := by
  refine ⟨Matrix.ext fun i j => by simp [v708981, mul_comm I], ?_⟩
  simp only [← map_mul, ← map_add, ← map_neg]
  exact fromBlocks_map _ _ _ _ _
theorem w046573 {τ : w300491 g} (h : τ ∈ w499241 g) : toC (w040329 τ) * w073643 τ = I • w073643 τ ∧ w805591 τ * toC (w040329 τ) = -I • w805591 τ := by
  have u := (isUnit_iff_isUnit_det _).1 h.2.isUnit
  have a := congrArg v708981 (mul_nonsing_inv _ u)
  have b := congrArg v708981 (nonsing_inv_mul _ u)
  obtain ⟨e, e'⟩ := w545803 τ
  rw [map_mul, map_one] at a b
  rw [e']
  generalize v708981 (τ.map re) = X, v708981 (τ.map im) = Y, v708981 (τ.map im)⁻¹ = Z at *
  subst e
  have s : ∀ (c : ℂ) (A B : w300491 g), c • fromRows A B = fromRows (c • A) (c • B) ∧ c • fromCols A B = fromCols (c • A) (c • B) :=
    fun c A B => ⟨by ext (i | i) j <;> rfl, by ext i (j | j) <;> rfl⟩
  have a' : Y * (Z * X) = X := by rw [← mul_assoc, a, one_mul]
  rw [w805591, w073643, fromBlocks_mul_fromRows, fromCols_mul_fromBlocks, (s _ _ _).1, (s _ _ _).2]
  refine ⟨congrArg₂ _ ?_ ?_, congrArg₂ _ ?_ ?_⟩ <;>
    simp only [mul_add, add_mul, neg_mul, mul_neg, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, a, b, a', smul_add,
      smul_neg, smul_smul, I_mul_I, neg_smul, one_smul] <;> abel
theorem w491921 (τ : w300491 g) : w073643 τ * fromCols (0 : w300491 g) (1 : w300491 g) + fromRows (1 : w300491 g) (0 : w300491 g) * w805591 τ = 1 := by
  rw [w805591, w073643, fromRows_mul_fromCols, fromRows_mul_fromCols, fromBlocks_add]
  simp
theorem w217820 (τ S : w300491 g) : w732858 S * w073643 τ = w073643 (τ + S) - w073643 τ ∧ w805591 τ * w732858 S = w805591 (τ - S) - w805591 τ ∧ w805591 τ * w732858 S * w073643 τ = S := by
  refine ⟨?_, ?_, ?_⟩
  · rw [w489481, w073643, fromBlocks_mul_fromRows]
    ext (i | i) j <;> simp [w073643]
  · rw [w489481, w805591, fromCols_mul_fromBlocks]
    ext i (j | j) <;> simp [w805591]
  · simp [w489481, w805591, w073643, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
theorem w073871 {R : Type} [CommRing R] {S : Matrix (Fin g) (Fin g) R} (h : S.IsSymm) : w810138.w238469 (fromBlocks 0 S 0 0) := by
  simp [w810138.w238469, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add, h.eq]

def v795964 (p : Matrix (Fin g) (Fin g) ℝ × Matrix (Fin g) (Fin g) ℝ) : v460876 g ℂ :=
  fromBlocks (I • (v708981 p.1 * v708981 p.2)) (v708981 p.1 - I • (v708981 p.1 * v708981 p.2 * v708981 p.1)) (I • v708981 p.2) (-I • (v708981 p.2 * v708981 p.1))
theorem w318576 : Continuous (v795964 (g := g)) := by
  have r : Continuous (v708981 (g := g)) := continuous_id.matrix_map continuous_ofReal
  unfold v795964
  fun_prop

theorem v885041 {D : w063846} {ρ : w295602 D.n ℚ →ₗ[ℚ] v460876 g ℚ} {π : w300491 g → w295602 D.n ℝ} (s : w234091.w568521 D ρ π) : ∃ n, w373012 D π n := by
  obtain ⟨b, -, h⟩ := w326895 s
  have j := h.w843041 (R := ℂ)
  obtain ⟨l, hl⟩ := (v153280 ℂ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 j)
  replace hl : ∀ x, l (v153280 ℂ b x) = x := LinearMap.congr_fun hl
  obtain ⟨n, E, e0, e1, e2⟩ : ∃ (n : w300491 g →ₗ[ℂ] w295602 D.n ℂ) (E : w300491 g →ₗ[ℂ] v460876 g ℂ), (∀ S, v153280 ℂ b (n S) = E S) ∧
      (∀ S S', E S * E S' = 0) ∧ ∀ S : w300491 g, S.IsSymm → E S = w732858 S := by
    let σ : w300491 g →ₗ[ℂ] w300491 g := (2 : ℂ)⁻¹ • (LinearMap.id + (transposeLinearEquiv _ _ ℂ ℂ).toLinearMap)
    refine ⟨l ∘ₗ w732858 ∘ₗ σ, w732858 ∘ₗ σ, fun S => ?_, fun _ _ => w061340 _ _, fun S u => congrArg w732858 ?_⟩
    · obtain ⟨x, e⟩ := h.w246833 (A := w732858 (σ S)) (w073871 (S := (2 : ℂ)⁻¹ • (S + Sᵀ)) ((isSymm_add_transpose_self S).smul _))
      change v153280 ℂ b (l (w732858 (σ S))) = w732858 (σ S)
      rw [← e, hl]
    · change (2 : ℂ)⁻¹ • (S + Sᵀ) = S
      rw [u.eq]
      module
  have w694113 : ∀ S S' (A : v460876 g ℂ), E S * (E S' * A) = 0 := fun S S' A => by rw [← mul_assoc, e1, zero_mul]
  have w033666 : ∀ S x, v153280 ℂ b (D.e2 (n S) *ᵥ x) = (1 + E S) * v153280 ℂ b x * (1 - E S) := fun S x => by
    simp only [w747705.w003624, map_add, map_smul, h.w059037, e0, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, e1, w694113, mul_one, one_mul,
      mul_zero]
    module
  have w574061 : ∀ τ ∈ w499241 g, v153280 ℂ b (v337716 (π τ)) = (2 : ℂ)⁻¹ • toC (w040329 τ) := fun τ t => by
    rw [h.w040329 τ t, show v337716 (π τ) = ofRealHom ∘ π τ from rfl, ← w230028]
    ext p q
    simp [toC]
  refine ⟨n, fun τ t => h.bij.1 t, fun S => w604243 fun x => j ?_, fun S S' => w604243 fun x => j ?_, fun τ t τ' t' => ⟨h.bij.1 t',
    N.w019269.w984045 (j ?_)⟩, fun S u z i => ?_, fun c hc => ?_, fun τ t S u k => ?_⟩
  · simp only [pow_three, ← mulVec_mulVec, h.w059037, e0, mul_sub, sub_mul, mul_assoc, e1, w694113, mul_zero, zero_mul, zero_mulVec, map_zero,
      sub_self]
  · simp only [← mulVec_mulVec, w033666, map_add E, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, e1, w694113, mul_one, one_mul, mul_zero]
    abel
  · obtain ⟨a1, a2⟩ := w046573 t
    obtain ⟨w747348, w583709⟩ := w046573 t'
    have c1 : (1 - w732858 (τ' - τ)) * w073643 τ' = w073643 τ := by
      rw [sub_eq_add_neg 1, ← map_neg, Matrix.add_mul, (w217820 _ _).1]; simp
    have c2 : (1 + w732858 (τ' - τ)) * w073643 τ = w073643 τ' := by rw [Matrix.add_mul, (w217820 _ _).1]; simp
    have w915672 : w805591 τ' * (1 + w732858 (τ' - τ)) = w805591 τ := by rw [Matrix.mul_add, (w217820 _ _).2.1]; simp
    have w905775 : w805591 τ * (1 - w732858 (τ' - τ)) = w805591 τ' := by
      rw [sub_eq_add_neg 1, ← map_neg, Matrix.mul_add, (w217820 _ _).2.1]; simp
    rw [w063846.w046811, h.w059037, map_smul, map_sub, w033666, w574061 τ t, w574061 τ' t', e2 _ (t'.1.sub t.1), mul_smul_comm, smul_mul_assoc _ (_ * _), ← smul_sub]
    obtain ⟨V, hV⟩ : ∃ V, V = toC (w040329 τ') - (1 + w732858 (τ' - τ)) * toC (w040329 τ) * (1 - w732858 (τ' - τ)) := ⟨_, rfl⟩
    have d1 : V * w073643 τ' = 0 := by
      rw [hV, Matrix.sub_mul, Matrix.mul_assoc, c1, Matrix.mul_assoc, a1, Matrix.mul_smul, c2, w747348, sub_self]
    have d2 : w805591 τ' * V = 0 := by
      rw [hV, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, w915672, a2, Matrix.smul_mul, w905775, w583709, sub_self]
    have d3 : toC (w040329 τ') * V = I • V := by
      rw [← one_mul V, ← w491921 τ', add_mul, Matrix.mul_assoc _ (w805591 τ'), d2, Matrix.mul_zero, add_zero, Matrix.mul_assoc,
        ← Matrix.mul_assoc (toC _), w747348, Matrix.smul_mul]
    have w485701 : V * toC (w040329 τ') = -I • V := by
      rw [← mul_one V, ← w491921 τ', mul_add, ← Matrix.mul_assoc V (w073643 τ'), d1, Matrix.zero_mul, zero_add, ← Matrix.mul_assoc V,
        Matrix.mul_assoc _ (w805591 τ'), w583709, Matrix.mul_smul]
    simp only [← hV, mul_smul_comm, smul_mul_assoc, d3, w485701]
    module
  · choose S' hS using fun p q => Subring.mem_bot.1 (z p q)
    obtain ⟨a, e⟩ := h.w020667 _ (w073871 (S := of S') (IsSymm.ext fun p q => Int.cast_injective (α := ℂ)
      ((hS _ _).trans ((u.apply _ _).trans (hS _ _).symm))))
    refine Subring.mem_bot.2 ⟨a i, congrFun (j (a₁ := Int.castRingHom ℂ ∘ a) ?_) i⟩
    rw [e0, e2 _ u, ← w230028, e]
    ext (p | p) (q | q) <;> simp [w489481, hS]
  · obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : Fin g → Fin g → ℝ) 1).prod
      (isCompact_closedBall (0 : Fin g → Fin g → ℝ) (1 / (c * c)))).exists_bound_of_continuousOn
      (f := l ∘ v795964) (l.continuous_of_finiteDimensional.comp w318576).continuousOn
    refine ⟨C, fun τ t => ?_⟩
    obtain ⟨Z, w617143, -, w209388⟩ := w365147 (τ.map im) _ (mul_pos hc hc) (w361507 hc t)
    refine le_of_eq_of_le (congrArg _ ?_) (hC (τ.map re, Z) ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2
      fun p => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun q => (t.2.2.2.2 p q).trans (by norm_num)), mem_closedBall_zero_iff.2
        ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun q => w209388 p q)⟩)
    rw [← hl (_ + _), map_add, map_smul, e0, e2 _ t.1.1, w574061 _ t.1, (w545803 τ).2, inv_eq_right_inv w617143, w489481, smul_smul,
      fromBlocks_smul, fromBlocks_add, show 2 * I * 2⁻¹ = I by ring, zero_add, zero_add, zero_add]
    change _ = l (v795964 (τ.map re, Z))
    rw [v795964]
    congr 2
    · conv_lhs => lhs; rw [(w545803 τ).1]
      module
    · module
  · obtain ⟨a1, a2⟩ := w046573 t
    have f : ∀ x, w805591 τ * v153280 ℂ b (D.w046811 (π τ) *ᵥ x) * w073643 τ = -I • (w805591 τ * v153280 ℂ b x * w073643 τ) := fun x => by
      rw [w063846.w046811, h.w059037, w574061 τ t, Matrix.mul_sub, Matrix.sub_mul, smul_mul_assoc, mul_smul_comm, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.smul_mul, ← Matrix.mul_assoc, a2, ← Matrix.mul_assoc, Matrix.mul_assoc _ (toC _), a1,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul]
      module
    have := congrArg (fun x => w805591 τ * v153280 ℂ b x * w073643 τ) k
    simp only [w063846.pm, pow_two, smul_mulVec, sub_mulVec, ← mulVec_mulVec, map_smul, map_sub, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sub, Matrix.sub_mul, f, e0, e2 S u, (w217820 τ S).2.2, map_zero, Matrix.mul_zero, Matrix.zero_mul, smul_smul,
      mul_neg, neg_mul, I_mul_I, neg_neg] at this
    rw [← this]
    module
end w175273.N
