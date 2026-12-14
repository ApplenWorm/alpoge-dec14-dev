import Mathlib
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace v805736.w418758
open Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Q Q' : Matrix n n ℝ}
open scoped MatrixOrder in
theorem w616092 (h : Q.PosDef) (h' : Q'.PosDef) : ∃ (C : Matrix n n ℝ) (l : n → ℝ), IsUnit C.det ∧ (∀ i, 0 < l i) ∧
    Q = Cᵀ * diagonal (fun _ => 1) * C ∧ Q' = Cᵀ * diagonal l * C := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.posSemidef.nonneg
  have hB : IsUnit B.det := (right_ne_zero_of_mul (det_mul (star B) B ▸ h.det_pos.ne')).isUnit
  have hS := h'.conjTranspose_mul_mul_same (B := B⁻¹)
    (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 (isUnit_nonsing_inv_det _ hB)))
  have e := hS.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at e
  have u := hS.1.eigenvectorUnitary.2.2
  generalize (hS.1.eigenvectorUnitary : Matrix n n ℝ) = U at e u
  have t : ∀ A : Matrix n n ℝ, star A = Aᵀ := fun _ => rfl
  simp only [t, conjTranspose_eq_transpose_of_trivial] at e u ⊢
  refine ⟨Uᵀ * B, hS.1.eigenvalues, ?_, hS.eigenvalues_pos, ?_, ?_⟩
  · rw [det_mul]
    exact (isUnit_det_of_left_inverse u).mul hB
  · rw [diagonal_one, Matrix.mul_one, transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc U, u,
      Matrix.one_mul]
  · have e2 := congrArg (fun A => Bᵀ * A * B) e
    simp only [← Matrix.mul_assoc, ← transpose_mul, nonsing_inv_mul _ hB, transpose_one, Matrix.one_mul,
      nonsing_inv_mul_cancel_right _ _ hB] at e2
    simp only [transpose_mul, transpose_transpose, ← Matrix.mul_assoc]
    exact e2

def w026565 (Q Q' : Matrix n n ℝ) : ℝ := ((2 : ℝ)⁻¹ • (Q + Q')).det
theorem w030273 (Q Q' : Matrix n n ℝ) : w026565 Q Q' = w026565 Q' Q := by rw [w026565, add_comm, w026565]
theorem w396367 (h : Q.PosDef) (h' : Q'.PosDef) (d : Q.det = 1) (d' : Q'.det = 1) : 1 ≤ w026565 Q Q' ∧ (w026565 Q Q' ≤ 1 → Q = Q') ∧
    (∀ v, v ⬝ᵥ Q' *ᵥ v ≤ 4 * w026565 Q Q' ^ 2 * (v ⬝ᵥ Q *ᵥ v)) ∧
    ∀ κ, 1 ≤ κ → (∀ v, v ⬝ᵥ Q' *ᵥ v ≤ κ * (v ⬝ᵥ Q *ᵥ v)) → w026565 Q Q' ≤ κ ^ Fintype.card n := by
  obtain ⟨C, l, hC, hl, rfl, rfl⟩ := w616092 h h'
  have dt : ∀ a : n → ℝ, (Cᵀ * diagonal a * C).det = C.det * C.det * ∏ i, a i := fun a => by
    rw [det_mul, det_mul, det_transpose, det_diagonal, mul_right_comm]
  have w814766 : ∀ (a : n → ℝ) v, v ⬝ᵥ (Cᵀ * diagonal a * C) *ᵥ v = ∑ i, a i * (C *ᵥ v) i ^ 2 := fun a v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    exact Finset.sum_congr rfl fun i _ => by rw [mulVec_diagonal]; ring
  rw [dt, Finset.prod_const_one, mul_one] at d
  rw [dt, d, one_mul] at d'
  have e : w026565 (Cᵀ * diagonal (fun _ => 1) * C) (Cᵀ * diagonal l * C) = ∏ i, 2⁻¹ * (1 + l i) := by
    rw [w026565, ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.smul_mul, ← Matrix.mul_smul, diagonal_add, ← diagonal_smul, dt,
      d, one_mul]
    rfl
  simp only [e, w814766]
  have p : ∀ i, 0 < 2⁻¹ * (1 + l i) := fun i => by have := hl i; positivity
  have w109557 := Finset.prod_pos fun i (_ : i ∈ Finset.univ) => p i
  have e2 : (∏ i, 2⁻¹ * (1 + l i)) ^ 2 = ∏ i, (2⁻¹ * (1 + l i)) ^ 2 / l i := by
    rw [Finset.prod_div_distrib, d', div_one, Finset.prod_pow]
  have f1 : ∀ i, 1 ≤ (2⁻¹ * (1 + l i)) ^ 2 / l i := fun i => (one_le_div (hl i)).2 (by nlinarith [sq_nonneg (l i - 1)])
  have f2 : ∀ i, (2⁻¹ * (1 + l i)) ^ 2 ≤ (∏ i, 2⁻¹ * (1 + l i)) ^ 2 * l i := fun i => by
    rw [← div_le_iff₀ (hl i), e2, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact le_mul_of_one_le_right (zero_le_one.trans (f1 i)) (Finset.prod_induction _ (1 ≤ ·)
      (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun j _ => f1 j)
  refine ⟨(one_le_sq_iff₀ w109557.le).1 (e2 ▸ Finset.prod_induction _ (1 ≤ ·)
    (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun j _ => f1 j), fun h1 => ?_, fun v => ?_, fun κ hκ h1 => ?_⟩
  · have h2 := pow_le_one₀ (n := 2) w109557.le h1
    rw [show l = fun _ => 1 from funext fun i => sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm (by nlinarith [f2 i, hl i]) (sq_nonneg _)))]
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right (le_of_mul_le_mul_right (by nlinarith [f2 i, hl i]) (hl i)) (sq_nonneg _)
  · rw [← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun i _ => (p i).le) fun i _ => ?_
    have := h1 (C⁻¹ *ᵥ Pi.single i 1)
    rw [mulVec_mulVec, mul_nonsing_inv _ hC, one_mulVec] at this
    simp [Pi.single_apply] at this
    linarith

theorem w885205 (h : Q.PosDef) (w : n → ℝ) (k : n) : |w k| ≤ Q⁻¹ k k + w ⬝ᵥ Q *ᵥ w := by
  have e : Q *ᵥ (fun j => Q⁻¹ j k) = Pi.single k 1 := funext fun j => by
    rw [Pi.single_apply, ← one_apply]
    exact congrFun (congrFun (mul_nonsing_inv Q h.det_pos.ne'.isUnit) j) k
  have e' : (fun j => Q⁻¹ j k) ⬝ᵥ Q *ᵥ w = w k := by
    rw [dotProduct_mulVec, ← mulVec_transpose, show Qᵀ = Q from h.1.eq, e, single_dotProduct, one_mul]
  have h0 := h.posSemidef.dotProduct_mulVec_nonneg w
  have h1 := h.posSemidef.dotProduct_mulVec_nonneg (w + fun j => Q⁻¹ j k)
  have h2 := h.posSemidef.dotProduct_mulVec_nonneg (w - fun j => Q⁻¹ j k)
  have h3 := h.inv.diag_pos (i := k)
  simp only [star_trivial, mulVec_add, mulVec_sub, e, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub, e',
    dotProduct_single, mul_one, Pi.add_apply, Pi.sub_apply] at h0 h1 h2
  rw [abs_le]
  constructor <;> linarith

theorem w766719 {G ι : Type} [Fintype ι] (z : G → ι → ℤ) (hz : Function.Injective z) (ρ : G → ℝ) (C : ℝ) (c : ℕ)
    (h1 : ∀ γ, 1 ≤ ρ γ) (h : ∀ γ i, |(z γ i : ℝ)| ≤ C * ρ γ ^ c) : ∃ m : ℕ, Summable fun γ => (ρ γ)⁻¹ ^ m := by
  let L := Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Option ι)))
  let w : G → L := fun γ => ⟨fun i => ((i.elim 1 (z γ) : ℤ) : ℝ),
    ((Pi.basisFun ℝ (Option ι)).mem_span_iff_repr_mem ℤ _).2 fun i => ⟨_, rfl⟩⟩
  have hw : Function.Injective w := fun γ δ e => hz (funext fun i =>
    Int.cast_injective (α := ℝ) (congrFun (congrArg Subtype.val e) (some i)))
  have hs := ((ZLattice.summable_norm_pow_inv (L := L) _ (Nat.lt_succ_self _)).comp_injective hw).mul_left
    ((1 + |C|) ^ (Module.finrank ℤ L + 1))
  refine ⟨c * (Module.finrank ℤ L + 1), hs.of_nonneg_of_le (fun γ => by have := h1 γ; positivity) fun γ => ?_⟩
  have a1 := h1 γ
  have a2 := one_le_pow₀ (n := c) a1
  have a3 : 1 ≤ ‖w γ‖ := le_trans (by simp [w]) (norm_le_pi_norm (w γ).1 none)
  have w560602 : ‖w γ‖ ≤ (1 + |C|) * ρ γ ^ c := (pi_norm_le_iff_of_nonneg (x := (w γ).1) (by positivity)).2 (by
    have := mul_le_mul_of_nonneg_right (le_abs_self C) (zero_le_one.trans a2)
    rintro (_ | i)
    · exact le_trans (by simp [w]) (one_le_mul_of_one_le_of_one_le (by simp) a2)
    · exact (h γ i).trans (by linarith))
  rw [pow_mul, Function.comp, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rwa [inv_pow, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]

end v805736.w418758
