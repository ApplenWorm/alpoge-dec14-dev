import P.M42312

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w209888.w417231
open Matrix
open Fintype (card)
variable {ι κ : Type} [Fintype ι] [Fintype κ]
theorem w388355 {M : Matrix ι κ ℂ} {K : ℝ} (K0 : 0 ≤ K) (h : ∀ i j, ‖M i j‖ ≤ K) (v : κ → ℂ) : ‖M *ᵥ v‖ ≤ card κ * K * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have := Finset.sum_le_card_nsmul Finset.univ (fun k => ‖M i k * v k‖) (K * ‖v‖) fun k _ => by
    rw [norm_mul]
    exact mul_le_mul (h i k) (norm_le_pi_norm v k) (norm_nonneg _) K0
  rw [Finset.card_univ, nsmul_eq_mul, ← mul_assoc] at this
  exact (norm_sum_le Finset.univ fun k => M i k * v k).trans this
theorem w365147 [DecidableEq ι] {M : Matrix ι ι ℂ} {x : ℝ} (x1 : 1 ≤ x) (h : ∀ i j, ‖M i j‖ ≤ x) (v : ι → ℂ) :
    ‖M.det‖ * ‖v‖ ≤ card ι * ((card ι).factorial * x ^ card ι) * ‖M *ᵥ v‖ := by
  have e : M.det • v = M.adjugate *ᵥ (M *ᵥ v) := by rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  rw [← norm_smul, e]
  refine w388355 (by positivity) (fun i j => ?_) _
  rw [adjugate_apply, ← nsmul_eq_mul]
  refine det_le (abv := NormedField.toAbsoluteValue ℂ) fun p q => ?_
  show ‖M.updateRow j (Pi.single i 1) p q‖ ≤ x
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [norm_one.trans_le x1, norm_zero.trans_le (zero_le_one.trans x1), h p q]
theorem w581994 {e : ℕ} (A : Matrix κ (Fin e) ℂ) (inj : ∀ v, A *ᵥ v = 0 → v = 0) :
    ∃ I : Fin e → κ, ∀ τ, ∃ v, (A *ᵥ v) ∘ I = τ ∧ ‖A *ᵥ v‖ ≤ e * ‖τ‖ := by
  obtain ⟨I₀, h0⟩ := w234091.Ab.v918387 A fun w h => inj w (funext h)
  haveI : Nonempty (Fin e → κ) := ⟨I₀⟩
  obtain ⟨I, hI⟩ := Finite.exists_max fun I : Fin e → κ => ‖(of fun i => A (I i)).det‖
  have d := (norm_pos_iff.2 h0).trans_le (hI I₀)
  have u := (norm_pos_iff.1 d).isUnit
  refine ⟨I, fun τ => ⟨(of fun i => A (I i))⁻¹ *ᵥ τ, ?_, ?_⟩⟩
  · show (of fun i => A (I i)) *ᵥ (of fun i => A (I i))⁻¹ *ᵥ τ = τ
    rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
  rw [mulVec_mulVec]
  refine (w388355 zero_le_one (fun i j => le_of_mul_le_mul_left ?_ d) τ).trans_eq (by simp)
  have k := congrFun (det_smul_inv_vecMul_eq_cramer_transpose _ (A i) u) j
  rw [cramer_transpose_apply] at k
  rw [← norm_mul, mul_one]
  exact (congrArg norm (k.trans (congrArg (fun f => (of f).det) (Function.comp_update A I j i).symm))).trans_le (hI _)
theorem w200507 {m : ℕ} (a : Fin m → κ → ℤ) {x : ℝ} (x1 : 1 ≤ x) (h : ∀ l i, |(a l i : ℝ)| ≤ x)
    (li : LinearIndependent ℚ fun l i => (a l i : ℚ)) (c : Fin m → ℂ) :
    ‖c‖ ≤ m * (m.factorial * x ^ m) * ‖∑ l, c l • fun i => (a l i : ℂ)‖ := by
  have w079641 : LinearIndependent ℂ fun l i => (a l i : ℂ) := by
    have := (linearIndependent_algebraMap_comp_iff (S := ℂ)).2 li
    simpa only [Function.comp_def, map_intCast] using this
  have e : ∀ (w : Fin m → ℂ) i, (∑ l, w l • fun i => (a l i : ℂ)) i = (fun l => (a l i : ℂ)) ⬝ᵥ w := fun w i => by
    simp [dotProduct, Finset.sum_apply, mul_comm]
  obtain ⟨I, hI⟩ := w234091.Ab.v918387 (fun i l => (a l i : ℂ)) fun w z => funext (Fintype.linearIndependent_iff.1 w079641 w (funext fun i =>
    (e w i).trans (z i)))
  have k := w365147 (M := of fun i l => (a l (I i) : ℂ)) x1 (fun i l => (Complex.norm_intCast _).trans_le (h l (I i))) c
  have d : (of fun i l => (a l (I i) : ℂ)).det = ((of fun i l => a l (I i)).det : ℤ) := (Int.cast_det _).symm
  rw [d] at hI k
  rw [Fintype.card_fin, Complex.norm_intCast, ← Int.cast_abs] at k
  refine ((le_mul_of_one_le_left (norm_nonneg c) (by exact_mod_cast Int.one_le_abs (Int.cast_ne_zero.1 hI))).trans k).trans
    (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_) (by positivity))
  exact (congrArg norm (e c (I i)).symm).trans_le (norm_le_pi_norm _ _)

end w581521.w209888.w417231
