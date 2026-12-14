import P.M39948
import P.M89270
import P.M36881
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.w817237
open Matrix Complex Finset w581521.L
open w926680 (w770535 v974390 w687699 w738794 w181703 w386569)
open w964983 (w595371)
open NormedSpace (exp)
section
variable {n : ℕ} {L : w148367 n} {y b : w295602 n ℝ} {N : Seminorm ℝ (w295602 n ℝ)}
end
variable {D : w063846} {x y : w295602 D.n ℝ}
theorem w559011 (w292208 : w738794) : w386569 := fun n => ⟨8 * n + 4, by omega, fun D hn x hx y hy => by
  obtain ⟨⟨a1, a2, a3⟩, -⟩ := w992543 hx hy (c := 8 * n + 4) (by omega)
  have h := w915505 hy
  obtain ⟨N, m⟩ := w094086 h
  obtain ⟨N', m'⟩ := w094086 (w915505 hx)
  have e : ∀ v, w770535 D y v = N v ^ 2 := fun v => (m.sq v).symm
  have e' : ∀ v, w770535 D x v = N' v ^ 2 := fun v => (m'.sq v).symm
  have l : (D.n : ℝ) ≤ n := Nat.cast_le.2 hn
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have t := (m.top y m.J).trans l
  refine ⟨a1, a2, a3, fun v => (m.v387518 x v).trans ?_, fun T p w744651 => ?_, ?_, by rw [e]; push_cast; linarith, fun v w => ?_⟩
  · rw [v974390, e, e, Real.sqrt_sq (apply_nonneg _ _)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_add_of_nonneg_right (apply_nonneg _ _)) (by omega)) (sq_nonneg _)
  · have := p y
    rw [e, e'] at this
    rw [((w292208 D y hy).2.2.1 x hx).2.2.1, v974390, e']
    push_cast
    nlinarith [(m'.top x m'.J).trans l, pow_le_pow_left₀ (apply_nonneg _ _) (map_sub_le_add N' y x) 2, sq_nonneg (N' y - N' x),
      mul_le_mul_of_nonneg_left t w744651, mul_nonneg n0 w744651]
  · obtain ⟨b, k, rfl⟩ := w217802 hx hy
    obtain ⟨A, B⟩ := m.w236842 h k
    rw [w258724 h k, mul_min_of_nonneg _ _ (Nat.cast_nonneg _), v974390, e]
    refine (m.w596062 h k.1).trans_le (le_min (by push_cast; linarith) (mul_le_mul (by push_cast; linarith)
      (pow_le_pow_left₀ (apply_nonneg _ _) B 2) (sq_nonneg _) (Nat.cast_nonneg _)))
  · rw [e, e, e, ← mul_pow, ← sq_abs (v ⬝ᵥ _)]
    exact ⟨pow_le_pow_left₀ (apply_nonneg _ _) (m.w059037 v w) 2, pow_le_pow_left₀ (abs_nonneg _) (m.kl v w) 2⟩⟩
theorem w478838 : w926680.w003085 := fun _ => ⟨400, by norm_num, fun D _ x hx v w573381 => by
  have h := w915505 hx
  obtain ⟨N, m⟩ := w094086 h
  have e : ∀ v, v974390 D x v = N (v - x) ^ 2 := fun v => (m.sq _).symm
  have w512593 := apply_nonneg N (v - x)
  have η : N (v - x) ≤ 1 / 20 := w705969 (by rw [e] at w573381; push_cast at w573381; linarith)
  have H : ∀ z ∈ D.X, -(z ⬝ᵥ w825663 D.L ℝ *ᵥ v) ≤ -(x ⬝ᵥ w825663 D.L ℝ *ᵥ v) → N (z - x) ≤ 3 * N (v - x) := fun z hz l => by
    obtain ⟨-, a, b⟩ := w992543 hz hx (Nat.lt_succ_self _)
    have c : (z - x) ⬝ᵥ w814766 D.L x *ᵥ x ≤ N (z - x) * N (v - x) := le_trans (by
      rw [w128473, w805931, mulVec_sub, dotProduct_sub, sub_dotProduct z x (_ *ᵥ v)]; linarith) (abs_le.1 (m.kl (z - x) (v - x))).2
    have d := apply_nonneg N (z - x)
    rw [e] at a
    have := pow_le_pow_left₀ b (c.trans (mul_le_mul_of_nonneg_left η d)) 2
    by_contra o
    nlinarith
  have cf : Continuous fun z => -(z ⬝ᵥ w825663 D.L ℝ *ᵥ v) := (continuous_id.dotProduct continuous_const).neg
  obtain ⟨y, ⟨hy, w223984⟩, w544947⟩ := (w115587 (w396750 h) ((1 + N x) ^ 2) (S := {z ∈ D.X | -(z ⬝ᵥ w825663 D.L ℝ *ᵥ v) ≤ -(x ⬝ᵥ w825663 D.L ℝ *ᵥ v)})
    ((w062206 D.mem).2.inter (isClosed_le cf continuous_const)) fun z hz => (m.sq z).ge.trans (pow_le_pow_left₀ (apply_nonneg _ _) (by
      have := map_add_le_add N (z - x) x
      rw [sub_add_cancel] at this
      linarith [H z hz.1 hz.2]) 2)).exists_isMinOn ⟨x, hx, le_rfl⟩ cf.continuousOn
  have h' := w915505 hy
  have y2 := H y hy w223984
  have w501625 : ad D.L ℝ y *ᵥ v = 0 := eq_zero_of_mulVec_eq_zero (w084195 h) (dotProduct_eq_zero _ fun w => by
    have : -((ad D.L ℝ w * 1 + 1 * 0) *ᵥ y ⬝ᵥ w825663 D.L ℝ *ᵥ v) = 0 := v855993.w057009 (ad D.L ℝ w) 0 1
      ⟨⟨fun M => -(M *ᵥ y ⬝ᵥ w825663 D.L ℝ *ᵥ v), fun A B => by rw [add_mulVec, add_dotProduct, neg_add]⟩, fun r A => by
        simp only [smul_mulVec, smul_dotProduct, smul_neg, RingHom.id_apply]⟩ fun s => by
      rw [smul_zero, NormedSpace.exp_zero, mul_one, mul_one, ← w758509]
      refine (congrArg (fun z => -(z ⬝ᵥ w825663 D.L ℝ *ᵥ v)) (one_mulVec y)).trans_le ?_
      exact (le_total _ _).elim (fun o => w544947 ⟨w421469 _ hy, o⟩) w223984.trans
    rwa [mul_one, mul_zero, add_zero, w605519, neg_dotProduct, neg_neg, w519622, neg_eq_zero, dotProduct_comm] at this)
  have w822701 : ad D.L ℝ v *ᵥ y = 0 := by rw [w605519, w501625, neg_zero]
  obtain ⟨N', m'⟩ := w094086 h'
  have w372155 : N' (y - v) ≤ 1 / 2 := w705969 (by
    have := map_sub_le_add N (y - x) (v - x)
    rw [sub_sub_sub_cancel_right] at this
    refine (m'.sq _).trans_le ((m.v387518 y _).trans (le_trans (b := (1 + 1 / 5) ^ 4 * (1 / 5) ^ 2) ?_ (by norm_num)))
    gcongr <;> linarith)
  have w556408 : ∀ w, ad D.L ℝ v *ᵥ w = 0 → ad D.L ℝ y *ᵥ w = 0 := fun w z => m'.z _ (by
    have a := m'.w059037 (y - v) (ad D.L ℝ y *ᵥ w)
    rw [w550753, sub_mulVec, v511422 v, w822701, z, w611040, zero_mulVec, mulVec_zero, add_zero, sub_zero, w605519, map_neg_eq_map,
      (m'.pp _ (w383314 h' w)).1] at a
    nlinarith [apply_nonneg N' (ad D.L ℝ y *ᵥ w)])
  refine ⟨y, hy, by rw [e, e]; push_cast; nlinarith [apply_nonneg N (y - x)], fun z hz => ⟨fun o => ?_, fun o => o ▸ w822701⟩, w556408⟩
  obtain ⟨b, k, rfl⟩ := w217802 hz hy
  have t : w178655 D.L y *ᵥ (w353116 D.L y b - y) = w353116 D.L y b - y := by
    rw [mulVec_sub, w805931, w178655, add_mulVec, smul_mulVec, sq, ← mulVec_mulVec, w556408 _ o, mulVec_zero, smul_zero, add_zero,
      one_mulVec]
  have a := congrArg (w178655 D.L y *ᵥ ·) (w792183 k)
  simp only [mulVec_sub _ _ (_ *ᵥ _), mulVec_smul, (w582246 h'.1).w059037, t, show w178655 D.L y *ᵥ b = -b from k.1, w805931, w846479,
    neg_mulVec] at a
  linear_combination (norm := module) (2⁻¹ : ℝ) • a + (2⁻¹ : ℝ) • w792183 k⟩
end w581521.w817237
