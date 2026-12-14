import P.M08914
import P.M27034

namespace w595962

open w242173.K Matrix Complex w439130.w611278

variable {g N : ℕ}

private theorem w510315 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : w421579 Ω) (a b : V (Fin g)) (l : Fin g → ℤ) :
    ex (2 * (w356441 b l ⬝ᵥ w443008 Ω a)) * term Ω b l =
      ex (-(w040329 a.1 ⬝ᵥ w443008 Ω a)) * ex (sym b a) * term Ω (a + b) l := by
  rw [mul_assoc, w891065 h.1, ← mul_assoc, ← w340837, neg_add_cancel, w340790, one_mul]

private theorem w466874 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : w421579 Ω) (a : V (Fin g)) (b : w529675 (Fin g) N) :
    w899672 N (Ω, w443008 Ω a) (.inr b) (.inl (.inl true)) =
      ex (-(w040329 a.1 ⬝ᵥ w443008 Ω a)) * w855666 b * v761929 N Ω a b none := by
  simp only [w177509 (P := (Ω, w443008 Ω a)) h, Pi.smul_apply, smul_eq_mul, w393588, w485562, w510315 h, v761929,
    of_apply, w197430, Option.elim_none, ite_true, one_mul, tsum_mul_left]
  ring

private theorem w243101 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : w421579 Ω) (a : V (Fin g)) (b : w529675 (Fin g) N)
    (j : Fin g) : w899672 N (Ω, w443008 Ω a) (.inr b) (.inl (.inr j)) =
      ex (-(w040329 a.1 ⬝ᵥ w443008 Ω a)) * w855666 b * (v761929 N Ω a b (some j) - a.1 j * v761929 N Ω a b none) := by
  have e : ∑' l, w356441 (v749107 b) l j * term Ω (a + v749107 b) l =
      w324956 Ω (a + v749107 b) (some j) - a.1 j * w324956 Ω (a + v749107 b) none := by
    rw [w197430, w197430, ← tsum_mul_left, ← (w084119 h.2 _ _).of_norm.tsum_sub
      ((w084119 h.2 _ _).of_norm.mul_left _)]
    refine tsum_congr fun l => ?_
    simp only [w356441, Option.elim, Prod.fst_add, Pi.add_apply, ofReal_add]
    ring
  simp only [w177509 (P := (Ω, w443008 Ω a)) h, Pi.smul_apply, smul_eq_mul, w393588, w485562, w510315 h, v761929,
    of_apply, ite_true, mul_left_comm (w356441 _ _ _), tsum_mul_left, e]
  ring

theorem w538370 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : w421579 Ω) (a : V (Fin g)) : ∃ d : ℂ, 1 ≤ ‖d‖ ∧
    (∀ b : w529675 (Fin g) N, w304546 N Ω (w443008 Ω a) b = d * w855666 b * v779970 N Ω a b) ∧
      ∀ f, w867325 N f (Ω, w443008 Ω a) = d ^ (g + 1) * (∏ i, w855666 (f i)) * v466447 N Ω a f := by
  refine ⟨ex (-(w040329 a.1 ⬝ᵥ w443008 Ω a)), ?_, fun b => ?_, fun f => ?_⟩
  · rw [w929164, w443008, dotProduct_add, w256371, neg_im, add_im, ofReal_im, add_zero, w581028,
      w892125, mul_neg, neg_neg, Real.one_le_exp_iff]
    exact mul_nonneg Real.pi_pos.le (by simpa using h.2.posSemidef.dotProduct_mulVec_nonneg a.1)
  · exact w466874 h a b
  · rw [w867325, v466447, show ex (-(w040329 a.1 ⬝ᵥ w443008 Ω a)) ^ (g + 1) * ∏ i, w855666 (f i) =
      ∏ i, ex (-(w040329 a.1 ⬝ᵥ w443008 Ω a)) * w855666 (f i) by simp [Finset.prod_mul_distrib], ← det_mul_column,
      ← det_transpose, ← det_transpose (of _)]
    refine det_eq_of_forall_row_eq_smul_add_const (fun t => t.elim 0 fun j => -(a.1 j : ℂ)) none rfl fun t i => ?_
    cases t with
    | none => simpa [v779970] using w466874 h a (f i)
    | some j =>
      simp only [transpose_apply, of_apply, submatrix_apply, Option.elim_some, id, w243101 h]
      ring

theorem w668028 (hN : 2 * w493923 g ≤ N) : ∃ r c : ℝ, 0 < c ∧
    4 ^ g * r < Real.pi / (32 * (g + 1).factorial) ∧ ∀ P : w312489 g, v354052 P.1 →
      ∃ f, c * Real.exp (-(r * w090844 P.1)) ≤ ‖w867325 N f P‖ ^ 4 := by
  have L₀ : (0 : ℝ) < w493923 g := by
    unfold w493923
    positivity
  have hN' : 2 * (w493923 g : ℝ) ≤ N := by exact_mod_cast hN
  have N₀ : (0 : ℝ) < N := by linarith
  refine ⟨4 * (4 * Real.pi * (g + 1) * g ^ 2 / N ^ 2), (1 / (2 * N ^ g)) ^ 4, by positivity,
    lt_of_le_of_lt ?_ (w148074 g), fun P hP => ?_⟩
  · rw [Fintype.card_fin]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), mul_comm 4, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  obtain ⟨E, hE⟩ := hP.w499241.w867373
  obtain ⟨a, ha⟩ := E.surjective P.2
  obtain ⟨d, d₁, -, hd⟩ := w538370 (N := N) hP.w499241 a
  obtain ⟨f, hf⟩ := hP.w064698 (N := N) (by omega) a
  refine ⟨f, ?_⟩
  have e : ‖w867325 N f P‖ = ‖d‖ ^ (g + 1) * ‖v615937 P.1 fun i => a + v749107 (f i)‖ := by
    have e₁ : v466447 N P.1 a f = (∏ i, ex (sym (v749107 (f i)) a)) * v615937 P.1 fun i => a + v749107 (f i) :=
      det_mul_column _ _
    rw [show P = (P.1, w443008 P.1 a) by rw [← hE, ha], hd, e₁]
    simp [w855666, w256371, w929164]
  rw [mul_assoc 4, ← mul_neg, show (4 : ℝ) * _ = (4 : ℕ) * _ from rfl, Real.exp_nat_mul, ← mul_pow, e]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  exact hf.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ d₁)) (by positivity))

end w595962
