module

public import P.M98809
public import P.M44968
public import P.M59184

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v493898.w707759

open w357961 w357961.w080701 w357961.w560388 w903466

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {Dg : v873289 W}

theorem w865409 (w886607 : w911996 Dg) {n : ℕ} {σ Δ : Type} [Fintype σ] [DecidableEq σ]
    {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, w883580.w849085 n (A α)) {ϱ : ℝ≥0} (w041845 : ∀ α, ∀ μ ∈ v383305 p, A α 0 μ ≤ ϱ)
    {S : ℝ} (hS : 100 ≤ S) (w033741 : (ϱ : ℝ) ≤ S) {F f : w131897 → σ → ZMod (p ^ n)} (hF : w369767 F) {V : w131897 → Δ}
    (hV : Loc V) (hf : w704569 f V) (w463900 : Real.log (Fintype.card (σ → ZMod (p ^ n))) ≤ S ^ 2)
    (hpr : v780494 (fun ω => F ω ≠ f ω) ≤ S ^ (-77 : ℝ)) :
    ∃ y₀ : W.M.F, v050344 V y₀ ∧ dist (w883580.Cone.v896483 w886607 n A F) y₀ ≤ S ^ (-13 : ℝ) := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  set J : ℝ := S ^ 25 with w094489
  have w632629 : 0 < J := by positivity
  have w513829 : 2 ≤ (⟨J, 0⟩ : Sc).J := by
    show (2 : ℝ) ≤ S ^ 25
    have : S ≤ S ^ 25 := by
      calc S = S ^ 1 := (pow_one S).symm
        _ ≤ S ^ 25 := pow_le_pow_right₀ hS1 (by norm_num)
    linarith
  have hl : Real.log (Fintype.card (σ → ZMod (p ^ n))) ≤ (⟨J, 0⟩ : Sc).J := by
    show _ ≤ S ^ 25
    exact w463900.trans (pow_le_pow_right₀ hS1 (by norm_num))
  have w649543 : w838105 0 (w883580.Cone.v896483 w886607 n A) fun E => ϱ • w851296 W E :=
    w357961.w080701.v171196.1 (w883580.Cone.w717079 w886607 hA w041845)
  have w585491 : S ^ (-77 : ℝ) = (S ^ 77)⁻¹ := by
    rw [Real.rpow_neg hS0.le, ← Real.rpow_natCast]
    norm_num
  have hτ : S ^ (-77 : ℝ) + S ^ (-77 : ℝ) ≤ (⟨J, 0⟩ : Sc).J⁻¹ ^ 3 := by
    show _ ≤ (S ^ 25)⁻¹ ^ 3
    rw [w585491, inv_pow, ← pow_mul]
    have h2 : (2 : ℝ) ≤ S ^ 2 := by nlinarith
    have hp : (0 : ℝ) < S ^ 75 := by positivity
    have e : (S ^ 77 : ℝ) = S ^ 75 * S ^ 2 := by rw [← pow_add]
    rw [e, ← two_mul, mul_inv, show (25 * 3 : ℕ) = 75 by norm_num]
    have : (S ^ 2)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) h2
    have hi : 0 < (S ^ 75)⁻¹ := by positivity
    nlinarith
  have w752278 := w181844.w919661 (s := ⟨J, 0⟩) w513829 hl (w883580.Cone.w339247 w886607 hA).eqv w649543 hF hV hf hpr hτ
  refine ⟨w831599 V (w883580.Cone.v896483 w886607 n A F), w181844.w348128 V _, w752278.trans ?_⟩
  have ha0 : (0 : ℝ) ≤ J⁻¹ ^ 3 := by positivity
  have w350689 : J⁻¹ ^ 3 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  have w427748 := w883580.w423174 ha0 w350689
  have hr : (J⁻¹ ^ 3) ^ ((3 : ℝ) / 4) ≤ (J⁻¹ ^ 3) ^ ((2 : ℝ) / 3) :=
    Real.rpow_le_rpow_of_exponent_ge (by positivity) w350689 (by norm_num)
  have h23 : (J⁻¹ ^ 3) ^ ((2 : ℝ) / 3) = J⁻¹ ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have w303204 : J⁻¹ ^ 3 * J = J⁻¹ ^ 2 := by
    field_simp
  have w528198 : w181844.w927159 ⟨J, 0⟩ ≤ 2 * J⁻¹ := by
    unfold w181844.w927159
    show √(Real.binEntropy (J⁻¹ ^ 3) + J⁻¹ ^ 3 * J) ≤ 2 * J⁻¹
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have h13 : S ^ (-13 : ℝ) = (S ^ 13)⁻¹ := by
    rw [Real.rpow_neg hS0.le, ← Real.rpow_natCast]
    norm_num
  rw [h13]
  have w729198 : (0 : ℝ) ≤ ϱ := ϱ.2
  have w424931 : 2 * 0 + 4 * (ϱ : ℝ) * w181844.w927159 ⟨J, 0⟩ ≤ 8 * S * J⁻¹ := by
    have := mul_le_mul w033741 w528198 (w181844.w263417 _) hS0.le
    nlinarith
  refine w424931.trans ?_
  rw [w094489, show (S ^ 25 : ℝ) = S ^ 13 * S ^ 12 by rw [← pow_add], mul_inv]
  have h12 : 8 * S ≤ S ^ 12 := by
    have : S ^ 2 ≤ S ^ 12 := pow_le_pow_right₀ hS1 (by norm_num)
    nlinarith
  have hi : 0 < (S ^ 13)⁻¹ := by positivity
  have w843367 : 0 < S ^ 12 := by positivity
  calc 8 * S * ((S ^ 13)⁻¹ * (S ^ 12)⁻¹) = (S ^ 13)⁻¹ * (8 * S / S ^ 12) := by ring
    _ ≤ (S ^ 13)⁻¹ * 1 := by
        gcongr
        rw [div_le_one w843367]
        exact h12
    _ = (S ^ 13)⁻¹ := mul_one _

end w920300.v493898.w707759
