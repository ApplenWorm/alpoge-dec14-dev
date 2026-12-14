module

public import P.M91245
public import P.M31952
import P.M18818

namespace w357961.w534253.w357961.w080701.Sc
export _root_.w357961.w080701.Sc (w485201)
end w357961.w534253.w357961.w080701.Sc
namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w739528 w705811 w825825 w580555)
end w357961.w534253.w357961.w080701
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w080701
open _root_.w357961 _root_.w357961.w080701
open w903466 w849039

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {Γ : Type} [W.IsDense]
theorem w670055 [Fintype Γ] [AddCommGroup Γ] {δ τ : ℝ} {x : (w131897 → Γ) → W.M.F} (hx : Eqv x)
    {ϱ : ℝ≥0} (h : w838105 δ x fun E => ϱ • w851296 W E) {E E' : w131897 → Γ} (hE : w369767 E) (w745764 : w369767 E')
    (hτ : v780494 (fun ω => E ω ≠ E' ω) ≤ τ) (h2 : τ ≤ 1 / 2) :
    dist (x E) (x E') ≤ 2 * δ + 4 * ϱ * √(Real.binEntropy τ + τ * Real.log (Fintype.card Γ)) :=
  w963759 hx h hE w745764 hτ h2

private theorem w255792 (c : ℝ) (b : ℕ) : ∀ᶠ s : Sc in v620471, ∀ x : ℝ,
    x ≤ c * s.t * s.w485201 (2 * b + 1 + 1) * s.lam ^ 2 → √x ≤ s.w485201 b * s.lam := by
  filter_upwards [w739528 c 1 (2 * b), w580555] with s h ⟨ht, hl, _⟩ x hx
  rw [pow_one] at h
  have sq : s.w485201 b ^ 2 = s.w485201 (2 * b) := by rw [Sc.w485201, Sc.w485201, ← pow_mul, mul_comm]
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (by unfold Sc.w485201; positivity) (by linarith), ?_⟩
  rw [mul_pow, sq]; exact hx.trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))

theorem w933233 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a' : ℕ) : ∃ a : ℕ, ∀ᶠ s : Sc in v620471,
    ∀ (p : w353565 C₀ s.J) (W : w630197 p.1) [W.IsDense] (T : v298554 W n s.lam s.v066965) (j : ℕ), j < n →
    ∀ B : Box (s.v115716 n C₀ (ex n j + 1)) (s.v115716 n C₀ (ex n j)), ∃ z : W.M.F, v050344 (v908891 B.X B.Y) z ∧
      (∀ E, w648824 s E (w136914 B.Y) → dist z (s.w900349 • w851296 W B.X ⊞₂ s.w900349 • T.G j E) ≤ 1) ∧
      (w225675 (w962033 (w430135 (w938979 s.v066965 s.lam) B z)) ≤ s.w485201 a * s.lam →
        w681938 T j (s.w485201 a' * s.lam) (w963006 B.w864864 (w831599 B.w864864 (w430135 (w938979 s.v066965 s.lam) B z)))) := by
  refine ⟨2 * a' + 1 + 1, ?_⟩
  filter_upwards [w487545 n C₀, w180059 n h₀, w984633 h₀, w580555, w255792 6656 a', w825825 a',
    w825825 (2 * a' + 1 + 1)] with s ok sz hp ⟨ht, hl, _⟩ hs h1 h2 p W _ T j hj B
  have w702372 : 0 < s.lam := by linarith
  have t0 : 0 ≤ s.t := by linarith
  have w456038 : s.lam * (20 * s.lam)⁻¹ = 1 / 20 := by field_simp
  obtain ⟨z, w001209, w305471, sh⟩ :=
    w815388 (T := T) (ok p) (hp p) hj B (sz p _ _ (by unfold ex; omega) (by omega))
  simp only [w456038] at w305471 sh
  refine ⟨z, w001209, fun E hE => (w305471 E hE).trans (by norm_num), fun hπ => (sh _ hπ).mono ?_⟩
  have r := hs (256 * (20 * s.lam * s.t * (s.w485201 (2 * a' + 1 + 1) * s.lam + 6 * (1 / 20))))
    (by nlinarith [mul_nonneg (mul_nonneg w702372.le t0) (sub_nonneg.2 h2)])
  rw [Real.sqrt_mul (by norm_num), show (256 : ℝ) = 16 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)] at r
  linarith

theorem w785427 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a' : ℕ) : ∃ a : ℕ, ∀ᶠ s : Sc in v620471,
    ∀ (p : w353565 C₀ s.J) (W : w630197 p.1) [W.IsDense] (T : v298554 W n s.lam s.v066965) (j : ℕ), j < n →
    ∀ (B : Box (s.v115716 n C₀ (ex n (j + 1) + 1)) (s.v115716 n C₀ 1)) (δ : ℝ) (yh), w698470 T j δ yh →
    ∃ z : W.M.F, v050344 (v908891 B.X B.Y) z ∧
      (∀ E₁ E₂, w648824 s E₁ (w136914 B.X) → w648824 s E₂ (w136914 B.Y) →
        dist z (yh E₁ ⊞₂ s.w900349 • T.G j E₂) ≤ 4 * δ + 1) ∧
      (δ ≤ s.w485201 a * s.lam → w225675 (w962033 (w430135 (w938979 s.v066965 s.lam) B z)) ≤ s.w485201 a * s.lam →
        w225675 (w962033 (w831599 B.w864864 (w430135 (w938979 s.v066965 s.lam) B z))) ≤ s.w485201 a * s.lam →
        ∀ E, w648824 s E (w136914 B.w864864) →
          dist (w831599 B.w864864 (w430135 (w938979 s.v066965 s.lam) B z)) (T.q j E) ≤ s.w485201 a' * s.lam) := by
  obtain ⟨b, hb⟩ : ∃ b, b = 2 * (a' + 1) + 1 + 1 := ⟨_, rfl⟩
  refine ⟨2 * b + 1 + 1, ?_⟩
  filter_upwards [w487545 n C₀, w180059 n h₀, w984633 h₀, w580555, w705811, w739528 32 0 a',
    w825825 (a' + 1), w825825 (2 * b + 1 + 1), w255792 320 b,
    w255792 (22 * (8 * √(n + 1) + 22)) (a' + 1)]
    with s ok sz hp ⟨ht, hl, _⟩ ⟨pos, anti, _⟩ h32 h1 hA hr hq p W _ T j hj B δ yh mid
  have w702372 : 0 < s.lam := by linarith
  have t0 : 0 ≤ s.t := by linarith
  have k : s.lam * (20 * s.lam)⁻¹ = 1 / 20 ∧ 2 * s.lam * (20 * s.lam)⁻¹ = 1 / 10 :=
    ⟨by field_simp, by field_simp; norm_num⟩
  obtain ⟨z, w001209, w305471, last⟩ :=
    w431061 (ok p) (hp p) hj B (sz p 1 _ le_rfl (by unfold ex; omega)) mid
  simp only [k, pow_zero, mul_one, add_zero] at w305471 last h32
  refine ⟨z, w001209, fun E₁ E₂ h₁ h₂ => (w305471 E₁ E₂ h₁ h₂).trans (by linarith),
    fun hδ hπ hπ' E hE => ?_⟩
  have eA := mul_le_mul_of_nonneg_right (anti (by omega : b ≤ 2 * b + 1 + 1)) w702372.le
  have eB := mul_le_mul_of_nonneg_right (anti (by omega : a' + 1 ≤ b)) w702372.le
  have w866182 := mul_le_mul_of_nonneg_right h32 w702372.le
  have w400965 := mul_nonneg (pos b).le w702372.le
  have w517287 : s.w485201 b * s.lam ≤ s.t * s.lam :=
    mul_le_mul_of_nonneg_right ((anti b.zero_le).trans (by simp [Sc.w485201]; linarith)) w702372.le
  rw [← hb] at hq
  set w375465 := s.w485201 (2 * b + 1 + 1)
  set e := 4 * (w375465 * s.lam) + 4 * (1 / 20 : ℝ) with he
  have w := mul_le_mul_of_nonneg_left (show w375465 * s.lam + 3 * e ≤ 16 * (w375465 * s.lam) by linarith)
    (mul_nonneg w702372.le t0)
  have r := hr (20 * s.lam * s.t * (w375465 * s.lam + 3 * e)) (by nlinarith)
  have key := last _ e (22 * (s.w485201 b * s.lam)) (2 * s.lam * √(n + 1)) (by linarith) hπ hπ'
    (by linarith) le_rfl E hE
  have S0 : 0 ≤ s.lam * √(n + 1) := mul_nonneg w702372.le (Real.sqrt_nonneg _)
  have q := hq (22 * (s.w485201 b * s.lam) * (4 * (2 * s.lam * √(n + 1)) + 22 * (s.w485201 b * s.lam)))
    (by nlinarith [mul_nonneg (mul_nonneg w400965 S0) (show 0 ≤ s.t - 1 by linarith),
      mul_nonneg w400965 (sub_nonneg.2 w517287)])
  linarith

end w357961.w534253.w357961.w080701
