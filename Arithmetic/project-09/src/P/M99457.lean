module
public import P.M45816
public import P.M75951
import P.M87672
public import P.M06503
public import P.M25528
public import P.M37473

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
variable [w439130.v113175.v080436]
open w903466 w849039
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {Γ : Type} [W.IsDense]
private theorem _root_.w439130.v113175.w255792 (c : ℝ) (b : ℕ)
    (hT : c ≤ w439130.v113175.v080436.T) : ∀ᶠ s : Sc in w439130.v113175.v620471, ∀ x : ℝ,
    x ≤ c * s.t * s.w485201 (2 * b + 1 + 1) * s.lam ^ 2 → √x ≤ s.w485201 b * s.lam := by
  filter_upwards [w439130.v113175.w739528 c 1 (2 * b) hT,
    w439130.v113175.w705811,
    w439130.v113175.w194841 0 (w439130.v113175.w056155 (by norm_num))] with s h ⟨pos, _⟩ hl x hx
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (pos b).le hl, hx.trans ?_⟩
  rw [mul_pow, show s.w485201 b ^ 2 = s.w485201 (2 * b) from (pow_mul' _ 2 b).symm]
  exact mul_le_mul_of_nonneg_right (by simpa only [pow_one] using h) (sq_nonneg _)
theorem _root_.w439130.v113175.w933233 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a' : ℕ)
    [w439130.v113175.w488775 (n : ℝ)] [w439130.v113175.w488775 (C₀ : ℝ)] (w191378 : 2 * a' + 5 ≤ w439130.v113175.v080436.al) : ∃ a : ℕ, a = 2 * a' + 4 ∧ (∀ᶠ s : Sc in w439130.v113175.v620471, ∀ (p : w353565 C₀ s.J)
    (W : w630197 p.1) [W.IsDense] (T : v298554 W n s.lam s.v066965) (j : ℕ), j < n →
    ∀ B : Box (s.v115716 n C₀ (ex n j + 1)) (s.v115716 n C₀ (ex n j)), ∃ z : W.M.F, v050344 (v908891 B.X B.Y) z ∧
      (∀ E, w648824 s E (w136914 B.Y) → dist z (s.w900349 • w851296 W B.X ⊞₂ s.w900349 • T.G j E) ≤ 1) ∧
      (w225675 (w962033 (w430135 (w938979 s.v066965 s.lam) B z)) ≤ s.w485201 a * s.lam →
        w681938 T j (s.w485201 a' * s.lam) (w963006 B.w864864 (w831599 B.w864864 (w430135 (w938979 s.v066965 s.lam) B z))))) := by
  refine ⟨2 * (a' + 1) + 1 + 1, by omega, ?_⟩
  filter_upwards [w439130.v113175.w984633 h₀,
    w439130.v113175.w487545 n C₀,
    w439130.v113175.w186729 n h₀,
    w439130.v113175.w580555,
    w439130.v113175.w255792 40 (a' + 1) (w439130.v113175.w056155 (by norm_num)),
    w439130.v113175.w739528 3 0 a' (w439130.v113175.w056155 (by norm_num)),
    w439130.v113175.w825825 (a' + 1) (w439130.v113175.v836415 (by intro _ _; omega)),
    w439130.v113175.w825825 (2 * (a' + 1) + 1 + 1) (w439130.v113175.v836415 (by intro _ _; omega))] with s hp ok sz ⟨ht, w326185, _⟩ root last one one' p W _ T j hj B
  clear w191378
  have hl : 0 < s.lam := by linarith
  have w353121 : s.lam * (20 * s.lam)⁻¹ = 1 / 20 := by field_simp
  obtain ⟨z, w001209, w305471, main⟩ := w815388 (T := T) (ok p) (hp p) hj B (sz p _ _ (by unfold ex; omega) (lt_add_one _))
  rw [w353121] at w305471 main
  refine ⟨z, w001209, fun E hE => (w305471 E hE).trans (by norm_num), fun hπ => (main _ hπ).mono ?_⟩
  have := root (20 * s.lam * s.t * (s.w485201 (2 * (a' + 1) + 1 + 1) * s.lam + 6 * (1 / 20)))
    (by nlinarith [mul_pos hl (by linarith : 0 < s.t)])
  have := mul_le_mul_of_nonneg_right last hl.le
  simp only [pow_zero, mul_one, add_zero] at this
  linarith
theorem _root_.w439130.v113175.w785427 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a' : ℕ)
    [w439130.v113175.w488775 (n : ℝ)] [w439130.v113175.w488775 (C₀ : ℝ)] (w191378 : 4 * a' + 11 ≤ w439130.v113175.v080436.al) : ∃ a : ℕ, a = 4 * a' + 10 ∧ (∀ᶠ s : Sc in w439130.v113175.v620471, ∀ (p : w353565 C₀ s.J)
    (W : w630197 p.1) [W.IsDense] (T : v298554 W n s.lam s.v066965) (j : ℕ), j < n →
    ∀ (B : Box (s.v115716 n C₀ (ex n (j + 1) + 1)) (s.v115716 n C₀ 1)) (δ : ℝ) (yh), w698470 T j δ yh →
    ∃ z : W.M.F, v050344 (v908891 B.X B.Y) z ∧
      (∀ E₁ E₂, w648824 s E₁ (w136914 B.X) → w648824 s E₂ (w136914 B.Y) → dist z (yh E₁ ⊞₂ s.w900349 • T.G j E₂) ≤ 4 * δ + 1) ∧
      (δ ≤ s.w485201 a * s.lam → w225675 (w962033 (w430135 (w938979 s.v066965 s.lam) B z)) ≤ s.w485201 a * s.lam →
        w225675 (w962033 (w831599 B.w864864 (w430135 (w938979 s.v066965 s.lam) B z))) ≤ s.w485201 a * s.lam →
        ∀ E, w648824 s E (w136914 B.w864864) → dist (w831599 B.w864864 (w430135 (w938979 s.v066965 s.lam) B z)) (T.q j E) ≤ s.w485201 a' * s.lam)) := by
  set c := a' + 1
  set b := 2 * c + 1 + 1
  refine ⟨2 * b + 1 + 1, by omega, ?_⟩
  filter_upwards [w439130.v113175.w984633 h₀,
    w439130.v113175.w487545 n C₀,
    w439130.v113175.w186729 n h₀,
    w439130.v113175.w580555,
    w439130.v113175.w255792 320 b (w439130.v113175.w056155 (by norm_num)),
    w439130.v113175.w255792 572 c (w439130.v113175.w056155 (by norm_num)),
    w439130.v113175.w739528 17 0 a' (w439130.v113175.w056155 (by norm_num)),
    w439130.v113175.w825825 (2 * b + 1 + 1) (w439130.v113175.v836415 (by intro _ _; omega)),
    w439130.v113175.w705811,
    w439130.v113175.w028810 (2 * √(n + 1)) (w439130.v113175.w769880 n)] with
    s hp ok sz ⟨ht, w326185, _⟩ root w728843 last one ⟨_, anti, _⟩ hn p W _ T j hj B δ yh mid
  clear w191378
  have hl : 0 < s.lam := by linarith
  have w353121 : s.lam * (20 * s.lam)⁻¹ = 1 / 20 := by field_simp
  obtain ⟨z, w001209, w305471, main⟩ := w431061 (ok p) (hp p) hj B (sz p _ _ le_rfl (by unfold ex; omega)) mid
  simp only [mul_assoc 2 s.lam, w353121] at w305471 main
  refine ⟨z, w001209, fun E₁ E₂ h₁ h₂ => (w305471 E₁ E₂ h₁ h₂).trans (by norm_num), fun hδ hπ hπ' E hE => ?_⟩
  set x := s.w485201 (2 * b + 1 + 1) * s.lam with hx
  have w037897 : x ≤ s.w485201 b * s.lam := mul_le_mul_of_nonneg_right (anti (by omega)) hl.le
  have w281531 : s.w485201 b * s.lam ≤ s.w485201 c * s.lam := mul_le_mul_of_nonneg_right (anti (by omega)) hl.le
  have w595534 : s.w485201 b * s.lam ≤ s.lam * s.t := by
    have : s.w485201 b ≤ 1 := anti (Nat.zero_le b) |>.trans_eq (pow_zero _)
    nlinarith
  have r₁ := root (20 * s.lam * s.t * (x + 3 * (5 * x))) (le_of_eq (by rw [hx]; ring))
  have r₂ := w728843 (22 * (s.w485201 b * s.lam) * (4 * (s.lam * s.t) + 22 * (s.w485201 b * s.lam))) (by nlinarith)
  have := main x (5 * x) (22 * (s.w485201 b * s.lam)) (s.lam * s.t) (by linarith) hπ hπ' (by linarith) (by nlinarith) E hE
  have w656958 := mul_le_mul_of_nonneg_right last hl.le
  simp only [pow_zero, mul_one, add_zero] at w656958
  linarith
end w357961.w080701
