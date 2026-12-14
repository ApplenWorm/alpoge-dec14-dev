module
public import P.M27442
public import P.M18073

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open scoped Polynomial.Bivariate

namespace w439130.w250134

def w119141.w923518 (s : w119141) (Q : ℝ) : ℝ :=
  Q * (((s.σ.w095456 * s.β.d : ℕ) : ℝ) ^ 2 * 2 ^ (s.σ.w095456 * s.β.d) *
    ((((s.σ.w095456 * s.β.d : ℕ) : ℝ) * ((4 * s.w682452 : ℕ) : ℝ) + 1) *
      (2 * ((w406514 s.σ.g 4 : ℕ) + 1) * Q) ^ (s.σ.w095456 * s.β.d - 1)))

theorem w119141.w116232 (s : w119141) (c : ℝ) :
    ∃ c' : ℝ, 0 ≤ c' ∧ ∀ Q x : ℝ, 0 ≤ Q → 1 ≤ x → Q ≤ Real.exp (c * x) → s.w923518 Q ≤ Real.exp (c' * x) := by
  obtain ⟨n, hn⟩ : ∃ n, n = s.σ.w095456 * s.β.d := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (n : ℝ) ^ 2 * 2 ^ n * (((n : ℝ) * ((4 * s.w682452 : ℕ) : ℝ) + 1) *
      (2 * ((w406514 s.σ.g 4 : ℕ) + 1)) ^ (n - 1)) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  refine ⟨K + |c| * ((n - 1 + 1 : ℕ) : ℝ), add_nonneg hK0 (mul_nonneg (abs_nonneg c) (Nat.cast_nonneg _)), fun Q x hQ hx hQx => ?_⟩
  have hx0 : 0 ≤ x := by linarith
  have hQ' : Q ≤ Real.exp (|c| * x) :=
    hQx.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self c) hx0))
  have heq : s.w923518 Q = K * Q ^ (n - 1 + 1) := by
    rw [w119141.w923518, ← hn, hK, mul_pow]
    ring
  have h1 : K ≤ Real.exp (K * x) :=
    (by linarith [Real.add_one_le_exp K] : K ≤ Real.exp K).trans (Real.exp_le_exp.2 (by nlinarith))
  have h2 : Q ^ (n - 1 + 1) ≤ Real.exp (|c| * ((n - 1 + 1 : ℕ) : ℝ) * x) := by
    calc Q ^ (n - 1 + 1) ≤ Real.exp (|c| * x) ^ (n - 1 + 1) := pow_le_pow_left₀ hQ hQ' _
      _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
  rw [heq]
  calc K * Q ^ (n - 1 + 1) ≤ Real.exp (K * x) * Real.exp (|c| * ((n - 1 + 1 : ℕ) : ℝ) * x) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = Real.exp ((K + |c| * ((n - 1 + 1 : ℕ) : ℝ)) * x) := by rw [← Real.exp_add]; ring_nf

namespace w433795

variable {s : w119141} {d : ℕ} {la : s.σ.Γ → w566519 s.σ.g d} {X : w194980 s.σ.g d}
  {e : Fin (w738265 s.σ.g d) → X.K} (C : w433795 la X e) {f : w962455 s.σ.g → X.K}

theorem w745650 (hT : w177396) {Q : ℝ} {lam : w962455 s.σ.g → ℝ}
    (hf : ∀ k : v413650 s.σ.g, w707386 (X.w404988 k.1) ((C.w215121 hT).v922057 (X.w404988 k.1) k.1)
      ((C.w215121 hT).norm s.w387067 k.1) Q (fun a => f ⟨k, a⟩) fun a => lam ⟨k, a⟩)
    {v : InfinitePlace X.F} {t : w962455 s.σ.g → X.F} (w846707 : ∀ i, t i ≠ 0) (ht : ∀ i, lam i ≤ v (t i))
    (ht' : ∀ i, v (t i) ≤ 2 * lam i) {A : ℕ} {w389306 : X.F} (hq : ∀ i, v (w389306 ^ A) * lam i ≤ 1) {z : X.F} {B : ℝ}
    {pivot : Fin (w406514 s.σ.g 4)} (hpos : 0 < lam ⟨v413650.v715385 s.σ.g s.σ.two_le, pivot⟩)
    (hB : v z * s.w923518 Q ≤ B * lam ⟨v413650.v715385 s.σ.g s.σ.two_le, pivot⟩) :
    ∃ T : w559672 s, C.w040397 f T (T.v563462 A (fun i => (t i)⁻¹) w389306) z pivot v B := by
  classical
  have w835404 : ∀ i, f i ∈ X.w404988 i.1.1 := fun i => by
    rw [← (hf i.1).span_eq]
    exact Submodule.subset_span ⟨i.2, rfl⟩
  obtain ⟨c, γ, i, M, hc, hM, hMb⟩ := w979426.w338896 (C.w728106 hT 4)
    (hf (v413650.v715385 s.σ.g s.σ.two_le)) (v := v) (t := fun a => t ⟨v413650.v715385 s.σ.g s.σ.two_le, a⟩)
    (fun a => w846707 _) (fun a => ht' _)
  obtain ⟨T, hTi, w137398, w762939, w236722, w421249, w706548⟩ := w559672.w304049 (s := s) true false
    (L := w467293 (C.w110820 v)) (c := c) (fun l => (hc l).1) (fun l => (hc l).2.1)
    (i := i) (fun l => (hc l).2.2.trans s.w168852.1)
  refine ⟨T, ⟨hTi, fun η hη c' => ?_, ?_⟩⟩
  · rw [w762939] at hη
    have hr : (1 : ℝ) ≤ ((s.β.r : ℝ) + 2) ^ s.β.r := one_le_pow₀ (by linarith [(Nat.cast_nonneg s.β.r : (0 : ℝ) ≤ s.β.r)])
    rcases c' with j | b
    · have w890153 : v (T.v563462 A (fun i => (t i)⁻¹) w389306 (.inl j)) * lam j ≤ 1 := by
        simp only [w559672.v563462, hTi, ite_true]
        split_ifs
        · rw [map_inv₀, inv_mul_le_iff₀ (v.pos_iff.2 (w846707 j)), mul_one]
          exact ht j
        · exact hq j
      have hnorm : (C.v761929 η).v232916 v s.w387067 (C.w116414 f η (.inl j)) ≤ lam j :=
        ((C.w215121 hT).w126231 (k := j.1.1) hη (f j)).trans ((hf j.1).norm_le v j.2)
      rw [Frame.w226007]
      calc _ ≤ v (T.v563462 A (fun i => (t i)⁻¹) w389306 (.inl j)) * lam j :=
            mul_le_mul_of_nonneg_left hnorm (AbsoluteValue.nonneg _ _)
        _ ≤ 1 := w890153
        _ ≤ _ := hr
    cases b
    · have h0 : T.v563462 A (fun i => (t i)⁻¹) w389306 (.inr false) = 0 := by simp [w559672.v563462, w137398]
      rw [h0, Frame.w226007, map_zero, zero_mul]
      positivity
    · simp only [w559672.v563462, one_smul]
      exact C.w445987 hη _
  · have w890153 : ∀ a, T.v563462 A (fun i => (t i)⁻¹) w389306 (s.w158312 a) =
        (t ⟨v413650.v715385 s.σ.g s.σ.two_le, a⟩)⁻¹ := fun a => by
      simp [w559672.v563462, hTi, v413650.v715385]
    have w841431 : (Matrix.of fun l a => ((C.v761929 (T.line l)).w021049
        ((C.v761929 (T.line l)).triv 4 (f ⟨v413650.v715385 s.σ.g s.σ.two_le, a⟩) *
          ∏ c', (T.v563462 A (fun i => (t i)⁻¹) w389306 c' • C.w116414 f (T.line l) c') ^ (T.w986759 l c' : ℕ))).coeff
            (T.index l)) =
        Matrix.of fun l a => (C.v761929 (c l)).w475886 4
          (fun a => (t ⟨v413650.v715385 s.σ.g s.σ.two_le, a⟩)⁻¹ • f ⟨v413650.v715385 s.σ.g s.σ.two_le, a⟩) (γ l) (i l)
          (f ⟨v413650.v715385 s.σ.g s.σ.two_le, a⟩) := by
      ext l a
      simp only [Matrix.of_apply]
      rw [w706548 X.K (fun c' => T.v563462 A (fun i => (t i)⁻¹) w389306 c' • C.w116414 f (T.line l) c') l, w421249 l, w236722]
      simp only [w890153, Frame.w475886, w433795.w116414, map_smul]
      rfl
    obtain ⟨N, hN, hNM⟩ := C.w431803 w835404 T
      (fun a => by rw [w890153]; exact inv_ne_zero (w846707 _)) (w841431 ▸ hM)
    refine ⟨N, hN, fun j => ?_⟩
    rw [mul_assoc, hNM, map_mul]
    have hd : v (M pivot j) * lam ⟨v413650.v715385 s.σ.g s.σ.two_le, pivot⟩ ≤ s.w923518 Q := hMb pivot j
    refine le_of_mul_le_mul_right ?_ hpos
    calc v z * v (M pivot j) * lam ⟨v413650.v715385 s.σ.g s.σ.two_le, pivot⟩
        = v z * (v (M pivot j) * lam ⟨v413650.v715385 s.σ.g s.σ.two_le, pivot⟩) := mul_assoc _ _ _
      _ ≤ v z * s.w923518 Q := mul_le_mul_of_nonneg_left hd (apply_nonneg v z)
      _ ≤ _ := hB

end w433795

end w439130.w250134
