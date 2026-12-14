module
public import P.M94780

noncomputable section

namespace w439130.w611278

open Matrix Complex MvPolynomial Filter Topology

variable {g : ℕ}

private def w824658 (u : Fin g → ℂ) : (Fin g → Fin g → ℂ) →L[ℂ] ℂ :=
  ∑ i, ∑ j, (Real.pi * I * u i * u j) •
    ((ContinuousLinearMap.proj j : (Fin g → ℂ) →L[ℂ] ℂ).comp (ContinuousLinearMap.proj i))

private lemma w750350 (u : Fin g → ℂ) (τ : Fin g → Fin g → ℂ) :
    w824658 u τ = ∑ i, ∑ j, Real.pi * I * u i * u j * τ i j := by
  simp [w824658]

private lemma w705841 (u : Fin g → ℂ) (τ : Fin g → Fin g → ℂ) :
    Real.pi * I * (u ⬝ᵥ Matrix.of τ *ᵥ u) = w824658 u τ := by
  rw [w750350]
  simp only [dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma w764990 (u : Fin g → ℂ) (D : Matrix (Fin g) (Fin g) ℂ) :
    eval u (w825032 D) = w824658 u (Matrix.of.symm D) := by
  rw [w750350]
  simp only [w825032, map_mul, map_sum, eval_C, eval_X, Finset.mul_sum,
    Matrix.of_symm_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private def w787679 {M : ℕ} (c : w935068 g M) (u : Fin g → ℂ) : ℂ :=
  2 * Real.pi * I * (u ⬝ᵥ fun j => ((c.2 j : ℕ) : ℂ) / M)

private lemma w899445 (M : ℕ) (P : MvPolynomial (Fin g) ℂ) (τ : Fin g → Fin g → ℂ)
    (c : w935068 g M) (n : Fin g → ℤ) :
    w302433 M P (Matrix.of τ) c n = eval (w659792 c n) P *
      exp (w824658 (w659792 c n) τ + w787679 c (w659792 c n)) := by
  rw [w302433, w705841, w787679]

private lemma w232976 (M : ℕ) (P Q : MvPolynomial (Fin g) ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : w935068 g M) (n : Fin g → ℤ) :
    w302433 M (P * Q) τ c n =
      eval (w659792 c n) Q * w302433 M P τ c n := by
  simp only [w302433, eval_mul]
  ring

private lemma w289361 (M : ℕ) (P : MvPolynomial (Fin g) ℂ) (c : w935068 g M)
    (n : Fin g → ℤ) (τ : Fin g → Fin g → ℂ) :
    HasFDerivAt (fun τ : Fin g → Fin g → ℂ => w302433 M P (Matrix.of τ) c n)
      (w302433 M P (Matrix.of τ) c n • w824658 (w659792 c n)) τ := by
  simp_rw [w899445]
  have := (((w824658 (w659792 c n)).hasFDerivAt (x := τ)).add_const
    (w787679 c (w659792 c n))).cexp.const_mul (eval (w659792 c n) P)
  convert this using 1
  rw [smul_smul]

private lemma w194154 (u : Fin g → ℂ) :
    ‖w824658 u‖ ≤ ∑ i, ∑ j, Real.pi * ‖u i * u j‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun τ => ?_
  rw [w750350, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have hτ : ‖τ i j‖ ≤ ‖τ‖ := (norm_le_pi_norm (τ i) j).trans (norm_le_pi_norm τ i)
  calc ‖(Real.pi : ℂ) * I * u i * u j * τ i j‖ = Real.pi * ‖u i * u j‖ * ‖τ i j‖ := by
        simp only [norm_mul, Complex.norm_I, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le]
        ring
    _ ≤ Real.pi * ‖u i * u j‖ * ‖τ‖ := by gcongr

private lemma w237733 (M : ℕ) (P : MvPolynomial (Fin g) ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (c : w935068 g M) (n : Fin g → ℤ) :
    ‖w302433 M P τ c n • w824658 (w659792 c n)‖ ≤
      ∑ i, ∑ j, Real.pi * ‖w302433 M (P * (X i * X j)) τ c n‖ := by
  rw [norm_smul]
  refine (mul_le_mul_of_nonneg_left (w194154 _) (norm_nonneg _)).trans
    (le_of_eq ?_)
  simp only [Finset.mul_sum, w232976, norm_mul, eval_mul, eval_X]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma w004471 (hS : w414686) (M : ℕ)
    (P : MvPolynomial (Fin g) ℂ) (c : w935068 g M) (τ₀ : Fin g → Fin g → ℂ)
    (w242663 : Matrix.of τ₀ ∈ w069772 g) :
    Summable (fun n =>
      w302433 M P (Matrix.of τ₀) c n • w824658 (w659792 c n)) ∧
    HasFDerivAt (fun τ : Fin g → Fin g → ℂ => w983426 M P (Matrix.of τ) c)
      (∑' n, w302433 M P (Matrix.of τ₀) c n • w824658 (w659792 c n))
      τ₀ := by
  obtain ⟨U, hU, b, hb, w105713⟩ := hS g M P (Matrix.of τ₀) w242663
  choose V hV w hw hwV using fun i j : Fin g => hS g M (P * (X i * X j)) (Matrix.of τ₀) w242663
  have w392376 : Continuous (Matrix.of : (Fin g → Fin g → ℂ) → Matrix (Fin g) (Fin g) ℂ) :=
    continuous_id
  have w000881 : ∀ᶠ τ in 𝓝 τ₀, Matrix.of τ ∈ U ∧ ∀ i j, Matrix.of τ ∈ V i j :=
    (w392376.tendsto τ₀).eventually (Filter.Eventually.and hU
      (Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => hV i j))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 w000881
  have hu : Summable fun n => ∑ i, ∑ j, Real.pi * w i j n :=
    summable_sum fun i _ => summable_sum fun j _ => (hw i j).mul_left _
  have hf' : ∀ n τ, τ ∈ Metric.ball τ₀ ε →
      ‖w302433 M P (Matrix.of τ) c n • w824658 (w659792 c n)‖ ≤
        ∑ i, ∑ j, Real.pi * w i j n :=
    fun n τ hτ => (w237733 M P (Matrix.of τ) c n).trans
      (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hwV i j _ ((hball τ hτ).2 i j) c n) Real.pi_pos.le)
  have h₀ : τ₀ ∈ Metric.ball τ₀ ε := Metric.mem_ball_self hε
  refine ⟨hu.of_norm_bounded fun n => hf' n τ₀ h₀, ?_⟩
  exact hasFDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball τ₀ ε).isPreconnected (fun n τ _ => w289361 M P c n τ) hf' h₀
    (hb.of_norm_bounded fun n => w105713 _ (hball τ₀ h₀).1 c n) h₀

public theorem w187026 : w334149 := by
  intro hS g M P c
  have hD : ∀ τ ∈ w069772 g, ∀ D : Matrix (Fin g) (Fin g) ℂ,
      HasDerivAt (fun t : ℂ => w983426 M P (τ + t • D) c)
        (w983426 M (P * w825032 D) τ c) 0 := by
    intro τ hτ D
    have hτ' : Matrix.of (Matrix.of.symm τ) ∈ w069772 g := by simpa using hτ
    obtain ⟨hsum, hF⟩ := w004471 hS M P c _ hτ'
    have w706694 : HasDerivAt (fun t : ℂ => Matrix.of.symm τ + t • Matrix.of.symm D)
        (Matrix.of.symm D) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Matrix.of.symm D)).const_add
        (Matrix.of.symm τ)
    have hcomp := hF.comp_hasDerivAt_of_eq (x := (0 : ℂ)) w706694 (by simp)
    have w107972 := ((ContinuousLinearMap.apply ℂ ℂ (Matrix.of.symm D)).hasSum
      hsum.hasSum).tsum_eq
    simp only [ContinuousLinearMap.apply_apply, _root_.smul_apply, smul_eq_mul]
      at w107972
    rw [← w107972] at hcomp
    convert hcomp using 1
    · funext t
      simp only [Function.comp_apply]
      congr 1
    · unfold w983426
      refine tsum_congr fun n => ?_
      rw [w232976, w764990, mul_comm]
      simp
  refine ⟨fun τ hτ D => (hD τ hτ D).differentiableAt, fun τ hτ => ?_, fun τ hτ => ?_, hD⟩
  · have hτ' : Matrix.of (Matrix.of.symm τ) ∈ w069772 g := by simpa using hτ
    have hsymm : Continuous
        (Matrix.of.symm : Matrix (Fin g) (Fin g) ℂ → (Fin g → Fin g → ℂ)) := continuous_id
    have := ((w004471 hS M P c _ hτ').2.continuousAt.comp_of_eq
      hsymm.continuousAt rfl).continuousWithinAt (s := w069772 g)
    simpa [Function.comp_def] using this
  · exact (w004471 hS M P c τ hτ).2.differentiableAt.differentiableWithinAt

end w439130.w611278
