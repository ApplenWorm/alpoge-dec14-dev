module
public import P.M40439
public import P.M10306
public import P.M10997

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups NNReal Manifold

private theorem w367972 (p : ℕ) :
    w935909 p 0 (fun _ => (1 : ℂ)) fun n => if n = 0 then 1 else 0 := by
  refine ⟨mdifferentiable_const, fun τ => ?_⟩
  convert hasSum_ite_eq (0 : ℕ) (1 : ℂ) using 1
  · funext n
    split_ifs with hn <;> simp [hn]
  · simp

private theorem w935909.v749812 {p B : ℕ} {f : ℍ → ℂ} {φ : ℕ → ℂ}
    (hf : w935909 p B f φ) (c : ℂ) :
    w935909 p B (fun τ => f τ - c) fun n => φ n - if n = B then c else 0 := by
  refine ⟨hf.1.sub mdifferentiable_const, fun τ => ?_⟩
  have hc : HasSum (fun n => (if n = B then c else 0) * Function.Periodic.qParam p τ ^ n)
      (Function.Periodic.qParam p τ ^ B * c) := by
    convert hasSum_ite_eq B (c * Function.Periodic.qParam p τ ^ B) using 1
    · funext n
      split_ifs with hn <;> simp [hn]
    · ring
  convert (hf.2 τ).sub hc using 1
  · funext n
    ring
  · ring

private theorem w935909.mul {p a b : ℕ} {f g : ℍ → ℂ} {φ ψ : ℕ → ℂ}
    (hf : w935909 p a f φ) (hg : w935909 p b g ψ) :
    w935909 p (a + b) (fun τ => f τ * g τ)
      fun n => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, φ x.1 * ψ x.2 := by
  refine ⟨hf.1.mul hg.1, fun τ => ?_⟩
  convert ModularForm.w358625 (hf.2 τ) (hg.2 τ) using 1
  beta_reduce
  ring

private theorem w739899 (w445303 : w032589) (k : Fin 3) {p : ℕ} [Fact p.Prime]
    (A : Subring ℂ) (hA : (w012249 p : Set ℂ) ⊆ A) {v : Fin 2 → ZMod p}
    (w573381 : v ≠ 0) {c : ℂ} (hc : c ∈ A) (μ : ℕ) :
    ∃ (B : ℕ) (φ : ℕ → ℂ), (∀ n, φ n ∈ A) ∧
      w935909 p B (fun z => ((w258430 k p : ℂ) * w709496 k p v z - c) ^ μ) φ := by
  obtain ⟨β, hβ, w354342⟩ := w445303 k p v w573381
  have h1 := w354342.v749812 c
  have w576147 : ∀ n, (β n - if n = p then c else 0) ∈ A := fun n =>
    A.sub_mem (hA (hβ n)) (by split_ifs; exacts [hc, A.zero_mem])
  induction μ with
  | zero =>
    refine ⟨0, fun n => if n = 0 then 1 else 0, fun n => ?_, by simpa using w367972 p⟩
    dsimp only
    split_ifs
    exacts [A.one_mem, A.zero_mem]
  | succ m ih =>
    obtain ⟨B, φ, hφ, h⟩ := ih
    refine ⟨B + p, fun n => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
      φ x.1 * (β x.2 - if x.2 = p then c else 0),
      fun n => A.sum_mem fun x _ => A.mul_mem (hφ _) (w576147 _), ?_⟩
    simpa only [pow_succ] using h.mul h1

theorem w239935 (w144036 : w341627) (k : Fin 3) (p : ℕ) [Fact p.Prime] {ι : Type}
    (S : Finset ι) (v : ι → Fin 2 → ZMod p) (c : ι → ℂ) (μ : ℕ) (γ : SL(2, ℤ)) (z : ℍ) :
    ∏ i ∈ S, ((w258430 k p : ℂ) * w709496 k p (v i) (γ • z) - c i) ^ μ =
      ∏ i ∈ S, ((w258430 k p : ℂ) *
        w709496 k p (((γ⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec (v i)) z - c i) ^ μ := by
  have h1 : γ.1.map ((↑) : ℤ → ZMod p) * (γ⁻¹).1.map ((↑) : ℤ → ZMod p) = 1 := by
    change γ.1.map (Int.castRingHom (ZMod p)) * (γ⁻¹).1.map (Int.castRingHom (ZMod p)) = 1
    rw [← Matrix.map_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.map_one _ (map_zero _) (map_one _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← w144036 k p γ (((γ⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec (v i)) z, Matrix.mulVec_mulVec, h1,
    Matrix.one_mulVec]

theorem w466417 (w445303 : w032589) (k : Fin 3) {p : ℕ} [Fact p.Prime]
    (A : Subring ℂ) (hA : (w012249 p : Set ℂ) ⊆ A) {ι : Type} (S : Finset ι)
    (v : ι → Fin 2 → ZMod p) (w573381 : ∀ i ∈ S, v i ≠ 0) (c : ι → ℂ) (hc : ∀ i ∈ S, c i ∈ A) (μ : ℕ) :
    ∃ (B : ℕ) (φ : ℕ → ℂ), (∀ n, φ n ∈ A) ∧ w935909 p B
      (fun z => ∏ i ∈ S, ((w258430 k p : ℂ) * w709496 k p (v i) z - c i) ^ μ) φ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, fun n => if n = 0 then 1 else 0, fun n => ?_, by simpa using w367972 p⟩
    dsimp only
    split_ifs
    exacts [A.one_mem, A.zero_mem]
  | insert i S hi ih =>
    obtain ⟨B, φ, hφ, h⟩ := ih (fun j hj => w573381 j (Finset.mem_insert_of_mem hj))
      (fun j hj => hc j (Finset.mem_insert_of_mem hj))
    obtain ⟨B', ψ, hψ, h'⟩ := w739899 w445303 k A hA
      (w573381 i (Finset.mem_insert_self i S)) (hc i (Finset.mem_insert_self i S)) μ
    refine ⟨B' + B, fun n => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, ψ x.1 * φ x.2,
      fun n => A.sum_mem fun x _ => A.mul_mem (hψ _) (hφ _), ?_⟩
    simpa only [Finset.prod_insert hi] using h'.mul h

theorem w258278 (w445303 : w032589) (k : Fin 3) {p : ℕ} [Fact p.Prime]
    {ι : Type} (S : Finset ι) (v : ι → Fin 2 → ZMod p) (w573381 : ∀ i ∈ S, v i ≠ 0) (c : ι → ℂ) (μ : ℕ)
    {i₀ : ι} (hi₀ : i₀ ∈ S) (z₀ : ℍ) (hz₀ : c i₀ = w258430 k p * w709496 k p (v i₀) z₀) :
    ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ (z : ℍ) (ε : ℝ), ε < r₀ → dist z z₀ ≤ ε →
      ‖∏ i ∈ S, ((w258430 k p : ℂ) * w709496 k p (v i) z - c i) ^ μ‖ ≤ C * ε ^ μ := by
  classical
  have w682920 : ∀ i ∈ S, MDiff fun z => (w258430 k p : ℂ) * w709496 k p (v i) z - c i :=
    fun i hi => (w445303 k p (v i) (w573381 i hi)).choose_spec.2.1.sub mdifferentiable_const
  set f : ℍ → ℂ := fun z => (w258430 k p : ℂ) * w709496 k p (v i₀) z - c i₀ with hf
  have w029106 : f z₀ = 0 := by simp only [hf, hz₀, sub_self]
  obtain ⟨C₁, δ₁, hδ₁, hC₁⟩ := w961976 (w682920 i₀ hi₀) z₀
  set w706793 : ℍ → ℂ := fun z => ∏ i ∈ S.erase i₀,
    ((w258430 k p : ℂ) * w709496 k p (v i) z - c i) ^ μ with w432870
  have w797648 : Continuous w706793 := continuous_finsetProd _ fun i hi =>
    (w682920 i (Finset.mem_of_mem_erase hi)).continuous.pow _
  obtain ⟨δ₂, hδ₂, hR₂⟩ := Metric.continuous_iff.1 w797648 z₀ 1 one_pos
  refine ⟨(max C₁ 0) ^ μ * (‖w706793 z₀‖ + 1), min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z ε hε hz => ?_⟩
  have w579870 : 0 ≤ dist z z₀ := dist_nonneg
  have hz₁ : dist z z₀ < δ₁ := lt_of_le_of_lt hz (hε.trans_le (min_le_left _ _))
  have hz₂ : dist z z₀ < δ₂ := lt_of_le_of_lt hz (hε.trans_le (min_le_right _ _))
  have hfz : ‖f z‖ ≤ max C₁ 0 * ε :=
    calc ‖f z‖ = ‖f z - f z₀‖ := by rw [w029106, sub_zero]
      _ ≤ C₁ * dist z z₀ := hC₁ z hz₁
      _ ≤ max C₁ 0 * dist z z₀ := mul_le_mul_of_nonneg_right (le_max_left _ _) w579870
      _ ≤ max C₁ 0 * ε := mul_le_mul_of_nonneg_left hz (le_max_right _ _)
  have w184270 : ‖w706793 z‖ ≤ ‖w706793 z₀‖ + 1 := by
    have h := hR₂ z hz₂
    rw [dist_eq_norm] at h
    linarith [norm_sub_norm_le (w706793 z) (w706793 z₀)]
  have hsplit : ∏ i ∈ S, ((w258430 k p : ℂ) * w709496 k p (v i) z - c i) ^ μ =
      f z ^ μ * w706793 z :=
    (Finset.mul_prod_erase S (fun i => ((w258430 k p : ℂ) * w709496 k p (v i) z - c i) ^ μ)
      hi₀).symm
  rw [hsplit, norm_mul, norm_pow]
  calc ‖f z‖ ^ μ * ‖w706793 z‖ ≤ (max C₁ 0 * ε) ^ μ * (‖w706793 z₀‖ + 1) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hfz _) w184270 (norm_nonneg _)
          (pow_nonneg (mul_nonneg (le_max_right _ _) (w579870.trans hz)) _)
    _ = (max C₁ 0) ^ μ * (‖w706793 z₀‖ + 1) * ε ^ μ := by rw [mul_pow]; ring

end w387988
