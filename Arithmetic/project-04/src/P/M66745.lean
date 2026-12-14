import P.M66415

noncomputable section

open Filter Topology

namespace w439130.w705092.Core.w178262.w424462

open w772194 (v506607 w142498)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : w166840 X n}

omit [TopologicalSpace X] in
private lemma w944152 (x : X) : 0 ≤ U.α x := by
  unfold w166840.α
  apply Real.log_nonneg
  have : 0 ≤ w142498 (U.p x) := Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

theorem w756206 (φ : X → ℝ) : (fun _ => (0 : ℂ)) ∈ U.v832321 φ :=
  ⟨fun _ _ _ => differentiableOn_const 0, fun _ _ => rfl, 0, fun x _ => by simp⟩

theorem w194119 {φ : X → ℝ} {f g : X → ℂ} (hf : f ∈ U.v832321 φ) (hg : g ∈ U.v832321 φ) :
    (fun z => f z + g z) ∈ U.v832321 φ := by
  obtain ⟨hfh, w029106, C₁, hC₁⟩ := hf
  obtain ⟨hgh, hg0, C₂, hC₂⟩ := hg
  refine ⟨fun O σ h => (hfh O σ h).add (hgh O σ h), fun x hx => by simp [w029106 x hx, hg0 x hx],
    2 * C₁ + 2 * C₂, fun x hx => ?_⟩
  have h1 := hC₁ x hx
  have h2 := hC₂ x hx
  have h3 : ‖f x + g x‖ ^ 2 ≤ (‖f x‖ + ‖g x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
  nlinarith [sq_nonneg (‖f x‖ - ‖g x‖)]

theorem w272149 {φ : X → ℝ} (a : ℂ) {f : X → ℂ} (hf : f ∈ U.v832321 φ) : (fun z => a * f z) ∈ U.v832321 φ := by
  obtain ⟨hfh, w029106, C, hC⟩ := hf
  refine ⟨fun O σ h => (hfh O σ h).const_mul a, fun x hx => by simp [w029106 x hx], ‖a‖ ^ 2 * C, fun x hx => ?_⟩
  rw [norm_mul, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC x hx) (sq_nonneg _)

private lemma w627574 {φ : X → ℝ} {f : X → ℂ} (hf : f ∈ U.v832321 φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (φ x) := by
  obtain ⟨-, -, C, hC⟩ := hf
  exact ⟨max C 0, le_max_right _ _, fun x hx =>
    (hC x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)⟩

theorem w160305 {a b : ℕ} (hab : a ≤ b) : U.v832321 ((a : ℝ) • U.α) ⊆ U.v832321 ((b : ℝ) • U.α) := by
  intro f hf
  obtain ⟨C, w819175, hC⟩ := w627574 hf
  refine ⟨hf.1, hf.2.1, C, fun x hx => (hC x hx).trans (mul_le_mul_of_nonneg_left ?_ w819175)⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) (w944152 x))

theorem w481089 {a b : ℕ} {f g : X → ℂ} (hf : f ∈ U.v832321 ((a : ℝ) • U.α)) (hg : g ∈ U.v832321 ((b : ℝ) • U.α)) :
    (fun z => f z * g z) ∈ U.v832321 (((a + b : ℕ) : ℝ) • U.α) := by
  obtain ⟨C₁, w215285, hC₁⟩ := w627574 hf
  obtain ⟨C₂, w628665, hC₂⟩ := w627574 hg
  refine ⟨fun O σ h => (hf.1 O σ h).mul (hg.1 O σ h), fun x hx => by simp [hf.2.1 x hx], C₁ * C₂,
    fun x hx => ?_⟩
  rw [norm_mul, mul_pow]
  have := mul_le_mul (hC₁ x hx) (hC₂ x hx) (sq_nonneg _) (mul_nonneg w215285 (Real.exp_pos _).le)
  refine this.trans (le_of_eq ?_)
  simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_add, add_mul, Real.exp_add]
  ring

private lemma w772493 {n : ℕ} (w545084 : v506607 n) (s : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ fun ξ : v506607 n => MvPolynomial.eval (ξ - w545084) s := by
  induction s using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact differentiable_const a
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X, Pi.sub_apply]
    exact hp.mul ((differentiable_apply i).sub_const _)

private lemma w551592 {n T : ℕ} (w545084 : v506607 n) (s : MvPolynomial (Fin n) ℂ) (hs : s.totalDegree ≤ T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ : v506607 n, ‖MvPolynomial.eval (ξ - w545084) s‖ ≤ M * (1 + w142498 ξ) ^ T := by
  set K : ℝ := 1 + ∑ i, ‖w545084 i‖
  have hK : 1 ≤ K := by
    have : 0 ≤ ∑ i, ‖w545084 i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
    linarith
  refine ⟨(∑ d ∈ s.support, ‖s.coeff d‖) * K ^ T,
    mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (pow_nonneg (by linarith) _), fun ξ => ?_⟩
  set ρ : ℝ := 1 + w142498 ξ
  have w654061 : 0 ≤ w142498 ξ := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hρ : 1 ≤ ρ := by linarith
  have w721131 : ∀ i, ‖(ξ - w545084) i‖ ≤ K * ρ := by
    intro i
    have h1 : ‖ξ i‖ ^ 2 ≤ w142498 ξ :=
      Finset.single_le_sum (f := fun j => ‖ξ j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have h2 : ‖ξ i‖ ≤ ρ := by nlinarith [sq_nonneg (‖ξ i‖ - 1)]
    have h3 : ‖w545084 i‖ ≤ K - 1 := by
      have := Finset.single_le_sum (f := fun j => ‖w545084 j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)
      simp only [K]; linarith
    calc ‖(ξ - w545084) i‖ ≤ ‖ξ i‖ + ‖w545084 i‖ := by rw [Pi.sub_apply]; exact norm_sub_le _ _
      _ ≤ ρ + (K - 1) * ρ := by nlinarith
      _ = K * ρ := by ring
  have w112004 : 1 ≤ K * ρ := one_le_mul_of_one_le_of_one_le hK hρ
  rw [MvPolynomial.eval_eq', mul_assoc, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ∏ i, ‖(ξ - w545084) i ^ d i‖ ≤ ∏ i, (K * ρ) ^ d i := by
        refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (w721131 i) _
    _ = (K * ρ) ^ (∑ i, d i) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (K * ρ) ^ T := by
        refine pow_le_pow_right₀ w112004 ((le_of_eq ?_).trans ((MvPolynomial.le_totalDegree hd).trans hs))
        rw [Finsupp.sum_fintype]
        intro; rfl
    _ = K ^ T * ρ ^ T := mul_pow _ _ _

private lemma w826476 {T : ℕ} (s : MvPolynomial (Fin n) ℂ) (w545084 : v506607 n) (hs : s.totalDegree ≤ T) :
    (fun z => U.Ω.indicator (fun z => MvPolynomial.eval (U.p z - w545084) s) z) ∈ U.v832321 (((2 * T : ℕ) : ℝ) • U.α) := by
  obtain ⟨M, w646646, hM⟩ := w551592 w545084 s hs
  refine ⟨fun O σ h => ?_, fun x hx => Set.indicator_of_notMem hx _, M ^ 2, fun x hx => ?_⟩
  · refine ((w772493 w545084 s).differentiableOn).congr fun ξ hξ => ?_
    obtain ⟨w344819, w205544⟩ := h.2.2 ξ hξ
    simp [Set.indicator_of_mem w344819, w205544]
  · dsimp only
    rw [Set.indicator_of_mem hx]
    have hρ : 0 < 1 + w142498 (U.p x) := by
      have : 0 ≤ w142498 (U.p x) := Finset.sum_nonneg fun i _ => sq_nonneg _
      linarith
    have w354342 : Real.exp ((((2 * T : ℕ) : ℝ) • U.α) x) = ((1 + w142498 (U.p x)) ^ T) ^ 2 := by
      simp only [Pi.smul_apply, smul_eq_mul, w166840.α]
      rw [Real.exp_nat_mul, Real.exp_log hρ, ← pow_mul, mul_comm T 2]
    rw [w354342, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hM _) 2

private lemma w919607 {c k : ℕ} {g h : X → ℂ} (hg : g ∈ U.v832321 ((c : ℝ) • U.α))
    (hh : h ∈ U.v832321 ((k : ℝ) • U.α)) (m : ℕ) : (fun z => h z * g z ^ m) ∈ U.v832321 (((k + m * c : ℕ) : ℝ) • U.α) := by
  induction m with
  | zero => simpa using hh
  | succ m ih =>
    have := w481089 ih hg
    rw [show k + m * c + c = k + (m + 1) * c by ring] at this
    convert this using 2 with z
    ring

theorem w168799 {c r T : ℕ} {g : Fin r → X → ℂ} (hg : ∀ i, g i ∈ U.v832321 ((c : ℝ) • U.α))
    (β : Fin r → ℕ) (s : MvPolynomial (Fin n) ℂ) (w545084 : v506607 n) (hs : s.totalDegree ≤ T) :
    (fun z => U.Ω.indicator (fun z => MvPolynomial.eval (U.p z - w545084) s) z * ∏ i, g i z ^ β i) ∈
      U.v832321 ((((∑ i, β i) * c + 2 * T : ℕ) : ℝ) • U.α) := by
  have key : ∀ t : Finset (Fin r),
      (fun z => U.Ω.indicator (fun z => MvPolynomial.eval (U.p z - w545084) s) z * ∏ i ∈ t, g i z ^ β i) ∈
        U.v832321 (((2 * T + (∑ i ∈ t, β i) * c : ℕ) : ℝ) • U.α) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using w826476 s w545084 hs
    | insert j t hj ih =>
      have := w919607 (hg j) ih (β j)
      rw [show 2 * T + (∑ i ∈ t, β i) * c + β j * c = 2 * T + (∑ i ∈ insert j t, β i) * c by
        rw [Finset.sum_insert hj]; ring] at this
      convert this using 2 with z
      rw [Finset.prod_insert hj]
      ring
  have := key Finset.univ
  rwa [add_comm] at this

end w439130.w705092.Core.w178262.w424462
