module
public import P.M05035

@[expose] public section

noncomputable section
namespace w439130.w966260.w930355

theorem w667455 {X : ℕ} (hX : 2 ≤ X) {r : ℝ} (hr : 1 ≤ r) : 2 ≤ (X : ℝ) * r := by
  have : (2 : ℝ) ≤ X := by exact_mod_cast hX
  nlinarith

theorem w147130 {σ A : Type} [CommRing A] (f : MvPolynomial σ ℤ →+* A) (P : MvPolynomial σ ℤ) :
    f P = MvPolynomial.aeval (fun i => f (MvPolynomial.X i)) P := by
  induction P using MvPolynomial.induction_on
  · exact (RingHom.congr_fun (RingHom.ext_int (f.comp MvPolynomial.C) (algebraMap ℤ A)) _).trans
      (MvPolynomial.aeval_C _ _).symm
  · simp_all
  · simp_all

theorem w765915 {ι : Type} (P : MvPolynomial ι ℤ) (z : ι → ℂ) {R : ℝ} {a : ℕ}
    (hR : 1 ≤ R) (hz : ∀ i, ‖z i‖ ≤ R) (hP : P.totalDegree ≤ a) :
    ‖MvPolynomial.aeval z P‖ ≤ (w526300 P : ℝ) * R ^ a := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, w526300, Nat.cast_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  have hd' : ∑ i ∈ d.support, d i ≤ a := (MvPolynomial.le_totalDegree hd).trans hP
  have hc : ∀ c : ℤ, ‖algebraMap ℤ ℂ c‖ = (c.natAbs : ℝ) := fun c => by
    simp [Nat.cast_natAbs]
  rw [norm_mul, norm_prod, hc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  calc ∏ i ∈ d.support, ‖z i ^ d i‖ = ∏ i ∈ d.support, ‖z i‖ ^ d i := by simp [norm_pow]
    _ ≤ ∏ i ∈ d.support, R ^ d i := by
      gcongr with i
      exact hz i
    _ = R ^ ∑ i ∈ d.support, d i := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ R ^ a := pow_le_pow_right₀ hR hd'

namespace v489348
variable {X a b s : ℕ} {y y' : w658516 s}

theorem mono (h : v489348 X a y) (hX : 2 ≤ X) (hab : a ≤ b) : v489348 X b y := by
  intro χ r hr ht
  exact (h χ r hr ht).trans (pow_le_pow_right₀ (by linarith [w667455 hX hr]) hab)

theorem v480196 (h : v489348 X b y) : v489348 X b (-y) := by
  intro χ r hr ht
  rw [map_neg, norm_neg]
  exact h χ r hr ht

theorem add (h : v489348 X a y) (h' : v489348 X b y') (hX : 2 ≤ X) : v489348 X (max a b + 1) (y + y') := by
  intro χ r hr ht
  have h2 := w667455 hX hr
  have h1 : 1 ≤ (X : ℝ) * r := by linarith
  have e1 := (h χ r hr ht).trans (pow_le_pow_right₀ h1 (le_max_left a b))
  have e2 := (h' χ r hr ht).trans (pow_le_pow_right₀ h1 (le_max_right a b))
  have w694113 := mul_le_mul_of_nonneg_left h2 (pow_nonneg (by linarith : (0 : ℝ) ≤ X * r) (max a b))
  rw [map_add, pow_succ]
  linarith [norm_add_le (χ y) (χ y')]

theorem mul (h : v489348 X a y) (h' : v489348 X b y') : v489348 X (a + b) (y * y') := by
  intro χ r hr ht
  rw [map_mul, norm_mul, pow_add]
  exact mul_le_mul (h χ r hr ht) (h' χ r hr ht) (norm_nonneg _)
    (pow_nonneg (mul_nonneg (Nat.cast_nonneg X) (by linarith)) _)

theorem w914877 (hX : 2 ≤ X) {P : w222586 s} (hP : v721114 X b P) : v489348 X b (v671116 P) := by
  intro χ r hr ht
  rw [show χ (v671116 P) = _ from w147130 (χ.comp v671116) P]
  refine (w765915 P _ hr ht hP.1).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hP.2) (pow_nonneg (by linarith) _)

theorem w468336 (hX : 2 ≤ X) {ι : Type} {P : MvPolynomial ι ℤ} {v : ι → w658516 s} (hP : v721114 X a P)
    (w573381 : ∀ i, v489348 X b (v i)) : v489348 X (a + a * b) (MvPolynomial.aeval v P) := by
  intro χ r hr ht
  have h1 : 1 ≤ (X : ℝ) * r := by linarith [w667455 hX hr]
  have hR : 1 ≤ ((X : ℝ) * r) ^ b := one_le_pow₀ h1
  have e : χ (MvPolynomial.aeval v P) = MvPolynomial.aeval (fun i => χ (v i)) P := by
    simpa using w147130 (χ.comp (MvPolynomial.aeval v).toRingHom) P
  rw [e]
  refine (w765915 P _ hR (fun i => w573381 i χ r hr ht) hP.1).trans ?_
  rw [pow_add, ← pow_mul, mul_comm b a]
  have w093696 : (w526300 P : ℝ) ≤ ((X : ℝ) * r) ^ a :=
    (by exact_mod_cast hP.2 : (w526300 P : ℝ) ≤ (X : ℝ) ^ a).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_mul_of_one_le_right (Nat.cast_nonneg _) hr) a)
  exact mul_le_mul_of_nonneg_right w093696 (pow_nonneg (by linarith) _)

theorem v634693 (h : v489348 X b y) (φ : w384117 s ≃ₐ[w932981 s] w384117 s) (hφ : IsIntegral (w222586 s) (φ y)) :
    v489348 X b (⟨φ y, hφ⟩ : w658516 s) := by
  intro χ r hr ht
  let f : w658516 s →ₐ[w222586 s] w384117 s :=
    ((φ : w384117 s →ₐ[w932981 s] w384117 s).restrictScalars (w222586 s)).comp
      (integralClosure (w222586 s) (w384117 s)).val
  let ψ : w658516 s →ₐ[w222586 s] w658516 s := f.codRestrict (integralClosure (w222586 s) (w384117 s)) fun w =>
    IsIntegral.map ((φ : w384117 s →ₐ[w932981 s] w384117 s).restrictScalars (w222586 s)) w.2
  have hψ : ∀ p, ψ (v671116 p) = v671116 p := fun p => ψ.commutes p
  have := h (χ.comp (ψ : w658516 s →+* w658516 s)) r hr fun i => by
    show ‖χ (ψ (v671116 (MvPolynomial.X i)))‖ ≤ r
    rw [hψ]
    exact ht i
  exact this

end v489348

theorem w220073 : w287648 := by
  intro s X a b y y' hX
  exact ⟨fun h hab => h.mono hX hab, fun h => h.v480196, fun h h' => h.add h' hX, fun h h' => h.mul h',
    fun P hP => v489348.w914877 hX hP, fun ι P v hP w573381 => v489348.w468336 hX hP w573381,
    fun φ hφ h => h.v634693 φ hφ⟩

end w439130.w966260.w930355
