import Mathlib
set_option autoImplicit false

open MvPolynomial

namespace w341306.w311857

theorem w994276 {σ : Type} (P : MvPolynomial σ ℤ) : ∃ (a : ℕ) (K : ℝ), 0 < K ∧ ∀ (x y : σ → ℂ) (R ε : ℝ), 1 ≤ R → 0 ≤ ε →
    (∀ i, ‖y i‖ ≤ R) → (∀ i, ‖x i‖ ≤ R) → (∀ i, ‖x i - y i‖ ≤ ε) → ‖eval₂Hom (Int.castRingHom ℂ) x P‖ ≤ K * R ^ a ∧
      ‖eval₂Hom (Int.castRingHom ℂ) x P - eval₂Hom (Int.castRingHom ℂ) y P‖ ≤ K * R ^ a * ε := by
  induction P using MvPolynomial.induction_on with
  | C z =>
    refine ⟨0, ‖(z : ℂ)‖ + 1, by positivity, fun x y R ε hR hε _ _ _ => ⟨?_, ?_⟩⟩
    · rw [eval₂Hom_C]; simp
    · rw [eval₂Hom_C, eval₂Hom_C, sub_self, norm_zero]; positivity
  | add p q hp hq =>
    obtain ⟨a, K, hK, h⟩ := hp
    obtain ⟨b, L, hL, k⟩ := hq
    refine ⟨a + b, K + L, by positivity, fun x y R ε hR hε hy hx hxy => ?_⟩
    obtain ⟨h1, h2⟩ := h x y R ε hR hε hy hx hxy
    obtain ⟨w456038, w475049⟩ := k x y R ε hR hε hy hx hxy
    have ha : R ^ a ≤ R ^ (a + b) := pow_le_pow_right₀ hR (by omega)
    have hb : R ^ b ≤ R ^ (a + b) := pow_le_pow_right₀ hR (by omega)
    have e1 : K * R ^ a + L * R ^ b ≤ (K + L) * R ^ (a + b) := by nlinarith
    rw [map_add, map_add]
    refine ⟨(norm_add_le _ _).trans (by linarith), ?_⟩
    rw [add_sub_add_comm]
    refine (norm_add_le _ _).trans ?_
    have := mul_le_mul_of_nonneg_right e1 hε
    rw [add_mul] at this
    linarith
  | mul_X p i hp =>
    obtain ⟨a, K, hK, h⟩ := hp
    refine ⟨a + 1, 2 * K, by positivity, fun x y R ε hR hε hy hx hxy => ?_⟩
    obtain ⟨h1, h2⟩ := h x y R ε hR hε hy hx hxy
    rw [map_mul, map_mul, eval₂Hom_X', eval₂Hom_X']
    generalize eval₂Hom (Int.castRingHom ℂ) x p = u at h1 h2
    generalize eval₂Hom (Int.castRingHom ℂ) y p = w at h2
    have hp : 0 < K * R ^ a := by positivity
    have e0 : 2 * K * R ^ (a + 1) = 2 * (K * R ^ a * R) := by ring
    rw [e0]
    generalize K * R ^ a = t at h1 h2 hp
    constructor
    · rw [norm_mul]
      have := mul_le_mul h1 (hx i) (norm_nonneg _) hp.le
      nlinarith
    · have e : u * x i - w * y i = u * (x i - y i) + (u - w) * y i := by ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have a1 := mul_le_mul h1 (hxy i) (norm_nonneg _) hp.le
      have a2 := mul_le_mul h2 (hy i) (norm_nonneg _) (mul_nonneg hp.le hε)
      have a3 : t * ε * 1 ≤ t * ε * R := mul_le_mul_of_nonneg_left hR (mul_nonneg hp.le hε)
      nlinarith

theorem w739387 {σ : Type} (P : MvPolynomial σ ℤ) : ∃ (a : ℕ) (K : ℝ), 0 < K ∧ ∀ (x y : σ → ℂ) (R : ℝ), 1 ≤ R →
    (∀ i, ‖x i‖ ≤ R) → (∀ i, ‖y i‖ ≤ 1) → ∀ s : ℂ, ‖s‖ < ‖eval₂Hom (Int.castRingHom ℂ) x P‖ / (K * R ^ a) →
      eval₂Hom (Int.castRingHom ℂ) (fun i => x i + s * y i) P ≠ 0 := by
  obtain ⟨a, K, hK, h⟩ := w994276 P
  refine ⟨a, K * 2 ^ a, by positivity, fun x y R hR hx hy s hs h0 => ?_⟩
  have hx' : ∀ i, ‖x i‖ ≤ 2 * R := fun i => (hx i).trans (by linarith)
  have hp : 0 < K * (2 * R) ^ a := by positivity
  rw [mul_assoc, ← mul_pow, lt_div_iff₀ hp] at hs
  have h1 := (h x x (2 * R) 0 (by linarith) le_rfl hx' hx' (by simp)).1
  have hs1 : ‖s‖ ≤ 1 := by
    by_contra hc
    have := mul_le_mul_of_nonneg_right (not_le.1 hc).le hp.le
    linarith
  have hsy : ∀ i, ‖s * y i‖ ≤ ‖s‖ := fun i => by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hy i)
  have h2 := (h x (fun i => x i + s * y i) (2 * R) ‖s‖ (by linarith) (norm_nonneg _)
    (fun i => (norm_add_le _ _).trans (by linarith [hx i, hsy i])) hx'
    (fun i => by rw [sub_add_cancel_left, norm_neg]; exact hsy i)).2
  rw [h0, sub_zero, mul_comm] at h2
  linarith

theorem v015178 {p : ℕ} {ι : Type} [Fintype ι] (A : Fin p → ι → ℂ) :
    (∃ v : Fin p → ℂ, v ≠ 0 ∧ ∀ β, ∑ i, v i * A i β = 0) ∨
    ∃ α : Fin p → ι, (Matrix.of fun i j => A i (α j)).det ≠ 0 ∧
      ∀ a β, ‖∑ i, (Matrix.of fun i j => A i (α j))⁻¹ a i * A i β‖ ≤ 1 := by
  classical
  by_cases h : Submodule.span ℂ (Set.range fun β i => A i β) = ⊤
  · right
    obtain ⟨f, hf, -, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range fun β i => A i β)
    have e : Module.finrank ℂ (Submodule.span ℂ (Set.range fun β i => A i β)) = p := by rw [h]; simp
    choose β hβ using hf
    have h0 : (Matrix.of fun i j => A i (β (Fin.cast e.symm j))).det ≠ 0 := by
      refine ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 ?_)).ne_zero
      have := hli.comp (Fin.cast e.symm) (Fin.cast_injective _)
      convert this using 1
      funext j
      exact hβ _
    have : Nonempty (Fin p → ι) := ⟨fun j => β (Fin.cast e.symm j)⟩
    obtain ⟨α, hα⟩ := Finite.exists_max fun α : Fin p → ι => ‖(Matrix.of fun i j => A i (α j)).det‖
    have h1 : 0 < ‖(Matrix.of fun i j => A i (α j)).det‖ :=
      (norm_pos_iff.2 h0).trans_le (hα fun j => β (Fin.cast e.symm j))
    refine ⟨α, norm_pos_iff.1 h1, fun a γ => ?_⟩
    have h2 := congrFun (Matrix.det_smul_inv_mulVec_eq_cramer (Matrix.of fun i j => A i (α j)) (fun i => A i γ)
      (Ne.isUnit (norm_pos_iff.1 h1))) a
    have h3 : (Matrix.of fun i j => A i (α j)).updateCol a (fun i => A i γ) =
        Matrix.of fun i j => A i (Function.update α a γ j) := by
      ext i j
      by_cases hj : j = a
      · subst hj; simp
      · simp [Matrix.updateCol_ne hj, Function.update_of_ne hj]
    rw [Matrix.cramer_apply, h3] at h2
    have h4 := hα (Function.update α a γ)
    simp only [← h2, Pi.smul_apply, smul_eq_mul, norm_mul] at h4
    exact (mul_le_iff_le_one_right h1).1 h4
  · left
    obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
    refine ⟨fun i => f fun j => if i = j then 1 else 0, fun h0 => hf (LinearMap.ext fun x => ?_), fun β => ?_⟩
    · rw [LinearMap.pi_apply_eq_sum_univ]
      exact Finset.sum_eq_zero fun i _ => by rw [congrFun h0 i]; simp
    · have := hle (Submodule.subset_span ⟨β, rfl⟩)
      rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ] at this
      exact (Finset.sum_congr rfl fun i _ => mul_comm _ _).trans this

theorem v233583 {p d : ℕ} {σ V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : (Fin p → V) → ℝ)
    (h1 : ∀ (v : Fin p → V) (M : Matrix (Fin p) (Fin p) ℂ), G (fun b => ∑ a, M b a • v a) = ‖M.det‖ ^ 2 * G v)
    (h2 : ∀ (v : Fin p → V) (B : ℝ), (∀ a, ‖v a‖ ≤ B) → G v ≤ p.factorial * B ^ (2 * p))
    (T : MvPolynomial σ ℂ →ₗ[ℂ] V) (S : Finset (σ →₀ ℕ)) (hS : ∀ α, α ∉ S → α.degree ≠ d) (w : ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hT : ∀ η : MvPolynomial σ ℂ, η.IsHomogeneous d → (∀ α, ‖η.coeff α‖ ≤ 1) → ‖w‖ * ‖T η‖ ≤ B)
    (ξ : Fin p → MvPolynomial σ ℂ) (hξ : ∀ i, (ξ i).IsHomogeneous d) :
    G (fun i => T (ξ i)) * ‖w ^ p‖ ^ 2 ≤
      p.factorial * B ^ (2 * p) * ∑ α : Fin p → S, ‖(Matrix.of fun i j => (ξ i).coeff (α j)).det‖ ^ 2 := by
  classical
  have hh : ∀ v : Fin p → ℂ, (∑ i, v i • ξ i).IsHomogeneous d := fun v =>
    (homogeneousSubmodule σ ℂ d).sum_mem fun i _ => (homogeneousSubmodule σ ℂ d).smul_mem _ (hξ i)
  have hc : ∀ (v : Fin p → ℂ) (β), (∑ i, v i • ξ i).coeff β = ∑ i, v i * (ξ i).coeff β := fun v β => by
    simp
  rcases v015178 (fun i (β : S) => (ξ i).coeff β) with ⟨v, w573381, h0⟩ | ⟨α, hα, hle⟩
  · obtain ⟨i₀, hi⟩ := Function.ne_iff.1 w573381
    have hi' : v i₀ ≠ 0 := hi
    have hz : ∑ i, v i • ξ i = 0 := by
      ext β
      by_cases hβ : β ∈ S
      · rw [hc]; exact h0 ⟨β, hβ⟩
      · exact (hh v).coeff_eq_zero (hS β hβ)
    have hz' : ∑ i, v i • T (ξ i) = 0 := by
      have := congrArg T hz
      simpa using this
    have := h1 (fun i => T (ξ i)) (Matrix.of fun b a => (if b = a then 1 else 0) - (if b = i₀ then (v i₀)⁻¹ else 0) * v a)
    rw [Matrix.det_eq_zero_of_column_eq_zero i₀ (fun b => by by_cases hb : b = i₀ <;> simp [hb, hi'])] at this
    have e : (fun b => ∑ a, (Matrix.of fun b a => (if b = a then (1 : ℂ) else 0) -
        (if b = i₀ then (v i₀)⁻¹ else 0) * v a) b a • T (ξ a)) = fun b => T (ξ b) := by
      funext b
      simp only [Matrix.of_apply, sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hz', smul_zero, sub_zero]
      simp
    rw [e] at this
    rw [this]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    positivity
  · have hs : ‖(Matrix.of fun i j => (ξ i).coeff (α j)).det‖ ^ 2 ≤
        ∑ α : Fin p → S, ‖(Matrix.of fun i j => (ξ i).coeff (α j)).det‖ ^ 2 :=
      Finset.single_le_sum (f := fun α : Fin p → S => ‖(Matrix.of fun i j => (ξ i).coeff (α j)).det‖ ^ 2)
        (fun _ _ => by positivity) (Finset.mem_univ α)
    generalize (Matrix.of fun i j => (ξ i).coeff (α j : σ →₀ ℕ)) = M at hα hle hs
    have a1 := h1 (fun i => T (ξ i)) (w • M⁻¹)
    have a2 := h2 (fun b => ∑ a, (w • M⁻¹) b a • T (ξ a)) B fun b => by
      have e : ∑ a, (w • M⁻¹) b a • T (ξ a) = w • T (∑ a, M⁻¹ b a • ξ a) := by
        simp [Finset.smul_sum, mul_smul]
      rw [e, norm_smul]
      refine hT _ (hh _) fun β => ?_
      by_cases hβ : β ∈ S
      · rw [hc]; exact hle b ⟨β, hβ⟩
      · rw [(hh _).coeff_eq_zero (hS β hβ)]; simp
    rw [a1, Matrix.det_smul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Fintype.card_fin, norm_mul, norm_inv] at a2
    have hM : 0 < ‖M.det‖ := norm_pos_iff.2 hα
    calc _ = (‖w ^ p‖ * ‖M.det‖⁻¹) ^ 2 * G (fun i => T (ξ i)) * ‖M.det‖ ^ 2 := by field_simp
      _ ≤ p.factorial * B ^ (2 * p) * ‖M.det‖ ^ 2 := mul_le_mul_of_nonneg_right a2 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)

theorem v275329 {n N : ℕ} (F : MvPolynomial (Fin n) ℂ) (w : ℂ) (hw : w ≠ 0) (H : Fin n → Fin n → MvPolynomial (Fin n) ℂ)
    (h : ∀ i, C w * X i ^ N = ∑ j, H i j * pderiv j F) (k : Type) [Field k] (φ : ℂ →+* k) (x : Fin n → k)
    (hx : ∀ i, eval₂ φ x (pderiv i F) = 0) : x = 0 := by
  funext i
  have := congrArg (eval₂Hom φ x) (h i)
  simp only [map_mul, map_pow, map_sum, eval₂Hom_C, eval₂Hom_X', coe_eval₂Hom, hx, mul_zero, 
    Finset.sum_const_zero] at this
  exact pow_eq_zero_iff' .. |>.1 ((mul_eq_zero.1 this).resolve_left ((map_ne_zero φ).2 hw)) |>.1

theorem v532100 {σ : Type} (F η : MvPolynomial σ ℂ) (α : σ →₀ ℕ) (t : ℂ) :
    HasDerivAt (fun s : ℂ => (F + s • η).coeff α) (η.coeff α) t := by
  have := ((hasDerivAt_id t).mul_const (η.coeff α)).const_add (F.coeff α)
  simpa using this

theorem v010477 {σ : Type} (F η : MvPolynomial σ ℂ) (s : ℂ) :
    (fun α => (F + s • η).coeff α) = fun α => F.coeff α + s * η.coeff α := by
  funext α; simp

theorem hom {σ : Type} {d : ℕ} {F η : MvPolynomial σ ℂ} (hF : F.IsHomogeneous d) (hη : η.IsHomogeneous d) (s : ℂ) :
    (F + s • η).IsHomogeneous d := hF.add ((homogeneousSubmodule σ ℂ d).smul_mem _ hη)

theorem v952775 {c x u t : ℝ} (hc : 0 < c) (hu : 0 < u) (ht : 0 < t)
    (h : c * x ^ 2 ≤ 2 * (u / t) ^ 2 / ((u / t) ^ 2 - ‖(0 : ℂ) - 0‖ ^ 2) ^ 2) : u * x ≤ √(2 / c) * t := by
  have e : 2 * (u / t) ^ 2 / ((u / t) ^ 2 - ‖(0 : ℂ) - 0‖ ^ 2) ^ 2 = 2 * t ^ 2 / u ^ 2 := by
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
    field_simp
  rw [e, le_div_iff₀ (by positivity)] at h
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith

theorem v957260 {n d : ℕ} (α : Fin n →₀ ℕ) (h : α ∉ Finset.finsuppAntidiag Finset.univ d) : α.degree ≠ d := fun e =>
  h (Finset.mem_finsuppAntidiag.2 ⟨by rw [← e, Finsupp.degree_eq_sum], Finset.subset_univ _⟩)

end w341306.w311857
