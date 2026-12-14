import Mathlib
set_option autoImplicit false

noncomputable section
namespace w249175.P.w351451
open Matrix MvPolynomial
variable {K ι α γ : Type} [Field K] [Fintype ι] [DecidableEq ι]

theorem v072991 (y : α → ι → K) (h : ∀ p : ι → K, p ≠ 0 → ∃ a, p ⬝ᵥ y a ≠ 0) : ∃ a : ι → α, IsUnit (of fun l => y (a l)) := by
  have top : Submodule.span K (Set.range y) = ⊤ := by
    by_contra n
    obtain ⟨f, w085608, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 n)
    have e : ∀ z, f z = (fun i => f (Pi.single i 1)) ⬝ᵥ z := fun z => by
      conv_lhs => rw [pi_eq_sum_univ' z]
      simp [dotProduct, mul_comm]
    obtain ⟨a, ha⟩ := h (fun i => f (Pi.single i 1)) fun p0 => w085608 (LinearMap.ext fun z => by rw [e, p0, zero_dotProduct]; rfl)
    exact ha ((e _).symm.trans (hf (Submodule.subset_span ⟨a, rfl⟩)))
  obtain ⟨κ, a, -, sp, li⟩ := exists_linearIndependent' K y
  have e := (Module.Basis.mk li (sp.trans top).ge).indexEquiv (Pi.basisFun K ι)
  exact ⟨a ∘ e.symm, linearIndependent_rows_iff_isUnit.1 (li.comp _ e.symm.injective)⟩

theorem v761929 [Nonempty ι] (y : α → ι → K) (h : ∀ l : ι → ι → K, (∀ j, l j ≠ 0) → ∃ a, ∀ j, l j ⬝ᵥ y a ≠ 0) :
    ∃ (γ : Type) (w : γ → ι → K) (b : γ → α) (g₀ : Matrix ι ι K), IsUnit g₀ ∧ (∀ q i, w q i = 0 ∨ w q i = 1 ∨ w q i = -1) ∧
      ∀ g : Matrix ι ι K, (∀ q, w q ⬝ᵥ g *ᵥ y (b q) = 0) ↔ ∃ c : K, g = c • g₀ := by
  obtain ⟨o⟩ := ‹Nonempty ι›
  obtain ⟨a, ha⟩ := v072991 y fun p p0 => (h (fun _ => p) fun _ => p0).imp fun _ m => m o
  obtain ⟨B, hB⟩ : ∃ B : Matrix ι ι K, B = (of fun l => y (a l))ᵀ := ⟨_, rfl⟩
  have u : IsUnit B.det := by rw [hB, det_transpose]; exact (isUnit_iff_isUnit_det _).1 ha
  have col : ∀ (g : Matrix ι ι K) i l, (g *ᵥ y (a l)) i = (g * B) i l := fun g i l => by rw [hB]; rfl
  obtain ⟨a₀, h₀⟩ := h (fun l => B⁻¹ l) fun l e => by
    have := congrFun (congrFun (nonsing_inv_mul B u) l) l
    rw [one_apply_eq, mul_apply', show B⁻¹ l = 0 from e, zero_dotProduct] at this
    exact zero_ne_one this
  obtain ⟨c, hc⟩ : ∃ c, c = B⁻¹ *ᵥ y a₀ := ⟨_, rfl⟩
  have c0 : ∀ l, c l ≠ 0 := fun l => by rw [hc]; exact h₀ l
  have w253539 : y a₀ = B *ᵥ c := by rw [hc, mulVec_mulVec, mul_nonsing_inv B u, one_mulVec]
  refine ⟨{p : ι × ι // p.1 ≠ p.2} ⊕ ι, Sum.elim (fun p => Pi.single p.1.1 1) fun i => Pi.single i 1 - Pi.single o 1,
    Sum.elim (fun p => a p.1.2) fun _ => a₀, diagonal (fun l => (c l)⁻¹) * B⁻¹, ?_, ?_, fun g => ⟨fun s => ⟨(g *ᵥ y a₀) o, ?_⟩, ?_⟩⟩
  · rw [isUnit_iff_isUnit_det, det_mul, det_diagonal]
    exact (Finset.prod_ne_zero_iff.2 fun l _ => inv_ne_zero (c0 l)).isUnit.mul (isUnit_nonsing_inv_det B u)
  · rintro (p | j) i <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.sub_apply, Pi.single_apply] <;> split_ifs <;> simp
  · have s1 : ∀ i l, i ≠ l → (g * B) i l = 0 := fun i l n => by simpa [col] using s (.inl ⟨(i, l), n⟩)
    have s2 : ∀ i, (g *ᵥ y a₀) i = (g *ᵥ y a₀) o := fun i => by simpa [sub_eq_zero] using s (.inr i)
    have : g * B = (g *ᵥ y a₀) o • diagonal fun l => (c l)⁻¹ := by
      ext i l
      by_cases e : i = l
      · subst e
        rw [← s2 i, Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul, eq_mul_inv_iff_mul_eq₀ (c0 i), w253539, mulVec_mulVec]
        exact (Finset.sum_eq_single (f := fun l => (g * B) i l * c l) i (fun l _ n => by rw [s1 i l n.symm, zero_mul]) fun n => (n (Finset.mem_univ _)).elim).symm
      · rw [s1 i l e, Matrix.smul_apply, diagonal_apply_ne _ e, smul_zero]
    rw [← Matrix.smul_mul, ← this, Matrix.mul_assoc, mul_nonsing_inv B u, Matrix.mul_one]
  · rintro ⟨t, rfl⟩ (p | j)
    · simp only [Sum.elim_inl, single_dotProduct, one_mul, col]
      rw [Matrix.smul_mul, Matrix.mul_assoc, nonsing_inv_mul B u, Matrix.mul_one, Matrix.smul_apply, diagonal_apply_ne _ p.2, smul_zero]
    · simp only [Sum.elim_inr, sub_dotProduct, single_dotProduct, one_mul]
      rw [smul_mulVec, ← mulVec_mulVec, ← hc]
      simp [mulVec_diagonal, c0]

omit [DecidableEq ι] in
theorem w938532 {e : ℕ} (l : Fin e → ι → K) (z : ι → K) :
    (fun w : Fin e → ι => ∏ j, l j (w j)) ⬝ᵥ (fun w => ∏ s, z (w s)) = ∏ j, l j ⬝ᵥ z := by
  simp only [dotProduct, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem gen [Nonempty α] (x : α → ι → K) (V : MvPolynomial ι K → Prop) (hV : ∀ P, V P ↔ ∀ a (c : K), eval (c • x a) P = 0)
    (w403806 : ∀ P P', V (P * P') → V P ∨ V P') (lin : ∀ P, V P → P.IsHomogeneous 1 → P = 0) {J : Type} [Fintype J]
    (l : J → ι → K) (h : ∀ j, l j ≠ 0) : ∃ a, ∏ j, l j ⬝ᵥ x a ≠ 0 := by
  have ev : ∀ p z : ι → K, eval z (∑ i, C (p i) * X i : MvPolynomial ι K) = p ⬝ᵥ z := fun p z => by simp [dotProduct]
  by_contra! n
  refine Finset.prod_induction (s := Finset.univ) (fun j => (∑ i, C (l j i) * X i : MvPolynomial ι K)) (fun P => ¬ V P)
    (fun P P' a b c => (w403806 P P' c).elim a b) (fun a => ?_) (fun j _ a => h j (funext fun i => ?_)) ((hV _).2 fun a c => ?_)
  · simpa using (hV _).1 a (Classical.arbitrary α) 1
  · have := ev (l j) (Pi.single i 1)
    rw [lin _ a (IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _)] at this
    simpa using this.symm
  · obtain ⟨j, m, e⟩ := Finset.prod_eq_zero_iff.1 (n a)
    rw [map_prod]
    exact Finset.prod_eq_zero m (by rw [ev, dotProduct_smul, e, smul_zero])

omit [DecidableEq ι] in
theorem w670872 (s : K ≃+* K) {w z : γ → ι → K} {g M : Matrix ι ι K} (hw : ∀ q i, w q i = 0 ∨ w q i = 1 ∨ w q i = -1)
    (s0 : ∀ q, w q ⬝ᵥ g *ᵥ z q = 0) (w145165 : ∀ g' : Matrix ι ι K, (∀ q, w q ⬝ᵥ g' *ᵥ z q = 0) → ∃ c : K, g' = c • g)
    (hz : ∀ q, ∃ μ : K, μ ≠ 0 ∧ s ∘ z q = μ • M *ᵥ z q) {u : ι → K} (hu : ∃ μ : K, μ ≠ 0 ∧ s ∘ u = μ • M *ᵥ u) (i j : ι) :
    s ((g *ᵥ u) i / (g *ᵥ u) j) = (g *ᵥ u) i / (g *ᵥ u) j := by
  have mv : ∀ (u : ι → K) (μ : K), s ∘ u = μ • M *ᵥ u → ∀ i, s ((g *ᵥ u) i) = μ * ((g.map s * M) *ᵥ u) i := fun u μ e i => by
    rw [← mulVec_mulVec, ← smul_eq_mul, ← Pi.smul_apply, ← mulVec_smul, ← e]
    simp [mulVec, dotProduct]
  obtain ⟨c, hc⟩ := w145165 (g.map s * M) fun q => by
    obtain ⟨μ, m0, e⟩ := hz q
    have := congrArg s (s0 q)
    rw [map_zero, dotProduct, map_sum] at this
    refine mul_left_cancel₀ m0 ?_
    rw [mul_zero, ← this, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, mv _ μ e]
    rcases hw q i with a | a | a <;> simp [a]
  obtain ⟨μ, -, e⟩ := hu
  have e' : ∀ i, s ((g *ᵥ u) i) = μ * c * (g *ᵥ u) i := fun i => by rw [mv u μ e, hc, smul_mulVec, mul_assoc]; rfl
  by_cases a : (g *ᵥ u) j = 0
  · simp [a]
  · rw [map_div₀, e' i, e' j, mul_div_mul_left _ _ fun n => a (s.injective (by rw [e' j, n, zero_mul, map_zero]))]

omit [DecidableEq ι] in
theorem v580090 (P : ι × ι → K) (w z : ι → K) : P ⬝ᵥ (fun p => w p.1 * z p.2) = w ⬝ᵥ (of fun i j => P (i, j)) *ᵥ z := by
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, Finset.mul_sum, of_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem v952775 {n X W : ℕ} (h : n + 5 ≤ X) (w : (X ^ X ^ X ^ X ^ X).factorial ≤ W) {t U : ℝ} (t0 : 0 ≤ t) (u1 : 1 ≤ U) :
    (n * n : ℕ) * ((((2 * n + 1) ^ n : ℕ) : ℝ) ^ 2 * t + U + (n * n : ℕ)) + Real.log n ≤ W * (t + U) := by
  have x0 : 0 < X := by omega
  have a : X ^ X ^ 2 ≤ W := ((Nat.pow_le_pow_right x0 (Nat.pow_le_pow_right x0 ((by omega : 2 ≤ X).trans
    (Nat.le_self_pow (pow_pos x0 _).ne' _)))).trans (Nat.self_le_factorial _)).trans w
  have b : n * n * ((2 * n + 1) ^ n) ^ 2 ≤ W := by
    refine le_trans ?_ ((Nat.pow_le_pow_right x0 (by nlinarith : 2 + 2 * X * 2 ≤ X ^ 2)).trans a)
    rw [pow_add, pow_mul, pow_mul]
    exact Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_left ((Nat.pow_le_pow_left (by nlinarith) _).trans
      (Nat.pow_le_pow_right (pow_pos x0 _) (by omega))) _)
  have c : n * n + n * n * (n * n) + n ≤ W := by
    refine le_trans ?_ ((Nat.pow_le_pow_left (by omega : n + 1 ≤ X) 4).trans ((Nat.pow_le_pow_right x0 (by nlinarith : 4 ≤ X ^ 2)).trans a))
    nlinarith [Nat.zero_le (n ^ 3), Nat.zero_le (n ^ 2)]
  have l : Real.log n ≤ n := Real.log_le_self n.cast_nonneg
  generalize (2 * n + 1) ^ n = N at b ⊢
  generalize n * n = m at b c ⊢
  have b' : (m : ℝ) * N ^ 2 ≤ W := by exact_mod_cast b
  have c' : (m : ℝ) + m * m + n ≤ W := by exact_mod_cast c
  have m0 : (0 : ℝ) ≤ m := m.cast_nonneg
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  nlinarith [mul_le_mul_of_nonneg_right b' t0, mul_le_mul_of_nonneg_right c' (zero_le_one.trans u1),
    mul_nonneg (add_nonneg (mul_nonneg m0 m0) n0) (sub_nonneg.2 u1)]
end w249175.P.w351451
