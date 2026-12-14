import Mathlib
set_option autoImplicit false

noncomputable section
namespace w249175.P.w135607
open MvPolynomial Matrix
variable {ι σ K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem v333374 (ε : ι ≃ σ) : ∀ (e : ℕ) (m : σ →₀ ℕ), m.degree = e → ∃ w : Fin e → ι, ∑ s, Finsupp.single (ε (w s)) 1 = m
  | 0, m, h => ⟨Fin.elim0, by rw [(Finsupp.degree_eq_zero_iff m).1 h]; simp⟩
  | e + 1, m, h => by
    have m0 : m ≠ 0 := fun h0 => by simp [h0] at h
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 m0
    obtain ⟨m', rfl⟩ := exists_add_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi) : Finsupp.single i 1 ≤ m)
    rw [map_add, Finsupp.degree_single] at h
    obtain ⟨w, hw⟩ := v333374 ε e m' (by omega)
    exact ⟨Fin.cons (ε.symm i) w, by rw [Fin.sum_univ_succ]; simp [hw]⟩

def w125775 (K : Type) [Field K] (ε : ι ≃ σ) {e : ℕ} (w : Fin e → ι) : MvPolynomial σ K := ∏ s, X (ε (w s))

theorem w520246 (ε : ι ≃ σ) {e : ℕ} (w : Fin e → ι) : (w125775 K ε w).IsHomogeneous e := by
  simpa [w125775] using IsHomogeneous.prod Finset.univ (fun s => (X (ε (w s)) : MvPolynomial σ K)) (fun _ => 1) fun s _ => isHomogeneous_X K _

theorem w731947 (ε : ι ≃ σ) {e : ℕ} (w : Fin e → ι) (y : ι → Ω) : aeval (y ∘ ε.symm) (w125775 K ε w) = ∏ s, y (w s) := by
  simp [w125775]

theorem w894689 (ε : ι ≃ σ) {e : ℕ} (w : Fin e → ι) : w125775 K ε w = monomial (∑ s, Finsupp.single (ε (w s)) 1) 1 := by
  rw [monomial_sum_one]
  rfl

theorem v324270 {α : Type} [Fintype α] {e : ℕ} (N : α → MvPolynomial σ K) (hN : ∀ a, (N a).IsHomogeneous e) (p : α → Ω)
    (hp : ∀ a, ∃ c, algebraMap K Ω c = p a) :
    ∃ P : MvPolynomial σ K, P.IsHomogeneous e ∧ ∀ z : σ → Ω, aeval z P = p ⬝ᵥ fun a => aeval z (N a) := by
  choose c hc using hp
  refine ⟨∑ a, C (c a) * N a, IsHomogeneous.sum _ _ _ fun a _ => (hN a).C_mul _, fun z => ?_⟩
  simp only [map_sum, map_mul, aeval_C, hc, dotProduct]

theorem w791603 [Fintype ι] [Nonempty ι] (Ω : Type) [Field Ω] [Algebra K Ω] (ε : ι ≃ σ) {e : ℕ} {P : MvPolynomial σ K}
    (hP : P.IsHomogeneous e) : ∃ p : (Fin e → ι) → Ω, (∀ w, p w = 0 ∨ ∃ m : σ →₀ ℕ, (∀ j, m j ≤ e) ∧ p w = algebraMap K Ω (P.coeff m)) ∧
      ∀ y : ι → Ω, aeval (y ∘ ε.symm) P = p ⬝ᵥ fun w => ∏ s, y (w s) := by
  classical
  have h : ∀ m ∈ P.support, ∃ w : Fin e → ι, ∑ s, Finsupp.single (ε (w s)) 1 = m := fun m hm =>
    v333374 ε e m (by_contra fun h => mem_support_iff.1 hm (hP.coeff_eq_zero h))
  choose! τ hτ using h
  refine ⟨fun w => ∑ m ∈ P.support, if τ m = w then algebraMap K Ω (P.coeff m) else 0, fun w => ?_, fun y => ?_⟩
  · by_cases h : ∃ m ∈ P.support, τ m = w
    · obtain ⟨m, hm, rfl⟩ := h
      refine Or.inr ⟨m, fun j => (monomial_le_degreeOf j hm).trans ((degreeOf_le_totalDegree _ _).trans hP.totalDegree_le), ?_⟩
      refine (Finset.sum_eq_single m (fun m' hm' ne => if_neg fun h => ne ?_) fun h => (h hm).elim).trans (if_pos rfl)
      rw [← hτ m' hm', h, hτ m hm]
    · exact Or.inl (Finset.sum_eq_zero fun m hm => if_neg fun h' => h ⟨m, hm, h'⟩)
  · simp only [dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_lhs => rw [P.as_sum, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [← w731947 (K := K) ε, w894689, hτ m hm, ← aeval_C (y ∘ ε.symm), ← map_mul, C_mul_monomial, mul_one]

def w284578 {Ω' : Type} [Field Ω'] (φ : Ω' ≃+* Ω) (ε : ι ≃ σ) : MvPolynomial σ Ω' ≃+* MvPolynomial ι Ω :=
  (mapEquiv σ φ).trans (renameEquiv Ω ε.symm).toRingEquiv

theorem w279902 {Ω' : Type} [Field Ω'] (φ : Ω' ≃+* Ω) (ε : ι ≃ σ) (P : MvPolynomial σ Ω') (z : σ → Ω') :
    eval (φ ∘ z ∘ ε) (w284578 φ ε P) = φ (eval z P) := by
  show eval _ (rename ε.symm (map (φ : Ω' →+* Ω) P)) = (φ : Ω' →+* Ω) (eval z P)
  rw [eval_rename, map_eval]
  congr 2
  ext j
  simp

theorem w215324 {Ω' : Type} [Field Ω'] (φ : Ω' ≃+* Ω) (ε : ι ≃ σ) {P : MvPolynomial σ Ω'} {n : ℕ} (h : P.IsHomogeneous n) :
    (w284578 φ ε P).IsHomogeneous n := (h.map (φ : Ω' →+* Ω)).rename_isHomogeneous

theorem w600555 {Ω' : Type} [Field Ω'] (φ : Ω' ≃+* Ω) (ε : ι ≃ σ) {P : MvPolynomial ι Ω} {n : ℕ} (h : P.IsHomogeneous n) :
    ((w284578 φ ε).symm P).IsHomogeneous n := (h.rename_isHomogeneous (f := ε)).map (φ.symm : Ω →+* Ω')

theorem v957874 [Fintype ι] [Fintype σ] [DecidableEq σ] (Ω : Type) [Field Ω] [Algebra K Ω] (ε : ι ≃ σ) (u : GL σ K) :
    ∃ V : (ι → Ω) ≃ₗ[Ω] ι → Ω, ∀ y, V y ∘ ε.symm = u.1.map (algebraMap K Ω) *ᵥ (y ∘ ε.symm) := by
  have h : Function.Injective (u.1.map (algebraMap K Ω)).mulVecLin :=
    mulVec_injective_iff_isUnit.2 (u.isUnit.map (algebraMap K Ω).mapMatrix)
  refine ⟨((LinearEquiv.funCongrLeft Ω Ω ε.symm).trans (LinearEquiv.ofInjectiveEndo _ h)).trans (LinearEquiv.funCongrLeft Ω Ω ε),
    fun y => funext fun j => ?_⟩
  show (u.1.map (algebraMap K Ω) *ᵥ (y ∘ ε.symm)) (ε (ε.symm j)) = _
  rw [ε.apply_symm_apply]

theorem v776502 [Fintype σ] {Ω' : Type} [Field Ω'] [Algebra K Ω'] (φ : Ω' →ₐ[K] Ω) (u : Matrix σ σ K) (z : σ → Ω') :
    φ ∘ (u.map (algebraMap K Ω') *ᵥ z) = u.map (algebraMap K Ω) *ᵥ (φ ∘ z) := by
  ext j
  simp [mulVec, dotProduct]

theorem v054060 {h : ℕ → ℝ} {q c : ℝ} (t : Filter.Tendsto (fun n : ℕ => h n / n ^ 2) Filter.atTop (nhds q)) :
    Filter.atTop.limUnder (fun n : ℕ => c * h (2 ^ n) / ((4 : ℕ) : ℝ) ^ n) = c * q := by
  refine Filter.Tendsto.limUnder_eq (((t.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).const_mul c).congr fun n => ?_)
  rw [Function.comp_apply, mul_div_assoc, Nat.cast_pow, ← pow_mul, mul_comm n, pow_mul]
  norm_num

end w249175.P.w135607
