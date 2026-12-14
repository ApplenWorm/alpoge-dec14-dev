import P.M55249

namespace w595962

open w242173.K w242173.K.w561525 Matrix

theorem w667191 {ι α : Type} [Finite ι] [Fintype α] {y : ι → ℂ}
    (h : ∀ i, ∃ (c : α → ℂ) (r : α → ι), (∀ a, IsAlgebraic ℚ (c a)) ∧ y i ^ 4 = ∑ a, c a * y (r a)) (i : ι) :
    IsAlgebraic ℚ (y i) := by
  by_contra hi
  obtain ⟨W, hW, hy⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (R := (integralClosure ℚ ℂ).toSubring) (x := y i) fun h => hi (IsIntegral.isAlgebraic h)
  have := Nonempty.intro i
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => W.valuation (y j)
  have lt : 1 < W.valuation (y j) := (not_le.1 (mt (W.valuation_le_one_iff _).1 hy)).trans_le (hj i)
  obtain ⟨c, r, hc, e⟩ := h j
  have le : W.valuation (y j ^ 4) ≤ W.valuation (y j) := by
    rw [e]
    refine Valuation.map_sum_le _ fun a _ => ?_
    rw [map_mul]
    exact (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (hW (hc a).isIntegral))).trans (hj _)
  rw [map_pow] at le
  exact le.not_gt (by simpa using pow_lt_pow_right₀ lt (show 1 < 4 by norm_num))

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}

theorem w243024 (h : w421579 Ω) : ∃ c : w529675 ν 2 → ℂ,
    (∀ x, Fintype.card (w529675 ν 2) * w385834 Ω ((1 / 2 : ℝ) • x) ^ 4 = ∑ b, c b * v779970 2 Ω x b) ∧
      ∀ b, c b * w385834 Ω (v749107 b) = ∑ d : w529675 ν 2,
        ex (-2 * sym (v749107 b) (w502884 (up d))) * (ex ((up d).1 ⬝ᵥ (up d).2 : ℤ) * w385834 Ω (v749107 d) ^ 4) := by
  have w499379 : w750543 Ω 1 fun x => w385834 Ω ((1 / 2 : ℝ) • x) ^ 4 := by
    simpa only [add_zero, pow_succ, pow_zero, one_mul] using w578542 h (a := 0) (b := 0) (c := 0) (d := 0) (by simp)
  choose c hc using w451127 (m := 2) h even_two w499379 fun l => funext fun x => by
    rw [v159054, smul_add, smul_smul, Nat.cast_ofNat, one_div_mul_cancel two_ne_zero, one_smul, w458608 h, ← w158689,
      ← w958366, mul_pow, ← mul_assoc, ← zpow_natCast (ex _), ← w368857, ← w958366,
      w001669 (t := 0) (2 * (l.1 ⬝ᵥ l.2)), w287139, one_mul]
    rw [w370283, w542873]
    push_cast
    ring
  refine ⟨c, fun x => ?_, fun b => ?_⟩
  · exact (congrFun (w502575 (m := 2) (F := fun x => w385834 Ω ((1 / 2 : ℝ) • x) ^ 4)) x).symm.trans
      ((Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun b _ => w791820 h x b ▸ congrFun (hc b) x))
  · simpa [P, S, v159054, w313575, w287139, w971033] using (congrFun (hc b) 0).symm

theorem w468902 (h : w421579 Ω) {κ : ℂ} (w568087 : κ ≠ 0) (alg : ∀ d : w529675 ν 2, IsAlgebraic ℚ (w385834 Ω (v749107 d) / κ))
    (odd : ∀ b : w529675 ν 2, w385834 Ω (v749107 b) = 0 → ∀ x, v779970 2 Ω (-x) b = -v779970 2 Ω x b) {M : ℕ} (M₀ : M ≠ 0) (hM : 2 ∣ M)
    (r : w529675 ν M) : IsAlgebraic ℚ (w071700 M Ω r / κ) := by
  obtain ⟨c, hc, hc'⟩ := w243024 h
  have card : (Fintype.card (w529675 ν 2) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let c' := fun b => c b * w385834 Ω (v749107 b) / κ ^ 4 / (w385834 Ω (v749107 b) / κ) / ((2 * Fintype.card (w529675 ν 2) : ℕ) : ℂ)
  have w677465 : ∀ b (n : ℤ), IsAlgebraic ℚ (c' b * ex (1 / M ^ 2) ^ n) := fun b n => by
    refine ((IsAlgebraic.mul ?_ (alg b).inv).mul (isAlgebraic_natCast _).inv).mul ?_
    · rw [hc', Finset.sum_div]
      refine Finset.sum_induction _ _ (fun _ _ => IsAlgebraic.add) isAlgebraic_zero fun d _ => ?_
      rw [mul_div_assoc, mul_div_assoc, ← div_pow]
      exact IsAlgebraic.mul (by simpa using w878418 (w221882 b) (w103710 (up d)) (-2))
        (IsAlgebraic.mul (by simpa using w683075 ((up d).1 ⬝ᵥ (up d).2 : ℤ)) ((alg d).pow 4))
    · rw [← w368857]
      simpa using w683075 (n * (1 / M ^ (2 : ℕ)))
  refine w667191 (α := w529675 ν 2 ⊕ w529675 ν 2) (y := fun r => w071700 M Ω r / κ) (fun r => ?_) r
  choose n₁ r₁ h₁ using w480518 h M₀ hM ((2 : ℤ) • up r)
  choose n₂ r₂ h₂ using w480518 h M₀ hM ((-2 : ℤ) • up r)
  rw [v422919, w586524, smul_comm, ← w971033] at h₁ h₂
  rw [Int.cast_neg, neg_smul] at h₂
  have e₁ := hc (((2 : ℤ) : ℝ) • v749107 r)
  have e₂ := hc (-(((2 : ℤ) : ℝ) • v749107 r))
  rw [smul_neg, w932225] at e₂
  rw [smul_smul, show (1 / 2 : ℝ) * (2 : ℤ) = 1 by norm_num, one_smul] at e₁ e₂
  refine ⟨Sum.elim (fun b => c' b * ex (1 / M ^ 2) ^ n₁ b) fun b => c' b * ex (1 / M ^ 2) ^ n₂ b, Sum.elim r₁ r₂,
    fun a => a.rec (fun b => w677465 b _) fun b => w677465 b _, ?_⟩
  have e : (w071700 M Ω r / κ) ^ 4 = (Fintype.card (w529675 ν 2) * w385834 Ω (v749107 r) ^ 4 + Fintype.card (w529675 ν 2) * w385834 Ω (v749107 r) ^ 4) /
      (κ ^ 4 * (2 * Fintype.card (w529675 ν 2))) := by
    rw [w071700]
    field_simp
    ring
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [e, congrArg₂ (· + ·) e₁ e₂, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : w385834 Ω (v749107 b) = 0
  · rw [odd b hb]
    simp [c', hb]
  · simp only [c', h₁, h₂]
    push_cast
    field_simp

omit [Fintype ν] in
theorem w891082 [Finite ν] {τ : ℂ} (h : 0 < τ.im) : w421579 (diagonal fun _ : ν => τ) :=
  ⟨isSymm_diagonal _, by
    rw [diagonal_map Complex.zero_im]
    exact posDef_diagonal_iff.2 fun _ => h⟩

theorem w417468 {τ : ℂ} (h : 0 < τ.im) : ∃ c : ℂ, c ≠ 0 ∧ ∀ a : V ν, w385834 (diagonal fun _ => τ) a =
    c * ∏ i, w385834 (diagonal fun _ : Unit => τ) (fun _ => a.1 i, fun _ => a.2 i) := by
  have h₁ := w891082 (ν := Unit) h
  have h₂ := w891082 (ν := ν) h
  let T : ν → V ν →ₗ[ℝ] V Unit := fun i =>
    { toFun a := (fun _ => a.1 i, fun _ => a.2 i)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hs : ∀ a b, ∑ i, sym (T i a) (T i b) = sym a b := fun a b => by simp [T, sym, dotProduct]
  obtain ⟨c, hc⟩ := h₂.v633342 (w750543.v227210 h₂ (k := 1) (fun _ => h₁) (fun _ => h₁.w499379) T
    (fun i => of fun _ => Pi.single i 1) (fun i a => by ext; simp [T, w443008, w040329, mulVec])
    (by simpa using hs)) fun l => funext fun a => by
      have e : ∀ i, T i (w502884 l) = w502884 (fun _ => l.1 i, fun _ => l.2 i) := fun i => rfl
      simp only [v159054, map_add, e, w458608 h₁, ← w158689, ← w958366, Finset.prod_mul_distrib, ← w087220,
        ← mul_assoc, Pi.smul_apply, smul_eq_mul, ← hs (w502884 l)]
      congr 2
      simp [Finset.sum_add_distrib, dotProduct]
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h₁.w202960
  have c₀ : c ≠ 0 := left_ne_zero_of_mul ((congrFun hc (fun _ => x.1 (), fun _ => x.2 ())).symm.trans_ne
    (Finset.prod_ne_zero_iff.2 fun _ _ => hx))
  exact ⟨c⁻¹, inv_ne_zero c₀, fun a => (eq_inv_mul_iff_mul_eq₀ c₀).2 (congrFun hc a).symm⟩

end w595962
