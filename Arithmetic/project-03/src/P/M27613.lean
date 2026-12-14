module
public import P.M06487

@[expose] public section

noncomputable section

namespace w387988

open Polynomial

private theorem w643664 {k : ℚ} (hk : 0 < k) : Irreducible (X ^ 2 + C k : ℚ[X]) := by
  refine irreducible_of_degree_le_three_of_not_isRoot (by simp) fun x hx => ?_
  have : x ^ 2 + k = 0 := by simpa using hx
  nlinarith [sq_nonneg x]

private theorem w391153 {k : ℚ} {f : ℚ[X]} (hf : f = X ^ 2 + C k)
    (x : AdjoinRoot f) :
    ∃ a b : ℚ, x = AdjoinRoot.of f a + AdjoinRoot.of f b * AdjoinRoot.root f := by
  subst hf
  have hm : (X ^ 2 + C k : ℚ[X]).Monic := monic_X_pow_add_C k two_ne_zero
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [← AdjoinRoot.mk_leftInverse hm (AdjoinRoot.mk _ p), AdjoinRoot.modByMonicHom_mk]
  have w795580 : (p %ₘ (X ^ 2 + C k)).natDegree ≤ 1 := by
    have := natDegree_modByMonic_lt p hm (by
      intro h; simpa using congrArg natDegree h)
    rw [natDegree_X_pow_add_C] at this
    omega
  obtain ⟨b, a, h⟩ := exists_eq_X_add_C_of_natDegree_le_one w795580
  refine ⟨a, b, ?_⟩
  rw [h, map_add, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C, AdjoinRoot.mk_C]
  exact add_comm _ _

theorem w717833 : w964185 := by
  intro k hk
  obtain ⟨f, hf⟩ : ∃ f : ℚ[X], f = X ^ 2 + C k := ⟨_, rfl⟩
  have : Fact (Irreducible f) := ⟨hf ▸ w643664 hk⟩
  have w029106 : f ≠ 0 := hf ▸ (w643664 hk).ne_zero
  have : FiniteDimensional ℚ (AdjoinRoot f) := (AdjoinRoot.powerBasis w029106).finite
  have : NumberField (AdjoinRoot f) := ⟨⟩
  have w432456 : AdjoinRoot.root f ^ 2 = -AdjoinRoot.of f k := by
    have := AdjoinRoot.eval₂_root f
    simp only [hf, eval₂_add, eval₂_X_pow, eval₂_C] at this
    exact eq_neg_of_add_eq_zero_left this
  set w : ℂ := ((Real.sqrt k : ℝ) : ℂ) * Complex.I with hw
  have w503105 : w ^ 2 = -(k : ℂ) := by
    rw [hw, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by exact_mod_cast hk.le)]
    push_cast; ring
  let σ : AdjoinRoot f →+* AdjoinRoot f :=
    AdjoinRoot.lift (AdjoinRoot.of f) (-AdjoinRoot.root f) (by simp [hf, w432456])
  have hσ : σ (AdjoinRoot.root f) = -AdjoinRoot.root f := AdjoinRoot.lift_root _
  have w634888 (a : ℚ) : σ (AdjoinRoot.of f a) = AdjoinRoot.of f a := AdjoinRoot.lift_of _
  let τ : AdjoinRoot f →+* ℂ := AdjoinRoot.lift (algebraMap ℚ ℂ) w (by simp [hf, w503105])
  have hτ : τ (AdjoinRoot.root f) = w := AdjoinRoot.lift_root _
  have w466155 : σ.comp σ = RingHom.id _ := by
    refine RingHom.ext fun x => ?_
    obtain ⟨a, b, rfl⟩ := w391153 hf x
    simp [hσ]
  let w776740 : AdjoinRoot f ≃ₐ[ℚ] AdjoinRoot f := (RingEquiv.ofRingHom σ σ w466155 w466155).toRatAlgEquiv
  have w789497 (x : AdjoinRoot f) : w776740 x = σ x := rfl
  refine ⟨AdjoinRoot f, inferInstance, inferInstance, w776740, τ, fun x => ?_, fun x hx => ?_,
    fun a b => ⟨AdjoinRoot.of f a + AdjoinRoot.of f b * AdjoinRoot.root f, ?_⟩⟩
  · obtain ⟨a, b, rfl⟩ := w391153 hf x
    simp [w789497, hσ, hτ, hw]
  · obtain ⟨a, b, rfl⟩ := w391153 hf x
    have hθ : AdjoinRoot.root f ≠ 0 := by
      intro h
      simp [h, hk.ne'] at w432456
    have hb : AdjoinRoot.of f b * AdjoinRoot.root f = 0 := by
      simp only [w789497, map_add, map_mul, hσ, w634888] at hx
      have h2 : (2 : AdjoinRoot f) ≠ 0 := two_ne_zero
      apply (mul_eq_zero.mp _).resolve_left h2
      linear_combination -hx
    simp only [mul_eq_zero, hθ, or_false, map_eq_zero] at hb
    exact ⟨a, by simp [hb]⟩
  · simp [hτ, hw, mul_assoc]

end w387988
