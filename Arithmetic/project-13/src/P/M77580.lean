import P.M74569

noncomputable section
namespace w439130.w906888
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

private def w906977 (z : mixedSpace F) : mixedSpace F :=
  (z.1, fun w => (starRingEnd ℂ) (z.2 w) / 2)

private theorem w344552 (z : euclidean.mixedSpace F) (u : mixedSpace F) :
    inner ℝ z ((euclidean.toMixed F).symm u) =
        v771694 F (w906977 (euclidean.toMixed F z)) u := by
  rw [WithLp.prod_inner_apply]
  simp only [v771694, w906977, PiLp.inner_apply, real_inner_eq_re_inner]
  simp [euclidean.toMixed]
  congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_ <;> ring

private theorem w284943 (u u' v : mixedSpace F) :
    v771694 F (u + u') v = v771694 F u v + v771694 F u' v := by
  simp only [v771694, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Complex.add_re, mul_add,
    Finset.sum_add_distrib]
  ring

private theorem w607867 (u v v' : mixedSpace F) :
    v771694 F u (v + v') = v771694 F u v + v771694 F u v' := by
  simp only [v771694, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Complex.add_re,
    Finset.sum_add_distrib]
  ring

private theorem w917765 (c : ℝ) (u v : mixedSpace F) :
    v771694 F (c • u) v = c * v771694 F u v := by
  simp only [v771694, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Complex.real_smul,
    mul_assoc, Complex.re_ofReal_mul, Finset.mul_sum, mul_add]
  congr 1
  exact Finset.sum_congr rfl fun w _ => by ring

private theorem w442399 (u x v : mixedSpace F) :
    v771694 F u (x * v) = v771694 F (x * u) v := by
  simp only [v771694, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply]
  congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_ <;> ring_nf

omit [NumberField F] in
private theorem w485105 : Function.Injective (w906977 (F := F)) := by
  intro z z' h
  simp only [w906977, Prod.mk.injEq, funext_iff] at h
  refine Prod.ext (funext h.1) (funext fun w => ?_)
  have := h.2 w
  rw [div_left_inj' two_ne_zero] at this
  exact (starRingEnd ℂ).injective this

private theorem v049670 (u v : mixedSpace F) : v771694 F u v = v771694 F v u := by
  simp only [v771694, mul_comm]

private theorem w682696 (u : mixedSpace F) : v771694 F u 0 = 0 := by
  simp [v771694]

private theorem w835189 (z : euclidean.mixedSpace F) :
    ‖z‖ ^ 2 = ∑ w : {w : InfinitePlace F // w.IsReal}, (euclidean.toMixed F z).1 w ^ 2 +
      ∑ w : {w : InfinitePlace F // w.IsComplex}, ‖(euclidean.toMixed F z).2 w‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [euclidean.toMixed]

private theorem w395024 (z : euclidean.mixedSpace F) :
    ‖(euclidean.toMixed F).symm (w906977 (euclidean.toMixed F z))‖ ≤ ‖z‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [w835189, w835189 z, ContinuousLinearEquiv.apply_symm_apply]
  refine add_le_add le_rfl (Finset.sum_le_sum fun w _ => ?_)
  simp only [w906977, norm_div, Complex.norm_conj, Complex.norm_two]
  nlinarith [sq_nonneg ‖(euclidean.toMixed F z).2 w‖]
private theorem w425843 (c : ℝ) (u v : mixedSpace F) :
    v771694 F u (c • v) = c * v771694 F u v := by
  rw [v049670, w917765, v049670]

theorem w431181 (x : mixedSpace F) {ε : ℝ} (hε : 0 < ε)
    (y : w987474 F) (hy : y ≠ 0)
    (w637352 : w942821 (Submodule.span ℤ
        (Set.range fun p : 𝓞 F × 𝓞 F => w381272 F x ε ((p.1 : F), (p.2 : F)))) y) :
    ∃ a ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F),
      ∃ b ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F),
        (a ≠ 0 ∨ b ≠ 0) ∧ ‖w381272 F x ε (a, b)‖ ≤ ‖y‖ := by
  set e := euclidean.toMixed F
  set y₁ := (WithLp.ofLp y).1
  set y₂ := (WithLp.ofLp y).2
  set p := w906977 (e y₁)
  set q := w906977 (e y₂)
  have hε0 : ε ≠ 0 := hε.ne'
  have key : ∀ a b : F, inner ℝ y (w381272 F x ε (a, b)) =
      v771694 F (ε • p + ε⁻¹ • (x * q)) (mixedEmbedding F a) + v771694 F (ε⁻¹ • q)
          (mixedEmbedding F b) := by
    intro a b
    have hs : w381272 F x ε (a, b) = WithLp.toLp 2 (e.symm (ε • mixedEmbedding F a),
        e.symm (ε⁻¹ • (mixedEmbedding F b + x * mixedEmbedding F a))) := rfl
    rw [hs, WithLp.prod_inner_apply, WithLp.ofLp_toLp, w344552, w344552]
    change v771694 F p _ + v771694 F q _ = _
    simp only [w284943, w607867, w917765, w425843]
    rw [w442399 q x]
    ring
  have hmem : ∀ a b : 𝓞 F, w381272 F x ε ((a : F), (b : F)) ∈
      Submodule.span ℤ (Set.range fun p : 𝓞 F × 𝓞 F => w381272 F x ε ((p.1 : F), (p.2 : F))) :=
    fun a b => Submodule.subset_span ⟨(a, b), rfl⟩
  obtain ⟨α, hα, hαq⟩ := w926023 (ε⁻¹ • q) fun b => by
    obtain ⟨m, hm⟩ := w637352 _ (hmem 0 b)
    refine ⟨m, ?_⟩
    rw [key] at hm
    simpa [w682696] using hm
  obtain ⟨β, hβ, w746267⟩ := w926023 (ε • p + ε⁻¹ • (x * q)) fun b => by
    obtain ⟨m, hm⟩ := w637352 _ (hmem b 0)
    refine ⟨m, ?_⟩
    rw [key] at hm
    simpa [w682696] using hm
  have hq : q = ε • mixedEmbedding F α := by rw [hαq, smul_inv_smul₀ hε0]
  have hp : p = ε⁻¹ • (mixedEmbedding F β - x * mixedEmbedding F α) := by
    rw [w746267, hq, mul_smul_comm, inv_smul_smul₀ hε0, add_sub_cancel_right, inv_smul_smul₀ hε0]
  have w273139 : w381272 F x ε (-α, β) = WithLp.toLp 2 (e.symm (-q), e.symm p) := by
    have hs : w381272 F x ε (-α, β) = WithLp.toLp 2 (e.symm (ε • mixedEmbedding F (-α)),
        e.symm (ε⁻¹ • (mixedEmbedding F β + x * mixedEmbedding F (-α)))) := rfl
    rw [hs, hq, hp, map_neg, smul_neg, mul_neg, ← sub_eq_add_neg]
  refine ⟨-α, FractionalIdeal.mem_coe.mp (Submodule.neg_mem _ (FractionalIdeal.mem_coe.mpr hα)), β,
      hβ, ?_, ?_⟩
  · by_contra h
    push Not at h
    obtain ⟨h1, h2⟩ := h
    have hα0 : α = 0 := neg_eq_zero.mp h1
    have w190203 : q = w906977 (e 0) := by simp [hq, hα0, w906977]; rfl
    have hp0 : p = w906977 (e 0) := by simp [hp, hα0, h2, w906977]; rfl
    have hy1 : y₁ = 0 := e.injective (w485105 hp0)
    have hy2 : y₂ = 0 := e.injective (w485105 w190203)
    apply hy
    have w315725 : y = WithLp.toLp 2 (y₁, y₂) := rfl
    rw [w315725, hy1, hy2]
    rfl
  · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    rw [w273139, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2 y]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, map_neg, norm_neg]
    have h1 := w395024 y₁
    have h2 := w395024 y₂
    rw [add_comm]
    gcongr
    exacts [h1, h2]

end w439130.w906888
