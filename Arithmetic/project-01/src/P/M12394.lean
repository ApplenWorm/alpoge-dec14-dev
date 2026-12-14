import P.M70795
import P.M71594

namespace w595962

open w242173.K w242173.K.w561525 Matrix Complex Topology

def w621309 : Prop := ∀ g M, M ≠ 0 → 2 ∣ M →
  (∃ (L : Type) (_ : Field L) (_ : NumberField L), Nonempty (w644027 g M L)) ∧ (g ≠ 0 → Set.Infinite
    {u | ∃ (L : Type) (_ : Field L) (_ : NumberField L) (z : w644027 g M L), ∃ b b', u = z.i (z.y b / z.y b')})

def w755921 (s t : Fin 2) : w529675 Unit 2 := (fun _ => s, fun _ => t)

noncomputable def w868790 (s t : Fin 2) (τ : ℂ) : ℂ := w385834 (diagonal fun _ : Unit => τ) (v749107 (w755921 s t))

variable {τ : ℂ}

theorem w188338 {Ω : Matrix Unit Unit ℂ} (h : w421579 Ω) (x : V Unit) :
    v779970 2 Ω (-x) (w755921 1 1) = -v779970 2 Ω x (w755921 1 1) := by
  have e : x + v749107 (w755921 1 1) = -(-x + v749107 (w755921 1 1)) + w502884 (1, 1) := by ext <;> simp [w755921, v749107, w502884] <;> ring
  rw [w791820 h, w791820 h, v159054, v159054, e, w458608 h, w932225, ← w158689, ← w958366, ← mul_assoc, ← w958366,
    ← neg_mul, ← neg_one_mul (ex _), ← zpow_one (-1 : ℂ), ← w158689, ← w958366, w001669 (-1)]
  simp [sym, w755921, v749107, w502884, dotProduct]
  ring

theorem w307274 (h : 0 < τ.im) : w868790 1 1 τ = 0 ∧ w868790 0 0 τ ^ 4 = w868790 1 0 τ ^ 4 + w868790 0 1 τ ^ 4 := by
  have h₁ := w891082 (ν := Unit) h
  have e : w868790 1 1 τ = 0 := by
    have := w188338 h₁ 0
    rw [neg_zero, w791820 h₁, v159054, zero_add, CharZero.eq_neg_self_iff, mul_eq_zero_iff_left (w714227 _)] at this
    exact this
  obtain ⟨c, -, hc⟩ := w243024 h₁
  have e₁ := hc (w755921 1 1)
  rw [← ((Equiv.funUnique Unit (Fin 2)).prodCongr (Equiv.funUnique Unit (Fin 2))).symm.sum_comp,
    Fintype.sum_prod_type] at e₁
  change c _ * w868790 1 1 τ = ∑ s, ∑ t, ex (-2 * sym (v749107 (w755921 1 1)) (w502884 (up (w755921 s t)))) *
    (ex ((up (w755921 s t)).1 ⬝ᵥ (up (w755921 s t)).2 : ℤ) * w868790 s t τ ^ 4) at e₁
  have p : ex 1 = -1 := by simpa using w158689 1
  have m : ex (-1) = -1 := by simpa using w158689 (-1)
  simp [e, sym, w755921, v749107, w502884, up, dotProduct, w287139, p, m] at e₁
  exact ⟨e, by linear_combination -e₁⟩

theorem w133656 (s : Fin 2) : w868790 s 0 τ = ∑' l : Unit → ℤ, ex ((l () + (s : ℕ) / 2) ^ 2 * τ) := by
  rw [w868790, ← w722466 (isSymm_diagonal _), w324956]
  refine tsum_congr fun l => ?_
  rw [Option.elim, one_mul]
  congr 1
  simp [w755921, v749107, w040329, dotProduct, mulVec]
  ring

theorem w777403 (s : Fin 2) : w868790 s 0 (τ + 2) = ex ((s : ℕ) ^ 2 / 2) * w868790 s 0 τ := by
  rw [w133656, w133656, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  rw [← w958366]
  exact w001669 (l () ^ 2 + l () * (s : ℕ)) (by push_cast; ring)

theorem w371757 (s : Fin 2) : w868790 s 0 I ≠ 0 := by
  have h := w084119 (w891082 (ν := Unit) (τ := I) (by simp)).2 (v749107 (w755921 s 0)) none
  simp only [Option.elim, one_mul, w778902] at h
  refine ne_of_eq_of_ne ?_ (ofReal_ne_zero.2 (h.tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)).ne')
  rw [w133656, ofReal_tsum]
  refine tsum_congr fun l => ?_
  rw [ex, ofReal_exp]
  congr 1
  simp [w755921, v749107, dotProduct, mulVec]
  linear_combination Real.pi * (l () + (s : ℕ) / 2) ^ 2 * I_sq

theorem w960502 (s t : Fin 2) : AnalyticOnNhd ℂ (w868790 s t) {τ | 0 < τ.im} := by
  have := w463701 (W := fun τ : ℂ => diagonal fun _ : Unit => τ) (isOpen_lt continuous_const continuous_im)
    (fun _ _ => differentiableOn_id) (fun _ h => (w891082 h).2) (v749107 (w755921 s t)) none
  simp only [w722466 (isSymm_diagonal _)] at this
  exact this

theorem w523708 : (fun τ => w868790 1 0 τ / w868790 0 0 τ) '' {τ | 0 < τ.im} ∈ 𝓝 (w868790 1 0 I / w868790 0 0 I) := by
  have m : I ∈ {τ : ℂ | 0 < τ.im} := by simp
  have a := w960502
  have n := w371757
  refine ((a 1 0 I m).fun_div (a 0 0 I m) (n 0)).eventually_constant_or_nhds_le_map_nhds.resolve_left (fun e => ?_)
    (Filter.image_mem_map ((isOpen_lt continuous_const continuous_im).mem_nhds m))
  have e₁ := (a 1 0).eqOn_of_preconnected_of_eventuallyEq
    ((analyticOnNhd_const (v := w868790 1 0 I / w868790 0 0 I)).mul (a 0 0)) (convex_halfSpace_im_gt 0).isPreconnected m
    (by
      filter_upwards [e, (a 0 0 I m).continuousAt.eventually_ne (n 0)] with τ h h₀
      rw [← h, div_mul_cancel₀ _ h₀]) (show I + 2 ∈ _ by simp)
  simp only [w777403] at e₁
  obtain ⟨k, hk⟩ := w431108 (r := 1 / 4) (mul_right_cancel₀ (n 1) (by
    convert e₁ using 1
    · norm_num
    · simp [w287139, n 0]))
  have : (1 : ℝ) = 4 * k := by linarith
  have : (1 : ℤ) = 4 * k := by exact_mod_cast this
  omega

theorem w772144 : Dense {u : ℂ | IsAlgebraic ℚ u} := by
  have i : IsAlgebraic ℚ I := .of_pow two_pos (I_sq ▸ isAlgebraic_one.neg)
  refine (equivRealProdCLM.symm.surjective.denseRange.comp
    ((Rat.denseRange_cast (𝕜 := ℝ)).prodMap Rat.denseRange_cast) equivRealProdCLM.symm.continuous).mono ?_
  rintro _ ⟨⟨a, b⟩, rfl⟩
  simpa [equivRealProdCLM_symm_apply] using (isAlgebraic_ratCast ℚ a).add ((isAlgebraic_ratCast ℚ b).mul i)

theorem w418391 (h : 0 < τ.im) (alg : IsAlgebraic ℚ (w868790 1 0 τ / w868790 0 0 τ))
    (ne : (w868790 1 0 τ / w868790 0 0 τ) ^ 5 ≠ w868790 1 0 τ / w868790 0 0 τ) (g : ℕ) {M : ℕ} (M₀ : M ≠ 0) (hM : 2 ∣ M) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (z : w644027 g M L), z.Ω = diagonal fun _ => τ := by
  have h₁ := w891082 (ν := Unit) h
  obtain ⟨e₁, e₂⟩ := w307274 h
  obtain ⟨n₁, n₀⟩ : w868790 1 0 τ ≠ 0 ∧ w868790 0 0 τ ≠ 0 := div_ne_zero_iff.1 fun e => ne (by simp [e])
  have e₃ : (w868790 0 1 τ / w868790 0 0 τ) ^ 4 = 1 - (w868790 1 0 τ / w868790 0 0 τ) ^ 4 := by
    field_simp
    linear_combination -e₂
  have all : ∀ s t, IsAlgebraic ℚ (w868790 s t τ / w868790 0 0 τ) ∧ (w868790 s t τ = 0 → w755921 s t = w755921 1 1) := by
    simp only [Fin.forall_fin_two]
    exact ⟨⟨⟨div_self n₀ ▸ isAlgebraic_one, (absurd · n₀)⟩,
      .of_pow (n := 4) (by norm_num) (e₃ ▸ isAlgebraic_one.sub (alg.pow 4)), fun e => (ne (by
        rw [e] at e₃
        linear_combination w868790 1 0 τ / w868790 0 0 τ * e₃)).elim⟩,
      ⟨alg, (absurd · n₁)⟩, by simpa [e₁] using isAlgebraic_zero, fun _ => trivial⟩
  have one := w468902 h₁ n₀ (fun d => (all (d.1 ()) (d.2 ())).1)
    (fun b e => (show b = w755921 1 1 from (all (b.1 ()) (b.2 ())).2 e) ▸ w188338 h₁) M₀ hM
  obtain ⟨c, c₀, hc⟩ := w417468 (ν := Fin g) h
  let y := fun b : w529675 (Fin g) M => ∏ i, w071700 M (diagonal fun _ => τ) (fun _ : Unit => b.1 i, fun _ => b.2 i) / w868790 0 0 τ
  let L := IntermediateField.adjoin ℚ (insert (ex (1 / M ^ 2)) (Set.range y))
  have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin (by
    rintro _ (rfl | ⟨b, rfl⟩)
    · simpa using (w683075 (1 / M ^ (2 : ℕ))).isIntegral
    · exact IsIntegral.prod _ fun i _ => (one _).isIntegral)
  refine ⟨L, inferInstance, {}, ⟨_, algebraMap L ℂ, fun b => ⟨y b, IntermediateField.subset_adjoin _ _ (by simp)⟩,
    w891082 h, ⟨⟨_, IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)⟩, rfl⟩,
    c * ∏ _ : Fin g, w868790 0 0 τ, mul_ne_zero c₀ (Finset.prod_ne_zero_iff.2 fun _ _ => n₀), funext fun b => ?_⟩, rfl⟩
  change _ = _ * y b
  rw [w071700, hc, mul_assoc, ← Finset.prod_mul_distrib]
  exact congrArg _ (Finset.prod_congr rfl fun i _ => (mul_div_cancel₀ _ n₀).symm)

theorem w691403 {S : Set ℂ} (hS : S.Finite) : ∃ τ, 0 < τ.im ∧ w868790 0 0 τ ≠ 0 ∧
    w868790 1 0 τ / w868790 0 0 τ ∉ S ∧ ∀ g M, M ≠ 0 → 2 ∣ M →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (z : w644027 g M L), z.Ω = diagonal fun _ => τ := by
  have w757149 : {u : ℂ | u ^ 5 = u}.Finite := by
    refine (Polynomial.finite_setOfPred_isRoot (p := .X ^ 5 - .X) fun e => ?_).subset fun u hu => by simpa [sub_eq_zero]
    simpa [Polynomial.coeff_X] using congrArg (·.coeff 5) e
  obtain ⟨_, ⟨⟨alg, ne⟩, hS⟩, τ, h, rfl⟩ :=
    ((w772144.sdiff_finite w757149).sdiff_finite hS).inter_nhds_nonempty w523708
  exact ⟨τ, h, fun e => ne (by simp [e]), hS, fun g _ => w418391 h alg ne g⟩

theorem w263363 : w621309 := by
  intro g M M₀ hM
  refine ⟨?_, fun g₀ hS => ?_⟩
  · obtain ⟨_, -, -, -, key⟩ := w691403 Set.finite_empty
    obtain ⟨L, _, _, z, -⟩ := key g M M₀ hM
    exact ⟨L, _, ‹_›, ⟨z⟩⟩
  obtain ⟨τ, h, n₀, hS, key⟩ := w691403 hS
  obtain ⟨L, _, _, z, hz⟩ := key g M M₀ hM
  obtain ⟨g, rfl⟩ := Nat.exists_eq_succ_of_ne_zero g₀
  obtain ⟨j, rfl⟩ := hM
  have := NeZero.mk M₀
  have j₀ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul M₀)
  obtain ⟨κ, w568087, hκ⟩ := z.w799957
  obtain ⟨c, c₀, hc⟩ := w417468 (ν := Fin (g + 1)) h
  have e : ∀ s : Fin 2, κ * z.i (z.y (Fin.cons ⟨s * j, by fin_cases s <;> simp <;> omega⟩ 0, 0)) =
      c * (w868790 s 0 τ * ∏ _ : Fin g, w868790 0 0 τ) := fun s => by
    refine (congrFun hκ _).symm.trans ?_
    rw [hz, w071700, hc, Fin.prod_univ_succ]
    simp [w868790, v749107, w755921, mul_div_mul_right _ _ j₀]
  have e' := congrArg₂ (· / ·) (e 1) (e 0)
  simp only [mul_div_mul_left _ _ w568087, mul_div_mul_left _ _ c₀, ← map_div₀] at e'
  rw [mul_div_mul_right _ _ (Finset.prod_ne_zero_iff.2 fun _ _ => n₀)] at e'
  exact hS ⟨L, _, ‹_›, z, _, _, e'.symm⟩

end w595962
