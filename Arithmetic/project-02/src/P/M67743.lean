import P.M79863

section

open w403962.w732699
namespace w595962

open Matrix

theorem w667191 {ι α : Type} [Finite ι] [Fintype α] {y : ι → ℂ}
    (h : ∀ i, ∃ (c : α → ℂ) (r : α → ι), (∀ a, IsAlgebraic ℚ (c a)) ∧ y i ^ 4 = ∑ a,
      c a * y (r a)) (i : ι) :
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
    exact (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (hW (hc a).isIntegral))).trans
      (hj _)
  rw [map_pow] at le
  exact le.not_gt (by simpa using pow_lt_pow_right₀ lt (show 1 < 4 by norm_num))

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}

theorem w243024 (h : w021954 Ω) : ∃ c : v892385 ν 2 → ℂ,
    (∀ x, Fintype.card (v892385 ν 2) * w498431 Ω ((1 / 2 : ℝ) • x) ^ 4 = ∑ b,
      c b * v779970 2 Ω x b) ∧
      ∀ b, c b * w498431 Ω (w680086 b) = ∑ d : v892385 ν 2,
        w244397 (-2 * w040172 (w680086 b) (w099752 (w881019 d))) *
          (w244397 ((w881019 d).1 ⬝ᵥ (w881019 d).2 : ℤ) * w498431 Ω
          (w680086 d) ^ 4) := by
  have w499379 : w547856 Ω 1 fun x => w498431 Ω ((1 / 2 : ℝ) • x) ^ 4 := by
    simpa only [add_zero, pow_succ, pow_zero, one_mul] using w022774 h (a := 0)
      (b := 0) (c := 0) (d := 0) (by simp)
  choose c hc using w783622 (m := 2) h even_two w499379 fun l => funext fun x => by
    rw [w360844, smul_add, smul_smul, Nat.cast_ofNat, one_div_mul_cancel two_ne_zero,
      one_smul, w510129 h, ← w667545,
      ← w928827, mul_pow, ← mul_assoc, ← zpow_natCast (w244397 _), ← w262027, ← w928827,
      w205253 (t := 0) (2 * (l.1 ⬝ᵥ l.2)), w922061, one_mul]
    rw [w478646, w844390]
    push_cast
    ring
  refine ⟨c, fun x => ?_, fun b => ?_⟩
  · exact (congrFun (w929528 (m := 2) (F := fun x => w498431 Ω ((1 / 2 : ℝ) • x) ^ 4))
      x).symm.trans
      ((Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun b _ =>
        w944069 h x b ▸ congrFun (hc b) x))
  · simpa [w377745, w007435, w360844, w497796, w922061,
      w881204] using (congrFun (hc b) 0).symm

theorem w468902 (h : w021954 Ω) {κ : ℂ} (w568087 : κ ≠ 0) (alg : ∀ d : v892385 ν 2,
    IsAlgebraic ℚ (w498431 Ω (w680086 d) / κ))
    (odd : ∀ b : v892385 ν 2, w498431 Ω (w680086 b) = 0 → ∀ x,
      v779970 2 Ω (-x) b = -v779970 2 Ω x b) {M : ℕ} (M₀ : M ≠ 0) (hM : 2 ∣ M)
    (r : v892385 ν M) : IsAlgebraic ℚ (w071700 M Ω r / κ) := by
  obtain ⟨c, hc, hc'⟩ := w243024 h
  have card : (Fintype.card (v892385 ν 2) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let c' := fun b => c b * w498431 Ω (w680086 b) / κ ^ 4 /
    (w498431 Ω (w680086 b) / κ) / ((2 * Fintype.card (v892385 ν 2) : ℕ) : ℂ)
  have w677465 : ∀ b (n : ℤ), IsAlgebraic ℚ (c' b * w244397 (1 / M ^ 2) ^ n) := fun b n => by
    refine ((IsAlgebraic.mul ?_ (alg b).inv).mul (isAlgebraic_natCast _).inv).mul ?_
    · rw [hc', Finset.sum_div]
      refine Finset.sum_induction _ _ (fun _ _ => IsAlgebraic.add) isAlgebraic_zero fun d _ => ?_
      rw [mul_div_assoc, mul_div_assoc, ← div_pow]
      exact IsAlgebraic.mul (by
        simpa using w547134 (w853369 b)
          (w545310 (w881019 d)) (-2))
        (IsAlgebraic.mul (by
          simpa using w490886 ((w881019 d).1 ⬝ᵥ (w881019 d).2 : ℤ))
            ((alg d).pow 4))
    · rw [← w262027]
      simpa using w490886 (n * (1 / M ^ (2 : ℕ)))
  refine w667191 (α := v892385 ν 2 ⊕ v892385 ν 2) (y := fun r =>
    w071700 M Ω r / κ) (fun r => ?_) r
  choose n₁ r₁ h₁ using w480518 h M₀ hM ((2 : ℤ) • w881019 r)
  choose n₂ r₂ h₂ using w480518 h M₀ hM ((-2 : ℤ) • w881019 r)
  rw [v422919, w896139, smul_comm, ← w881204] at h₁ h₂
  rw [Int.cast_neg, neg_smul] at h₂
  have e₁ := hc (((2 : ℤ) : ℝ) • w680086 r)
  have e₂ := hc (-(((2 : ℤ) : ℝ) • w680086 r))
  rw [smul_neg, w109532] at e₂
  rw [smul_smul, show (1 / 2 : ℝ) * (2 : ℤ) = 1 by norm_num, one_smul] at e₁ e₂
  refine ⟨Sum.elim (fun b => c' b * w244397 (1 / M ^ 2) ^ n₁ b) fun b =>
    c' b * w244397 (1 / M ^ 2) ^ n₂ b, Sum.elim r₁ r₂,
    fun a => a.rec (fun b => w677465 b _) fun b => w677465 b _, ?_⟩
  have e : (w071700 M Ω r / κ) ^ 4 = (Fintype.card (v892385 ν 2) * w498431 Ω
    (w680086 r) ^ 4 + Fintype.card (v892385 ν 2) * w498431 Ω
    (w680086 r) ^ 4) /
      (κ ^ 4 * (2 * Fintype.card (v892385 ν 2))) := by
    rw [w071700]
    field_simp
    ring
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [e, congrArg₂ (· + ·) e₁ e₂, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : w498431 Ω (w680086 b) = 0
  · rw [odd b hb]
    simp [c', hb]
  · simp only [c', h₁, h₂]
    push_cast
    field_simp

omit [Fintype ν] in
theorem w891082 [Finite ν] {τ : ℂ} (h : 0 < τ.im) :
    w021954 (diagonal fun _ : ν => τ) :=
  ⟨isSymm_diagonal _, by
    rw [diagonal_map Complex.zero_im]
    exact posDef_diagonal_iff.2 fun _ => h⟩

theorem w417468 {τ : ℂ} (h : 0 < τ.im) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ a : w340506 ν, w498431 (diagonal fun _ => τ) a =
    c * ∏ i, w498431 (diagonal fun _ : Unit => τ) (fun _ => a.1 i, fun _ => a.2 i) := by
  have h₁ := w891082 (ν := Unit) h
  have h₂ := w891082 (ν := ν) h
  let T : ν → w340506 ν →ₗ[ℝ] w340506 Unit := fun i =>
    { toFun a := (fun _ => a.1 i, fun _ => a.2 i)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hs : ∀ a b, ∑ i, w040172 (T i a) (T i b) = w040172 a b :=
    fun a b => by simp [T, w040172, dotProduct]
  obtain ⟨c, hc⟩ :=
    h₂.w856725 (w547856.v227210 h₂ (k := 1) (fun _ => h₁) (fun _ =>
    h₁.w515119) T
    (fun i => of fun _ => Pi.single i 1) (fun i a => by
      ext; simp [T, w635763, w903786, mulVec])
    (by simpa using hs)) fun l => funext fun a => by
      have e : ∀ i, T i (w099752 l) = w099752 (fun _ => l.1 i, fun _ => l.2 i) :=
        fun i => rfl
      simp only [w360844, map_add, e, w510129 h₁, ← w667545,
        ← w928827, Finset.prod_mul_distrib, ← w980224,
        ← mul_assoc, Pi.smul_apply, smul_eq_mul, ← hs (w099752 l)]
      congr 2
      simp [Finset.sum_add_distrib, dotProduct]
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h₁.w071314
  have c₀ : c ≠ 0 :=
    left_ne_zero_of_mul ((congrFun hc (fun _ => x.1 (), fun _ => x.2 ())).symm.trans_ne
    (Finset.prod_ne_zero_iff.2 fun _ _ => hx))
  exact ⟨c⁻¹, inv_ne_zero c₀, fun a => (eq_inv_mul_iff_mul_eq₀ c₀).2 (congrFun hc a).symm⟩

end w595962

end

section

open w403962.w732699
namespace w595962

open Matrix Complex Topology

def w621309 : Prop := ∀ g M, M ≠ 0 → 2 ∣ M →
  (∃ (L : Type) (_ : Field L) (_ : NumberField L), Nonempty (w644027 g M L)) ∧
    (g ≠ 0 → Set.Infinite
    {u | ∃ (L : Type) (_ : Field L) (_ : NumberField L) (z : w644027 g M L), ∃ b b',
      u = z.i (z.y b / z.y b')})

def w755921 (s t : Fin 2) : v892385 Unit 2 := (fun _ => s, fun _ => t)

noncomputable def w868790 (s t : Fin 2) (τ : ℂ) : ℂ :=
  w498431 (diagonal fun _ : Unit => τ) (w680086 (w755921 s t))

variable {τ : ℂ}

theorem w188338 {Ω : Matrix Unit Unit ℂ} (h : w021954 Ω) (x : w340506 Unit) :
    v779970 2 Ω (-x) (w755921 1 1) = -v779970 2 Ω x (w755921 1 1) := by
  have e : x + w680086 (w755921 1 1) = -(-x + w680086 (w755921 1 1)) + w099752
    (1, 1) := by ext <;> simp [w755921, w680086, w099752] <;> ring
  rw [w944069 h, w944069 h, w360844, w360844, e,
    w510129 h, w109532, ← w667545, ← w928827, ← mul_assoc,
    ← w928827,
    ← neg_mul, ← neg_one_mul (w244397 _), ← zpow_one (-1 : ℂ), ← w667545,
      ← w928827, w205253 (-1)]
  simp [w040172, w755921, w680086, w099752, dotProduct]
  ring

theorem w307274 (h : 0 < τ.im) :
    w868790 1 1 τ = 0 ∧ w868790 0 0 τ ^ 4 = w868790 1 0 τ ^ 4 + w868790 0 1 τ ^ 4 := by
  have h₁ := w891082 (ν := Unit) h
  have e : w868790 1 1 τ = 0 := by
    have := w188338 h₁ 0
    rw [neg_zero, w944069 h₁, w360844, zero_add, CharZero.eq_neg_self_iff,
      mul_eq_zero_iff_left (w232323 _)] at this
    exact this
  obtain ⟨c, -, hc⟩ := w243024 h₁
  have e₁ := hc (w755921 1 1)
  rw [← ((Equiv.funUnique Unit (Fin 2)).prodCongr (Equiv.funUnique Unit (Fin 2))).symm.sum_comp,
    Fintype.sum_prod_type] at e₁
  change c _ * w868790 1 1 τ = ∑ s, ∑ t,
    w244397 (-2 * w040172 (w680086 (w755921 1 1))
    (w099752 (w881019 (w755921 s t)))) *
    (w244397 ((w881019 (w755921 s t)).1 ⬝ᵥ (w881019 (w755921 s t)).2 : ℤ) * w868790 s t
      τ ^ 4) at e₁
  have p : w244397 1 = -1 := by simpa using w667545 1
  have m : w244397 (-1) = -1 := by simpa using w667545 (-1)
  simp [e, w040172, w755921, w680086, w099752, w881019, dotProduct,
    w922061, p, m] at e₁
  exact ⟨e, by linear_combination -e₁⟩

private theorem w133656 (s : Fin 2) : w868790 s 0 τ = ∑' l :
    Unit → ℤ, w244397 ((l () + (s : ℕ) / 2) ^ 2 * τ) := by
  rw [w868790, ← w766430 (isSymm_diagonal _), w767398]
  refine tsum_congr fun l => ?_
  rw [Option.elim, one_mul]
  congr 1
  simp [w755921, w680086, w903786, dotProduct, mulVec]
  ring

private theorem w777403 (s : Fin 2) :
    w868790 s 0 (τ + 2) = w244397 ((s : ℕ) ^ 2 / 2) * w868790 s 0 τ := by
  rw [w133656, w133656, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  rw [← w928827]
  exact w205253 (l () ^ 2 + l () * (s : ℕ)) (by push_cast; ring)

private theorem w371757 (s : Fin 2) : w868790 s 0 I ≠ 0 := by
  have h := w547766 (w891082 (ν := Unit) (τ := I) (by
    simp)).2 (w680086 (w755921 s 0)) none
  simp only [Option.elim, one_mul, w778902] at h
  refine ne_of_eq_of_ne ?_ (ofReal_ne_zero.2 (h.tsum_pos (fun _ =>
    (Real.exp_pos _).le) 0 (Real.exp_pos _)).ne')
  rw [w133656, ofReal_tsum]
  refine tsum_congr fun l => ?_
  rw [w244397, ofReal_exp]
  congr 1
  simp [w755921, w680086, dotProduct, mulVec]
  linear_combination Real.pi * (l () + (s : ℕ) / 2) ^ 2 * I_sq

private theorem w960502 (s t : Fin 2) :
    AnalyticOnNhd ℂ (w868790 s t) {τ | 0 < τ.im} := by
  have := w225244 (W := fun τ : ℂ => diagonal fun _ : Unit =>
    τ) (isOpen_lt continuous_const continuous_im)
    (fun _ _ => differentiableOn_id) (fun _ h =>
      (w891082 h).2) (w680086 (w755921 s t)) none
  simp only [w766430 (isSymm_diagonal _)] at this
  exact this

theorem w523708 :
    (fun τ => w868790 1 0 τ / w868790 0 0 τ) '' {τ | 0 < τ.im} ∈ 𝓝 (w868790 1 0 I / w868790 0 0 I) := by
  have m : I ∈ {τ : ℂ | 0 < τ.im} := by simp
  have a := w960502
  have n := w371757
  refine ((a 1 0 I m).fun_div (a 0 0 I m)
    (n 0)).eventually_constant_or_nhds_le_map_nhds.resolve_left (fun e => ?_)
    (Filter.image_mem_map ((isOpen_lt continuous_const continuous_im).mem_nhds m))
  have e₁ := (a 1 0).eqOn_of_preconnected_of_eventuallyEq
    ((analyticOnNhd_const (v := w868790 1 0 I / w868790 0 0 I)).mul (a 0 0))
      (convex_halfSpace_im_gt 0).isPreconnected m
    (by
      filter_upwards [e, (a 0 0 I m).continuousAt.eventually_ne (n 0)] with τ h h₀
      rw [← h, div_mul_cancel₀ _ h₀]) (show I + 2 ∈ _ by simp)
  simp only [w777403] at e₁
  obtain ⟨k, hk⟩ := w739347 (r := 1 / 4) (mul_right_cancel₀ (n 1) (by
    convert e₁ using 1
    · norm_num
    · simp [w922061, n 0]))
  have : (1 : ℝ) = 4 * k := by linarith
  have : (1 : ℤ) = 4 * k := by exact_mod_cast this
  omega

theorem w772144 : Dense {u : ℂ | IsAlgebraic ℚ u} := by
  have i : IsAlgebraic ℚ I := .of_pow two_pos (I_sq ▸ isAlgebraic_one.neg)
  refine (equivRealProdCLM.symm.surjective.denseRange.comp
    ((Rat.denseRange_cast (𝕜 := ℝ)).prodMap Rat.denseRange_cast)
      equivRealProdCLM.symm.continuous).mono ?_
  rintro _ ⟨⟨a, b⟩, rfl⟩
  simpa [equivRealProdCLM_symm_apply] using (isAlgebraic_ratCast ℚ a).add
    ((isAlgebraic_ratCast ℚ b).mul i)

theorem w418391 (h : 0 < τ.im) (alg : IsAlgebraic ℚ (w868790 1 0 τ / w868790 0 0 τ))
    (ne : (w868790 1 0 τ / w868790 0 0 τ) ^ 5 ≠ w868790 1 0 τ / w868790 0 0 τ) (g : ℕ) {M : ℕ}
      (M₀ : M ≠ 0) (hM : 2 ∣ M) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (z : w644027 g M L), z.Ω = diagonal fun _ =>
      τ := by
  have h₁ := w891082 (ν := Unit) h
  obtain ⟨e₁, e₂⟩ := w307274 h
  obtain ⟨n₁, n₀⟩ : w868790 1 0 τ ≠ 0 ∧ w868790 0 0 τ ≠ 0 :=
    div_ne_zero_iff.1 fun e => ne (by simp [e])
  have e₃ : (w868790 0 1 τ / w868790 0 0 τ) ^ 4 = 1 - (w868790 1 0 τ / w868790 0 0 τ) ^ 4 := by
    field_simp
    linear_combination -e₂
  have all : ∀ s t, IsAlgebraic ℚ (w868790 s t τ / w868790 0 0 τ) ∧
    (w868790 s t τ = 0 → w755921 s t = w755921 1 1) := by
    simp only [Fin.forall_fin_two]
    exact ⟨⟨⟨div_self n₀ ▸ isAlgebraic_one, (absurd · n₀)⟩,
      .of_pow (n := 4) (by norm_num) (e₃ ▸ isAlgebraic_one.sub (alg.pow 4)), fun e => (ne (by
        rw [e] at e₃
        linear_combination w868790 1 0 τ / w868790 0 0 τ * e₃)).elim⟩,
      ⟨alg, (absurd · n₁)⟩, by simpa [e₁] using isAlgebraic_zero, fun _ => trivial⟩
  have one := w468902 h₁ n₀ (fun d => (all (d.1 ()) (d.2 ())).1)
    (fun b e => (show b = w755921 1 1 from (all (b.1 ()) (b.2 ())).2 e) ▸ w188338 h₁) M₀ hM
  obtain ⟨c, c₀, hc⟩ := w417468 (ν := Fin g) h
  let y := fun b : v892385 (Fin g) M => ∏ i, w071700 M (diagonal fun _ => τ) (fun _ : Unit =>
    b.1 i, fun _ => b.2 i) / w868790 0 0 τ
  let L := IntermediateField.adjoin ℚ (insert (w244397 (1 / M ^ 2)) (Set.range y))
  have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin (by
    rintro _ (rfl | ⟨b, rfl⟩)
    · simpa using (w490886 (1 / M ^ (2 : ℕ))).isIntegral
    · exact IsIntegral.prod _ fun i _ => (one _).isIntegral)
  refine ⟨L, inferInstance, {}, ⟨_, algebraMap L ℂ, fun b =>
    ⟨y b, IntermediateField.subset_adjoin _ _ (by simp)⟩,
    w891082 h, ⟨⟨_, IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)⟩, rfl⟩,
    c * ∏ _ : Fin g, w868790 0 0 τ, mul_ne_zero c₀ (Finset.prod_ne_zero_iff.2 fun _ _ => n₀),
      funext fun b => ?_⟩, rfl⟩
  change _ = _ * y b
  rw [w071700, hc, mul_assoc, ← Finset.prod_mul_distrib]
  exact congrArg _ (Finset.prod_congr rfl fun i _ => (mul_div_cancel₀ _ n₀).symm)

theorem w691403 {S : Set ℂ} (hS : S.Finite) : ∃ τ, 0 < τ.im ∧ w868790 0 0 τ ≠ 0 ∧
    w868790 1 0 τ / w868790 0 0 τ ∉ S ∧ ∀ g M, M ≠ 0 → 2 ∣ M →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (z : w644027 g M L), z.Ω = diagonal fun _ =>
        τ := by
  have w757149 : {u : ℂ | u ^ 5 = u}.Finite := by
    refine (Polynomial.finite_setOfPred_isRoot (p := .X ^ 5 - .X) fun e => ?_).subset fun u hu => by
      simpa [sub_eq_zero]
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
    simp [w868790, w680086, w755921, mul_div_mul_right _ _ j₀]
  have e' := congrArg₂ (· / ·) (e 1) (e 0)
  simp only [mul_div_mul_left _ _ w568087, mul_div_mul_left _ _ c₀, ← map_div₀] at e'
  rw [mul_div_mul_right _ _ (Finset.prod_ne_zero_iff.2 fun _ _ => n₀)] at e'
  exact hS ⟨L, _, ‹_›, z, _, _, e'.symm⟩

end w595962

end
