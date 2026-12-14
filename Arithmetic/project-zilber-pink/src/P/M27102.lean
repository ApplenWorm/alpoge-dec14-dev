import P.M14240

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w581521.Z.w601201
open Matrix MvPolynomial Filter Topology Metric
variable {s N i : ℕ} {A : w779472 s → Fin s → w779472 s} {p : w779472 s} {f g : w779472 s → ℂ}

theorem w151086 {r : ENNReal} {q : FormalMultilinearSeries ℂ (w779472 s) ℂ} (h : HasFPowerSeriesOnBall f q p r) (n : ℕ) (v : Fin n → Fin s) :
    w080424 (w739279 s) (List.ofFn v) f =ᶠ[𝓝 p] fun x => iteratedFDeriv ℂ n f x fun k => Pi.single (v k) 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ]
    filter_upwards [w602365 (A := w739279 s) (ih fun k => v k.succ) [v 0],
      w644468 (h.analyticOnNhd.iteratedFDeriv n p (mem_eball_self h.r_pos))] with x e d
    exact e.trans (fderiv_continuousMultilinear_apply_const_apply d _ _)
theorem flat (hf : AnalyticAt ℂ f p) (h : ∀ ν, w080424 (w739279 s) (v489123 ν) f p = 0) : ∀ᶠ w in 𝓝 p, f w = 0 := by
  obtain ⟨q, r, hq⟩ := id hf
  have z : ∀ n v, iteratedFDeriv ℂ n f p v = 0 := fun n => DFunLike.congr_fun (Module.Basis.ext_multilinear
    (f := (iteratedFDeriv ℂ n f p).toMultilinearMap) (g := 0) (fun _ => Pi.basisFun ℂ (Fin s)) fun v => by
      simp only [Pi.basisFun_apply]
      exact (w151086 hq n v).self_of_nhds.symm.trans ((v639631 hf (List.perm_iff_count.2 fun a => (w858866
        (Finsupp.equivFunOnFinite.symm fun a => (List.ofFn v).count a) a).symm)).self_of_nhds.trans (h _)))
  rw [← map_add_left_nhds_zero, eventually_map]
  filter_upwards [eball_mem_nhds _ hq.r_pos] with y hy
  exact (hq.hasSum_iteratedFDeriv hy).unique (by simp only [z, smul_zero]; exact hasSum_zero)
theorem w112362 {x : w779472 s → w779472 s} {v : w779472 s} {a : Fin s} (d : DifferentiableAt ℂ x p) (e : fderiv ℂ x p v = Pi.single a 1) (P : v288669 s) :
    DifferentiableAt ℂ (fun w => eval (x w) P) p ∧ fderiv ℂ (fun w => eval (x w) P) p v = eval (x p) (pderiv a P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q h k =>
    simp only [map_add]
    exact ⟨h.1.fun_add k.1, by rw [fderiv_fun_add h.1 k.1, ← h.2, ← k.2]; rfl⟩
  | mul_X P b h =>
    have k := differentiableAt_pi.1 d b
    simp only [map_mul, eval_X, pderiv_mul, map_add]
    refine ⟨h.1.fun_mul k, ?_⟩
    rw [fderiv_fun_mul h.1 k, fderiv_apply d, ← h.2, add_comm, mul_comm, show eval (x p) (pderiv a (X b)) = fderiv ℂ x p v b by
      rw [e]; rcases eq_or_ne b a with rfl | n <;> simp [*]]
    rfl
theorem w942925 (P : v288669 s) (l : List (Fin s)) : ∀ α, ∃ c ≠ 0,
    (l.foldr (fun a => pderiv a) P).coeff α = P.coeff (α + (l.map (Finsupp.single · 1)).sum) * c := by
  induction l with
  | nil => exact fun α => ⟨1, one_ne_zero, by simp⟩
  | cons a l ih => exact fun α => (ih (α + .single a 1)).elim fun c h => ⟨c * (α a + 1), mul_ne_zero h.1 (Nat.cast_add_one_ne_zero _),
      by rw [List.foldr_cons, coeff_pderiv, h.2, List.map_cons, List.sum_cons, add_assoc, mul_assoc]⟩
theorem w168800 {x : w779472 s → w779472 s} (hx : AnalyticAt ℂ x p) (x0 : x p = 0) (x1 : fderiv ℂ x p = 1) :
    v778588 (w739279 s) (fun (μ : v327689 s i) w => eval (x w) (monomial (v208596 μ) 1)) p ≠ 0 := by
  obtain ⟨A, hA, e⟩ : ∃ A : w779472 s → Fin s → w779472 s, AnalyticAt ℂ A p ∧ ∀ᶠ w in 𝓝 p, ∀ a, fderiv ℂ x w (A w a) = Pi.single a 1 :=
    ⟨fun w a => Ring.inverse (fderiv ℂ x w) (Pi.single a 1), analyticAt_pi_iff.2 fun a => (((analyticAt_inverse 1).comp_of_eq
      hx.fderiv x1).contDiffAt.clm_apply (n := ⊤) contDiffAt_const).analyticAt, (hx.fderiv.continuousAt.eventually
        (Units.isOpen.mem_nhds (x1 ▸ isUnit_one))).mono fun w u a => DFunLike.congr_fun (Ring.mul_inverse_cancel _ u) _⟩
  have k : ∀ P l, w080424 A l (fun w => eval (x w) P) =ᶠ[𝓝 p] fun w => eval (x w) (l.foldr (fun a => pderiv a) P) := fun P l => by
    induction l with
    | nil => rfl
    | cons a l ih => exact (w602365 ih [a]).trans ((e.and (w644468 hx)).mono fun w u => (w112362 u.2 (u.1 a) _).2)
  choose c c0 hc using fun (ν : v327689 s i) P => w942925 P (v489123 (v208596 ν)) 0
  obtain ⟨m, hm⟩ := w223540 s i
  refine right_ne_zero_of_mul ((hm A (fun _ => 1) (fun μ w => eval (x w) (monomial (v208596 μ) 1)) p hA analyticAt_const fun μ =>
    AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.1 hx) _).symm.trans_ne ?_)
  simp only [one_mul]
  rw [v778588, show of _ = diagonal fun ν => c ν (monomial (v208596 ν) 1) from Matrix.ext fun ν μ => (k _ _).self_of_nhds.trans (by
    beta_reduce
    rw [x0, eval_zero, constantCoeff_eq]
    refine (hc ν _).trans ?_
    simp only [sum_wd, zero_add, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.univ_sum_single, coeff_monomial]
    rcases eq_or_ne μ ν with rfl | n
    exacts [by simp, by rw [if_neg (w040237.ne n), zero_mul, diagonal_apply_ne' _ n]]), det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun ν _ => c0 _ _
theorem w800454 {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : ℕ} {v : Fin ρ → ι → ℂ} (h : LinearIndependent ℂ v) {M : Matrix ι ι ℂ}
    (d : M.det ≠ 0) : ∃ (ρ' : ℕ) (σ : ι ≃ Fin ρ ⊕ Fin ρ') (t : Fin ρ' → ι),
      (of fun ν μ => Sum.elim v (fun b => M.col (t b)) (σ μ) ν).det ≠ 0 := by
  obtain ⟨b, -, w747348, w583709, w462446⟩ := exists_linearIndepOn_extension
    ((linearIndepOn_range_iff Sum.inl_injective (Sum.elim v M.col)).2 h) (Set.subset_univ _)
  obtain ⟨ρ', t, t1, t2⟩ := (Set.toFinite (Sum.inr ⁻¹' b)).fin_param
  obtain rfl : Set.range (Sum.map id t) = b := Set.ext (Sum.forall.2 ⟨fun a => by simpa using w747348 ⟨a, rfl⟩,
    fun a => by simpa using Set.ext_iff.1 t2 a⟩)
  rw [linearIndepOn_range_iff (Sum.map_injective.2 ⟨Function.injective_id, t1⟩), Sum.elim_comp_map] at w462446
  rw [← Set.range_comp, Sum.elim_comp_map] at w583709
  have σ := (Pi.basisFun ℂ ι).indexEquiv (Module.Basis.mk w462446 ((((linearIndependent_cols_iff_isUnit.2 ((isUnit_iff_isUnit_det M).2
    d.isUnit)).span_eq_top_of_card_eq_finrank' (by simp)).ge.trans (Submodule.span_le.2
      (Set.range_subset_iff.2 fun a => w583709 ⟨.inr a, trivial, rfl⟩)))))
  exact ⟨ρ', σ, t, ((isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1 (w462446.comp σ σ.injective))).ne_zero⟩

theorem w649753 : w023450 := fun s N ρ e z p he hz inj ind => by
  obtain ⟨i, hi⟩ := IsArtinian.monotone_stabilizes (R := ℂ) ⟨fun i => OrderDual.toDual (⨅ ν ∈ {ν : Fin s →₀ ℕ | ν.degree ≤ i},
    LinearMap.ker (Fintype.linearCombination ℂ fun a => w080424 (w739279 s) (v489123 ν) (e a) p)), fun i j l =>
      OrderDual.toDual_le_toDual.2 (biInf_mono fun _ m => le_trans m l)⟩
  have li : LinearIndependent ℂ fun a (ν : v327689 s i) => w080424 (w739279 s) (v333374 ν) (e a) p := Fintype.linearIndependent_iff.2 fun c h =>
    congrFun (ind c (flat (Finset.univ.analyticAt_fun_sum fun a _ => analyticAt_const.fun_mul (he a)) fun ν =>
      (v957874 _ c analyticAt_const (fun a _ => he a) _).self_of_nhds.trans (by
        have := (OrderDual.toDual.injective (hi (i + ν.degree) (Nat.le_add_right _ _))).le (x := c)
        simp only [Submodule.mem_iInf, LinearMap.mem_ker, Fintype.linearCombination_apply] at this
        refine this (fun α m => ?_) ν (Nat.le_add_left _ _)
        obtain ⟨μ, rfl⟩ := w030159 m
        exact (Finset.sum_apply μ _ _).symm.trans (congrFun h μ))))
  obtain ⟨L, hL⟩ := (fderiv ℂ z p).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 inj)
  obtain ⟨ρ', σ, t, d⟩ := w800454 li (w168800 (i := i) (x := fun w => L.toContinuousLinearMap (z w - z p))
    ((L.toContinuousLinearMap.analyticAt _).comp (hz.sub analyticAt_const)) (by simp) ((L.toContinuousLinearMap.hasFDerivAt.comp p
      (hz.differentiableAt.hasFDerivAt.sub_const _)).fderiv.trans (ContinuousLinearMap.ext (LinearMap.congr_fun hL))))
  refine ⟨i, ρ', σ, fun b => bind₁ (fun a => (LinearMap.toMatrix' L).toMvPolynomial a - C (L (z p) a)) (monomial (v208596 (t b)) 1),
    fun y => d (.trans (congrArg det (Matrix.ext fun ν μ => ?_)) y)⟩
  rw [of_apply, of_apply]
  beta_reduce
  rcases σ μ with a | b
  · rfl
  refine congrArg (w080424 (w739279 s) (v333374 ν) · p) (funext fun w => .trans (congrArg (fun y => eval y (monomial (v208596 (t b)) 1))
    (funext fun a => ?_)) (eval₂Hom_bind₁ _ _ _ _).symm)
  refine .trans ?_ (map_sub (eval (z w)) _ _).symm
  rw [eval_C, toMvPolynomial_eval_eq_apply, LinearMap.toMatrix'_mulVec, map_sub]; rfl

end w581521.Z.w601201
