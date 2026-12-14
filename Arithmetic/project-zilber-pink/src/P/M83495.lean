import P.M37676

set_option autoImplicit false
noncomputable section
namespace w175273.S.w960598
open Matrix Complex w581521 w581521.L Set Topology
variable {n d : ℕ} {D : w194980 n} {ξ ν μ μ₀ : w295602 n ℂ} {X : Matrix (Fin d) (Fin n) ℂ}

theorem w346350 (x : w295602 n ℂ) : ad D.L ℂ x *ᵥ x = 0 := by linear_combination (norm := module) (2⁻¹ : ℂ) • w605519 (L := D.L) x x
theorem w374330 {M : w427199 n ℂ} (h : X * M = -X) : X * w804872 M = X := by
  rw [w804872, Matrix.mul_smul, Matrix.mul_sub, ← Matrix.mul_assoc, h, Matrix.neg_mul, h]; module
theorem w776711 (h : X * ad D.L ℂ μ = -X) (t : w062698 D μ₀ ξ μ) : X *ᵥ (μ₀ + ξ) = 0 := by
  have a := congrArg (X *ᵥ ·) t
  have b := congrArg (X *ᵥ ·) (w346350 (D := D) μ)
  simp only [mulVec_mulVec, h, neg_mulVec, mulVec_zero, mulVec_sub X] at a b
  linear_combination (norm := module) (2⁻¹ : ℂ) • a - b
theorem w451517 (c : μ ∈ w715738 D) (h : X * ad D.L ℂ μ = -X) (e : ad D.L ℂ μ *ᵥ ν = ν) : X * ad D.L ℂ ν = 0 := by
  rw [← w374330 h, Matrix.mul_assoc, w145241 (w069397 c) e, Matrix.mul_zero]
theorem v233583 (c₀ : μ₀ ∈ w715738 D) (c : μ ∈ w715738 D) (e : ad D.L ℂ μ₀ *ᵥ ξ = -ξ) (t : w062698 D μ₀ ξ μ) :
    X * ad D.L ℂ μ = -X ↔ X * e2 D ξ * ad D.L ℂ μ₀ = -(X * e2 D ξ) := by
  obtain ⟨a, b⟩ := w461977 (w964515 (w069397 c₀) e).2
  have m : e2 D ξ *ᵥ μ₀ = μ₀ + ξ := by
    simp only [e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, w605519 ξ μ₀, e, neg_neg, w346350, smul_zero, add_zero]
  have s : ad D.L ℂ μ = ad D.L ℂ (μ₀ + ξ) + ad D.L ℂ (μ - (μ₀ + ξ)) := by rw [← w512220, add_sub_cancel]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := w451517 c h t
    rw [s, Matrix.mul_add, this, add_zero] at h
    rw [Matrix.mul_assoc, a, m, ← Matrix.mul_assoc, h, Matrix.neg_mul]
  · obtain ⟨p, q⟩ : ∃ p, e2 D ξ *ᵥ p = μ - (μ₀ + ξ) := ⟨e2 D (-ξ) *ᵥ _, by rw [mulVec_mulVec, b, one_mulVec]⟩
    rw [w062698, s, add_mulVec, w346350, add_zero, ← q, ← m, ← a.w059037] at t
    have := w451517 c₀ h (mulVec_injective_of_isUnit (IsUnit.of_mul_eq_one _ b) t)
    rw [s, ← q, ← m, a.w819044 b, a.w819044 b, Matrix.mul_add]
    simp only [← Matrix.mul_assoc]
    rw [h, this, Matrix.zero_mul, add_zero, Matrix.neg_mul, Matrix.mul_assoc, b, Matrix.mul_one]
theorem v236714 {P : w427199 n ℂ} {K : Submodule ℂ (w295602 n ℂ)} (r : Module.finrank ℂ K = d) (h : ∀ v, P *ᵥ v ∈ K) (k : ∀ v ∈ K, P *ᵥ v = v) :
    ∃ (A : Matrix (Fin n) (Fin d) ℂ) (Y : Matrix (Fin d) (Fin n) ℂ), A * Y = P ∧ Y * A = 1 :=
  let ε := LinearEquiv.ofFinrankEq K (w295602 d ℂ) (r.trans (Module.finrank_fin_fun ℂ).symm)
  ⟨LinearMap.toMatrix' (K.subtype ∘ₗ ε.symm.toLinearMap), LinearMap.toMatrix' (ε.toLinearMap ∘ₗ P.mulVecLin.codRestrict K h),
    w231635 fun v => by
      rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
      exact congrArg Subtype.val (ε.symm_apply_apply _), w231635 fun v => by
      rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, one_mulVec]
      exact (congrArg ε (Subtype.ext (k _ (ε.symm v).2))).trans (ε.apply_symm_apply v)⟩
theorem w464246 (x) : AnalyticAt ℝ X.mulVec x := ((LinearMap.toContinuousLinearMap X.mulVecLin).analyticAt x).restrictScalars
theorem w504903 {M : w427199 n ℂ} : Mᵀ * Xᵀ = -Xᵀ ↔ X * M = -X := by rw [← transpose_mul, ← transpose_neg, transpose_inj]
theorem v929462 (h : μ₀ ∈ w715738 D) : ∃ g g' y₀, v229830 D y₀ ∧ w954675 D.L g ∧ g * g' = 1 ∧ μ₀ = g *ᵥ m₀ D y₀ ∧
    g.mulVec '' {μ | ∃ y ∈ w686899 D y₀, ∃ v ∈ G D ℝ 1, ∃ s ∈ G D ℂ 2, μ = w539019 D y v s} = v202846 D μ₀ := by
  obtain ⟨y, v, s, h, w573381, hs, e⟩ := h
  obtain rfl : μ₀ = w539019 D y v s := e
  obtain ⟨a, b, c⟩ := w934462 (y := y) w573381 hs
  refine ⟨_, _, y, h, a, b, c, Subset.antisymm ?_ fun μ q => ⟨(e2 D (-v337716 v) * e2 D (-s)) *ᵥ μ, (w176196 h w573381 hs).1 ?_, by rw [mulVec_mulVec, b, one_mulVec]⟩⟩
  · rintro _ ⟨μ, q, rfl⟩
    rw [← mulVec_mulVec, w860873 hs, ← w880670]
    exact w596545 h w573381 hs hs (w830728 (w992055 h w573381 hs w573381) ((w176196 h w573381 hs).2 q))
  · rw [← mulVec_mulVec, w860873 ((G D ℂ 2).neg_mem hs), ← w669223, ← w880670]
    exact w830728 (w992055 h w573381 hs ((G D ℝ 1).neg_mem w573381)) (w596545 h w573381 hs ((G D ℂ 2).neg_mem hs) q)

theorem w244467 : w442062 := fun n D μ₀ h₀ => by
  have c₀ := w069397 h₀
  obtain ⟨g, g', y₀, hy, a, b, e₀, w770710⟩ := v929462 h₀
  have b' := mul_eq_one_comm.1 b
  obtain ⟨O, Ψ, w802905, w538570, w179563, w413218, w225275⟩ := v537254 n D y₀ hy
  have p1 : ad D.L ℂ μ₀ * w804872 (ad D.L ℂ μ₀) = -w804872 (ad D.L ℂ μ₀) := by rw [w804872, mul_smul_comm, mul_sub, ← mul_assoc, c₀, ← smul_neg, neg_sub]
  have p2 : w804872 (ad D.L ℂ μ₀) * ad D.L ℂ μ₀ = -w804872 (ad D.L ℂ μ₀) := by rw [w804872, smul_mul_assoc, sub_mul, c₀, ← smul_neg, neg_sub]
  have w042049 : ∀ v, ad D.L ℂ μ₀ *ᵥ v = -v → w804872 (ad D.L ℂ μ₀) *ᵥ v = v := fun v e => by
    rw [w804872, smul_mulVec, sub_mulVec, ← mulVec_mulVec, e, mulVec_neg, e]; module
  obtain ⟨A, Y, e1, w694113⟩ := v236714 (P := w804872 (ad D.L ℂ μ₀)) (K := LinearMap.ker (ad D.L ℂ μ₀ + 1).mulVecLin) (d := w293545 D μ₀)
    (Nat.eq_sub_of_add_eq' ((LinearMap.finrank_range_add_finrank_ker _).trans (Module.finrank_fin_fun ℂ)))
    (fun v => by rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, add_mul, p1, one_mul, neg_add_cancel, zero_mulVec])
    fun v q => w042049 v (eq_neg_of_add_eq_zero_left (by simpa [add_mulVec] using q))
  have w191004 : w804872 (ad D.L ℂ μ₀) * A = A := by rw [← e1, Matrix.mul_assoc, w694113, Matrix.mul_one]
  have w864074 : Y * w804872 (ad D.L ℂ μ₀) = Y := by rw [← e1, ← Matrix.mul_assoc, w694113, Matrix.one_mul]
  have w636913 : ad D.L ℂ μ₀ * A = -A := by rw [← w191004, ← Matrix.mul_assoc, p1, Matrix.neg_mul]
  have w117776 : Y * ad D.L ℂ μ₀ = -Y := by rw [← w864074, Matrix.mul_assoc, p2, Matrix.mul_neg]
  have w383109 : ∀ w, ad D.L ℂ μ₀ *ᵥ A *ᵥ w = -(A *ᵥ w) := fun w => by rw [mulVec_mulVec, w636913, neg_mulVec]
  have w221971 := fun w => (w461977 (w964515 c₀ (w383109 w)).2).2
  have mp : ∀ w, g' *ᵥ A *ᵥ w ∈ O → g *ᵥ Ψ (g' *ᵥ A *ᵥ w) ∈ v202846 D μ₀ := fun w q => w770710.le ⟨_, w225275.le ⟨_, q, rfl⟩, rfl⟩
  have tr : ∀ w, g' *ᵥ A *ᵥ w ∈ O → w062698 D μ₀ (A *ᵥ w) (g *ᵥ Ψ (g' *ᵥ A *ᵥ w)) := fun w q => by
    have := (w413218 _ q).2.2.2.map a
    rwa [← e₀, mulVec_mulVec _ g g', b, one_mulVec] at this
  have w983981 := fun w q X => v233583 (X := X) (d := w293545 D μ₀) h₀ (connectedComponentIn_subset _ _ (mp w q)) (w383109 w) (tr w q)
  have sj : ∀ μ ∈ v202846 D μ₀, ∃ w, g' *ᵥ A *ᵥ w ∈ O ∧ g *ᵥ Ψ (g' *ᵥ A *ᵥ w) = μ := fun μ q => by
    obtain ⟨_, ⟨ξ, m, rfl⟩, rfl⟩ := ((congrArg _ w225275).trans w770710).ge q
    refine ⟨Y *ᵥ g *ᵥ ξ, ?_⟩
    rw [mulVec_mulVec _ A Y, e1, w042049 _ (by rw [e₀, ← a.w059037, (w413218 ξ m).1, mulVec_neg]), mulVec_mulVec, b', one_mulVec]
    exact ⟨m, rfl⟩
  have fr : ∀ w, g' *ᵥ A *ᵥ w ∈ O → w012146 D μ₀ (g *ᵥ Ψ (g' *ᵥ A *ᵥ w)) ((e2 D (-(A *ᵥ w)))ᵀ * Yᵀ :) := fun w q => by
    have k : Y * e2 D (-(A *ᵥ w)) * e2 D (A *ᵥ w) = Y := by rw [Matrix.mul_assoc, mul_eq_one_comm.1 (w221971 w), Matrix.mul_one]
    rw [← transpose_mul]
    refine ⟨mp w q, (w504903 (X := Y * e2 D (-(A *ᵥ w)))).2 ((w983981 w q _).2 (by rw [k]; exact w117776)),
      (rank_transpose (Y * e2 D (-(A *ᵥ w)))).trans ((rank_le_height _).antisymm ?_)⟩
    have := rank_mul_le_left (Y * e2 D (-(A *ᵥ w))) (e2 D (A *ᵥ w) * A)
    rwa [← Matrix.mul_assoc, k, w694113, rank_one, Fintype.card_fin] at this
  have w145165 : ∀ w w' F, g' *ᵥ A *ᵥ w ∈ O → g' *ᵥ A *ᵥ w' ∈ O → w012146 D μ₀ (g *ᵥ Ψ (g' *ᵥ A *ᵥ w)) F →
      w012146 D μ₀ (g *ᵥ Ψ (g' *ᵥ A *ᵥ w')) F → w = w' := fun w w' F q q' f f' => by
    have r := (rank_transpose (of F)).trans f.2.2
    replace f := (w504903 (X := (of F)ᵀ)).1 f.2.1
    replace f' := (w504903 (X := (of F)ᵀ)).1 f'.2.1
    generalize (of F)ᵀ = X at f f' r
    have z : ad D.L ℂ (A *ᵥ w) * A = 0 := by
      have := congrArg (· * A) (w964515 c₀ (w383109 w)).1
      simpa only [Matrix.mul_assoc, w191004, Matrix.zero_mul] using this
    have k := w374330 ((w983981 w q X).1 f)
    rw [← e1, ← Matrix.mul_assoc, Matrix.mul_assoc X, show e2 D (A *ᵥ w) * A = A by
      simp [e2, Matrix.add_mul, pow_two, Matrix.mul_assoc, z]] at k
    refine mulVec_injective_of_isUnit (A := X * A) (mulVec_surjective_iff_isUnit.1 fun u => ?_) ?_
    · obtain ⟨x, rfl⟩ := (Submodule.eq_top_of_finrank_eq (S := LinearMap.range X.mulVecLin) (r.trans (by simp))).ge (x := u) trivial
      exact ⟨Y *ᵥ e2 D (-(A *ᵥ w)) *ᵥ x, by
        rw [mulVec_mulVec, k, mulVec_mulVec, Matrix.mul_assoc, w221971, Matrix.mul_one, mulVecLin_apply]⟩
    · have := (w776711 f (tr w q)).trans (w776711 f' (tr w' q')).symm
      rwa [mulVec_add, mulVec_add, add_right_inj, mulVec_mulVec, mulVec_mulVec] at this
  have al : ∀ w, AnalyticAt ℝ (fun w => g' *ᵥ A *ᵥ w) w := fun w => (w464246 _).comp (w464246 w)
  refine ⟨Yᵀ, A, {w | g' *ᵥ A *ᵥ w ∈ O}, fun w => g *ᵥ Ψ (g' *ᵥ A *ᵥ w), isOpen_iff_mem_nhds.2 fun w q =>
    ((al w).continuousAt.tendsto.eventually (w413218 _ q).2.1).mono fun w k => k ?_,
    w802905.linear_preimage ((g'.mulVecLin ∘ₗ A.mulVecLin).restrictScalars ℝ), ⟨mp, fun w q w' q' e => w145165 w w' _ q q' (fr w q)
      ((congrArg (w012146 D μ₀ · _) e).mp (fr w q)), sj⟩, fun w q => (w464246 _).comp ((w413218 _ q).2.2.1.comp (f := fun w => g' *ᵥ A *ᵥ w) (al w)),
    by simp only [mulVec_zero, w179563, ← e₀], w636913, by rw [← transpose_mul, w694113, transpose_one], fr, fun μ μ' F f f' => ?_⟩
  · rw [show m₀ D y₀ = g' *ᵥ μ₀ by rw [e₀, mulVec_mulVec, b', one_mulVec], ← (a.v308409 b).w059037, w383109, mulVec_neg]
  · obtain ⟨w, q, rfl⟩ := sj μ f.1
    obtain ⟨w', q', rfl⟩ := sj μ' f'.1
    rw [w145165 w w' F q q' f f']

end w175273.S.w960598
