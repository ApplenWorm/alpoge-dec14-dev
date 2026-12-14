module
public import P.M26446

@[expose] public section

namespace w387988

open w351061 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace w383321

open EisensteinSeries Filter Topology Matrix

abbrev w582073 (M : ℕ) : Type :=
  {v : Fin 2 → ℤ // v 0 ≡ 1 [ZMOD M] ∨ v 0 ≡ -1 [ZMOD M]}

theorem w732507 (M : ℕ) (x : ℤ) :
    (x ≡ 1 [ZMOD M] ∨ x ≡ -1 [ZMOD M]) ↔ ((x : ZMod M) = 1 ∨ (x : ZMod M) = -1) := by
  simp [← ZMod.intCast_eq_intCast_iff]

theorem w157208 (M : ℕ) (σ : SL(2, ℤ)) (τ : ℍ) :
    (w202921 M ∣[(4 : ℤ)] σ) τ = ∑' v : w582073 M, eisSummand 4 (v.1 ᵥ* σ) τ := by
  rw [ModularForm.SL_slash_apply, w202921, ← tsum_mul_right]
  congr 1
  ext v
  have h := zpow_ne_zero (4 : ℤ) (denom_ne_zero σ τ)
  rw [eisSummand_SL2_apply, mul_comm _ (eisSummand 4 _ τ), mul_assoc, ← zpow_add₀ (denom_ne_zero σ τ)]
  simp

def w522017 (n : ℕ) : ℍ :=
  UpperHalfPlane.mk (((n : ℂ) + 1) * Complex.I) (by simp; positivity)

theorem w487972 (w : Fin 2 → ℤ) (τ : ℍ) :
    ‖eisSummand 4 w τ‖ = (Complex.normSq ((w 0 : ℂ) * τ + w 1) ^ 2)⁻¹ := by
  rw [eisSummand, norm_zpow, Complex.normSq_eq_norm_sq, _root_.zpow_neg]
  congr 1
  norm_cast
  ring

theorem w623902 (w : Fin 2 → ℤ) (n : ℕ) :
    Complex.normSq ((w 0 : ℂ) * w522017 n + w 1) = (w 1 : ℝ) ^ 2 + ((w 0 : ℝ) * (n + 1)) ^ 2 := by
  simp [w522017, Complex.normSq_apply]
  ring

theorem w609420 (w : Fin 2 → ℤ) (n : ℕ) :
    ‖eisSummand 4 w (w522017 n)‖ ≤ ‖eisSummand 4 w (w522017 0)‖ := by
  rw [w487972, w487972, w623902, w623902]
  simp only [Nat.cast_zero, zero_add, mul_one]
  by_cases h : w = 0
  · simp [h]
  have hw : w 0 ≠ 0 ∨ w 1 ≠ 0 := by
    by_contra! hw
    exact h (funext fun i => by fin_cases i <;> simp [hw.1, hw.2])
  have hpos : 0 < (w 1 : ℝ) ^ 2 + (w 0 : ℝ) ^ 2 := by
    rcases hw with hw | hw
    · have : (0 : ℝ) < (w 0 : ℝ) ^ 2 := by positivity
      nlinarith [sq_nonneg (w 1 : ℝ)]
    · have : (0 : ℝ) < (w 1 : ℝ) ^ 2 := by positivity
      nlinarith [sq_nonneg (w 0 : ℝ)]
  apply inv_anti₀ (by positivity)
  apply pow_le_pow_left₀ hpos.le
  have : (1 : ℝ) ≤ (n : ℝ) + 1 := by simp
  nlinarith [sq_nonneg (w 0 : ℝ), mul_le_mul_of_nonneg_left this (sq_nonneg (w 0 : ℝ))]

noncomputable def w143567 (w : Fin 2 → ℤ) : ℝ :=
  if w 0 = 0 then ((w 1 : ℝ) ^ 4)⁻¹ else 0

theorem w683176 (w : Fin 2 → ℤ) :
    Tendsto (fun n => eisSummand 4 w (w522017 n)) atTop (𝓝 (w143567 w : ℂ)) := by
  by_cases h : w 0 = 0
  · simp [eisSummand, w143567, h, _root_.zpow_neg]
  simp only [w143567, h, ↓reduceIte, Complex.ofReal_zero]
  apply squeeze_zero_norm (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  rw [w487972, w623902]
  have h1 : (1 : ℝ) ≤ (w 0 : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ w 0 ^ 2 := by nlinarith [Int.one_le_abs h, sq_abs (w 0)]
    exact_mod_cast this
  have h2 : (n : ℝ) + 1 ≤ (w 1 : ℝ) ^ 2 + ((w 0 : ℝ) * (n + 1)) ^ 2 := by
    have : (0 : ℝ) ≤ n := by positivity
    nlinarith [sq_nonneg (w 1 : ℝ), mul_le_mul_of_nonneg_right h1 (sq_nonneg ((n : ℝ) + 1))]
  rw [one_div]
  apply inv_anti₀ (by positivity)
  nlinarith [sq_nonneg ((w 1 : ℝ) ^ 2 + ((w 0 : ℝ) * (n + 1)) ^ 2)]

theorem w108286 (σ : SL(2, ℤ)) :
    Function.Injective fun w : Fin 2 → ℤ => w ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ) := by
  intro a b h
  have := congrArg (fun w => w ᵥ* ((σ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) h
  simp only [Matrix.vecMul_vecMul] at this
  rwa [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one,
    Matrix.vecMul_one, Matrix.vecMul_one] at this

theorem w251064 (M : ℕ) (σ : SL(2, ℤ)) :
    Summable fun v : w582073 M => ‖eisSummand 4 (v.1 ᵥ* σ) (w522017 0)‖ :=
  (summable_norm_eisSummand (k := 4) (by norm_num) (w522017 0)).comp_injective
    ((w108286 σ).comp Subtype.val_injective)

theorem w083376 (w : Fin 2 → ℤ) : w143567 w ≤ ‖eisSummand 4 w (w522017 0)‖ := by
  rw [w143567]
  split_ifs with h
  · rw [w487972, w623902, h]
    apply le_of_eq
    push_cast
    ring
  · exact norm_nonneg _

theorem w126477 (w : Fin 2 → ℤ) : 0 ≤ w143567 w := by
  rw [w143567]
  split_ifs <;> positivity

noncomputable def w929141 (M : ℕ) (σ : SL(2, ℤ)) : ℝ :=
  ∑' v : w582073 M, w143567 (v.1 ᵥ* σ)

theorem w971074 (M : ℕ) (σ : SL(2, ℤ)) :
    Summable fun v : w582073 M => w143567 (v.1 ᵥ* σ) :=
  (w251064 M σ).of_nonneg_of_le (fun _ => w126477 _) (fun _ => w083376 _)

theorem w964397 (M : ℕ) (σ : SL(2, ℤ)) :
    Tendsto (fun n => (w202921 M ∣[(4 : ℤ)] σ) (w522017 n)) atTop
      (𝓝 (w929141 M σ : ℂ)) := by
  simp_rw [w157208, w929141, Complex.ofReal_tsum]
  exact tendsto_tsum_of_dominated_convergence (w251064 M σ)
    (fun v => w683176 _)
    (Eventually.of_forall fun n v => w609420 _ n)


theorem w665559 (σ : SL(2, ℤ)) : σ 0 0 * σ 1 1 - σ 0 1 * σ 1 0 = 1 := by
  have := σ.2
  rwa [Matrix.det_fin_two] at this

theorem w746233 (M : ℕ) (x : ℤ) :
    (-x ≡ 1 [ZMOD M] ∨ -x ≡ -1 [ZMOD M]) ↔ (x ≡ 1 [ZMOD M] ∨ x ≡ -1 [ZMOD M]) := by
  rw [w732507, w732507]
  push_cast
  rw [neg_eq_iff_eq_neg, neg_eq_iff_eq_neg, neg_neg, or_comm]

def w087003 (σ : SL(2, ℤ)) : Fin 2 → ℤ := ![-σ 1 0, σ 0 0]

theorem w172680 (σ : SL(2, ℤ)) (t : ℤ) :
    (t • w087003 σ) ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ) = ![0, t] := by
  ext i
  fin_cases i
  · simp [w087003, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    ring
  · simp [w087003, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    linear_combination t * w665559 σ

theorem w418665 (t : ℤ) : w143567 ![0, t] = ((t : ℝ) ^ 4)⁻¹ := by
  simp [w143567]

theorem w654658 (σ : SL(2, ℤ)) (v : Fin 2 → ℤ)
    (h : (v ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ)) 0 = 0) :
    v = (v ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ)) 1 • w087003 σ := by
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h ⊢
  have w557112 := w665559 σ
  ext i
  fin_cases i
  · simp [w087003]
    linear_combination σ 1 1 * h - v 0 * w557112
  · simp [w087003]
    linear_combination -(σ 0 1) * h - v 1 * w557112

theorem w457238 (M : ℕ) (σ : SL(2, ℤ)) (h : σ 1 0 ≡ 1 [ZMOD M] ∨ σ 1 0 ≡ -1 [ZMOD M]) :
    2 ≤ w929141 M σ := by
  have hu : w087003 σ 0 ≡ 1 [ZMOD M] ∨ w087003 σ 0 ≡ -1 [ZMOD M] := by
    rw [show w087003 σ 0 = -σ 1 0 from rfl, w746233]
    exact h
  have w573381 : (-w087003 σ) 0 ≡ 1 [ZMOD M] ∨ (-w087003 σ) 0 ≡ -1 [ZMOD M] := by
    rw [show (-w087003 σ) 0 = σ 1 0 by simp [w087003]]
    exact h
  have hpq : (⟨w087003 σ, hu⟩ : w582073 M) ≠ ⟨-w087003 σ, w573381⟩ := by
    intro hpq
    have h0 := congrArg (fun x : w582073 M => x.1 0) hpq
    have h1 := congrArg (fun x : w582073 M => x.1 1) hpq
    simp only [w087003, Pi.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have w754179 : σ 1 0 = 0 := by omega
    have w783849 : σ 0 0 = 0 := by omega
    have := w665559 σ
    rw [w754179, w783849] at this
    simp at this
  have hsum := (w971074 M σ).sum_le_tsum {⟨w087003 σ, hu⟩, ⟨-w087003 σ, w573381⟩}
    (fun _ _ => w126477 _)
  rw [Finset.sum_pair hpq] at hsum
  have e1 : w087003 σ ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ) = ![0, 1] := by
    simpa using w172680 σ 1
  have e2 : (-w087003 σ) ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ) = ![0, -1] := by
    simpa using w172680 σ (-1)
  simp only [e1, e2, w418665] at hsum
  norm_num at hsum
  exact hsum

theorem w912377 :
    HasSum (fun t : ℤ => ((t : ℝ) ^ 4)⁻¹) (π ^ 4 / 45) := by
  have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_four
  have h' : HasSum (fun n : ℕ => (((n : ℝ) + 1) ^ 4)⁻¹) (π ^ 4 / 90) := by
    convert h using 1
    · funext n
      push_cast
      rw [one_div]
    · simp
  have w165376 : (fun n : ℕ => ((((n : ℤ) + 1 : ℤ) : ℝ) ^ 4)⁻¹) = fun n : ℕ => (((n : ℝ) + 1) ^ 4)⁻¹ := by
    funext n
    push_cast
    ring
  have w471480 : (fun n : ℕ => (((-((n : ℤ) + 1) : ℤ) : ℝ) ^ 4)⁻¹) =
      fun n : ℕ => (((n : ℝ) + 1) ^ 4)⁻¹ := by
    funext n
    push_cast
    congr 1
    ring
  have hpos : HasSum (fun n : ℕ => ((((n : ℤ) + 1 : ℤ) : ℝ) ^ 4)⁻¹) (π ^ 4 / 90) := by
    rw [w165376]
    exact h'
  have hneg : HasSum (fun n : ℕ => (((-((n : ℤ) + 1) : ℤ) : ℝ) ^ 4)⁻¹) (π ^ 4 / 90) := by
    rw [w471480]
    exact h'
  convert HasSum.of_add_one_of_neg_add_one (f := fun t : ℤ => ((t : ℝ) ^ 4)⁻¹) hpos hneg using 1
  simp
  ring

theorem w742148 (M : ℕ) (σ : SL(2, ℤ))
    (h : ¬(σ 1 0 ≡ 1 [ZMOD M] ∨ σ 1 0 ≡ -1 [ZMOD M])) : w929141 M σ < 2 := by
  set F : (Fin 2 → ℤ) → ℝ := {v : Fin 2 → ℤ | v 0 ≡ 1 [ZMOD M] ∨ v 0 ≡ -1 [ZMOD M]}.indicator
    (fun v => w143567 (v ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ))) with hF
  have h1 : w929141 M σ = ∑' v, F v :=
    tsum_subtype {v : Fin 2 → ℤ | v 0 ≡ 1 [ZMOD M] ∨ v 0 ≡ -1 [ZMOD M]}
      (fun v => w143567 (v ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ)))
  have hu0 : w087003 σ ≠ 0 := by
    intro hu
    have h0 := congrFun hu 0
    have h1 := congrFun hu 1
    simp only [w087003, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.zero_apply, neg_eq_zero] at h0 h1
    have := w665559 σ
    rw [h0, h1] at this
    simp at this
  have hinj : Function.Injective fun t : ℤ => t • w087003 σ := smul_left_injective ℤ hu0
  have hsupp : Function.support F ⊆ Set.range fun t : ℤ => t • w087003 σ := by
    intro v w573381
    rw [Function.mem_support, hF, Set.indicator_apply] at w573381
    split_ifs at w573381 with hmem
    · have h0 : (v ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ)) 0 = 0 := by
        by_contra h0
        exact w573381 (by simp [w143567, h0])
      exact ⟨_, (w654658 σ v h0).symm⟩
    · exact absurd rfl w573381
  have h2 : ∑' v, F v = ∑' t : ℤ, F (t • w087003 σ) := (hinj.tsum_eq hsupp).symm
  set k : ℤ → ℝ := fun t => ((t : ℝ) ^ 4)⁻¹ with hk
  have w099518 : Summable k := w912377.summable
  set w456038 : ℤ → ℝ := fun t => if t = 1 then 0 else k t with w578897
  set w475049 : ℤ → ℝ := fun t => if t = -1 then 0 else w456038 t with w053627
  have w102824 : Summable w456038 := w099518.of_nonneg_of_le (fun t => by simp only [w578897, hk]; split_ifs <;> positivity)
    (fun t => by simp only [w578897, hk]; split_ifs <;> first | positivity | exact le_rfl)
  have w286928 : Summable w475049 := w102824.of_nonneg_of_le
    (fun t => by simp only [w053627, w578897, hk]; split_ifs <;> positivity)
    (fun t => by simp only [w053627, w578897, hk]; split_ifs <;> first | positivity | exact le_rfl)
  have w220495 : ∀ t : ℤ, F (t • w087003 σ) ≤ w475049 t := by
    intro t
    rw [hF, Set.indicator_apply]
    split_ifs with hmem
    · rw [w172680, w418665]
      simp only [Set.mem_ofPred_eq, Pi.smul_apply, w087003, Matrix.cons_val_zero,
        smul_eq_mul] at hmem
      simp only [w053627, w578897, hk]
      split_ifs with w038255 w342257
      · subst w038255
        rw [neg_one_mul, neg_neg] at hmem
        exact absurd hmem h
      · subst w342257
        rw [one_mul, w746233] at hmem
        exact absurd hmem h
      · exact le_rfl
    · simp only [w053627, w578897, hk]
      split_ifs <;> positivity
  have hFs : Summable fun t : ℤ => F (t • w087003 σ) := w286928.of_nonneg_of_le
    (fun t => Set.indicator_nonneg (fun _ _ => w126477 _) _) w220495
  have hle : w929141 M σ ≤ ∑' t, w475049 t := by
    rw [h1, h2]
    exact hFs.tsum_le_tsum w220495 w286928
  have e1 := w099518.tsum_eq_add_tsum_ite 1
  have e2 := w102824.tsum_eq_add_tsum_ite (-1)
  have w060164 : k 1 = 1 := by simp [hk]
  have w811520 : w456038 (-1) = 1 := by norm_num [w578897, hk]
  have w152754 : (fun n => if n = (1 : ℤ) then 0 else k n) = w456038 := rfl
  have w963927 : (fun n => if n = (-1 : ℤ) then 0 else w456038 n) = w475049 := rfl
  rw [w152754] at e1
  rw [w963927] at e2
  rw [w912377.tsum_eq, w060164] at e1
  rw [w811520] at e2
  have hpi : π ^ 4 < 3.15 ^ 4 := pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le (by norm_num)
  norm_num at hpi
  linarith

theorem w480300 (M : ℕ) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 M ∨ -γ ∈ Gamma1 M) {v : Fin 2 → ℤ}
    (w573381 : v 0 ≡ 1 [ZMOD M] ∨ v 0 ≡ -1 [ZMOD M]) :
    (v ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) 0 ≡ 1 [ZMOD M] ∨
      (v ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) 0 ≡ -1 [ZMOD M] := by
  rw [w732507] at w573381 ⊢
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  push_cast
  rcases hγ with hγ | hγ
  · rw [Gamma1_mem] at hγ
    rw [hγ.1, hγ.2.2]
    simpa using w573381
  · rw [Gamma1_mem] at hγ
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg] at hγ
    have h0 : (γ 0 0 : ZMod M) = -1 := by linear_combination -hγ.1
    have h1 : (γ 1 0 : ZMod M) = 0 := by linear_combination -hγ.2.2
    rw [h0, h1]
    rcases w573381 with w573381 | w573381 <;> simp [w573381]

theorem w725247 {M : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 M ∨ -γ ∈ Gamma1 M) :
    γ⁻¹ ∈ Gamma1 M ∨ -γ⁻¹ ∈ Gamma1 M :=
  hγ.imp (Subgroup.inv_mem _) fun h => by
    rw [neg_inv]
    exact Subgroup.inv_mem _ h

def w986364 (M : ℕ) (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma1 M ∨ -γ ∈ Gamma1 M) :
    w582073 M ≃ w582073 M where
  toFun v := ⟨v.1 ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ), w480300 M hγ v.2⟩
  invFun v := ⟨v.1 ᵥ* ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ), w480300 M (w725247 hγ) v.2⟩
  left_inv v := Subtype.ext <| by
    simp only [Matrix.vecMul_vecMul]
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one,
      Matrix.vecMul_one]
  right_inv v := Subtype.ext <| by
    simp only [Matrix.vecMul_vecMul]
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
      Matrix.vecMul_one]

end w383321

open w383321 in
theorem w299822 : w383321 := by
  intro M hM γ
  constructor
  · intro hγ
    have key : ∀ σ : SL(2, ℤ), w929141 M (γ * σ) = w929141 M σ := fun σ => by
      have h1 := w964397 M (γ * σ)
      rw [SlashAction.slash_mul, hγ] at h1
      exact_mod_cast tendsto_nhds_unique h1 (w964397 M σ)
    have w908846 : ∀ d : ℤ,
        γ 1 0 * d + γ 1 1 ≡ 1 [ZMOD M] ∨ γ 1 0 * d + γ 1 1 ≡ -1 [ZMOD M] := by
      intro d
      let σ : SL(2, ℤ) := ⟨!![d, -1; 1, 0], by simp [Matrix.det_fin_two]⟩
      have hσ : σ 1 0 = 1 := by simp [σ]
      have h2 : 2 ≤ w929141 M σ := w457238 M σ (Or.inl (by rw [hσ]))
      have w873704 : (γ * σ) 1 0 = γ 1 0 * d + γ 1 1 := by
        rw [Matrix.SpecialLinearGroup.coe_mul]
        simp [σ, Matrix.mul_apply, Fin.sum_univ_two]
      by_contra w713276
      rw [← w873704] at w713276
      have := w742148 M (γ * σ) w713276
      rw [key] at this
      linarith
    have hA := w908846 0
    have hB := w908846 1
    have hC := w908846 2
    rw [w732507] at hA hB hC
    push_cast at hA hB hC
    simp only [mul_zero, zero_add, mul_one] at hA hB
    have w557112 := congrArg (Int.cast : ℤ → ZMod M) (w665559 γ)
    push_cast at w557112
    have h2 : (2 : ZMod M) ≠ 0 := by
      have : ((2 : ℕ) : ZMod M) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro h
        have := Nat.le_of_dvd (by norm_num) h
        omega
      exact_mod_cast this
    have h4 : (4 : ZMod M) ≠ 0 := by
      have : ((4 : ℕ) : ZMod M) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro h
        have := Nat.le_of_dvd (by norm_num) h
        omega
      exact_mod_cast this
    rw [Gamma1_mem, Gamma1_mem]
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg]
    rcases hA with hA | hA <;> rcases hB with hB | hB <;> rcases hC with hC | hC
    all_goals first
      | exact (h2 (by linear_combination hC - 2 * hB + hA)).elim
      | exact (h2 (by linear_combination -(hC - 2 * hB + hA))).elim
      | exact (h4 (by linear_combination hC - 2 * hB + hA)).elim
      | exact (h4 (by linear_combination -(hC - 2 * hB + hA))).elim
      | skip
    all_goals
      have hc : (γ 1 0 : ZMod M) = 0 := by linear_combination hB - hA
    · exact Or.inl ⟨by linear_combination w557112 - (γ 0 0 : ZMod M) * hA + (γ 0 1 : ZMod M) * hc,
        hA, hc⟩
    · exact Or.inr ⟨by linear_combination w557112 - (γ 0 0 : ZMod M) * hA + (γ 0 1 : ZMod M) * hc,
        by linear_combination -hA, by linear_combination -hc⟩
  · intro hγ
    funext τ
    rw [w157208, w202921]
    exact (w986364 M γ hγ).tsum_eq (fun v => EisensteinSeries.eisSummand 4 v.1 τ)

end w387988
