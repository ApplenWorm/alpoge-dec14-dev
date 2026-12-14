module
public import P.M33339
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic

@[expose] public section

namespace w439130.v262029.v131027

open UpperHalfPlane Matrix CongruenceSubgroup EisensteinSeries ModularForm Filter Complex
open scoped MatrixGroups Manifold

namespace w717208

variable {N : ℕ}

def w487579 (N : ℕ) (a : Fin 2 → ZMod N) : Set (Fin 2 → ℤ) :=
  {v | (↑) ∘ v = a}

def w136121 (a : Fin 2 → ZMod N) (M : Matrix (Fin 2) (Fin 2) ℤ) : Fin 2 → ZMod N :=
  a ᵥ* M.map (Int.castRingHom (ZMod N))

lemma w834143 {a : Fin 2 → ZMod N} {v : Fin 2 → ℤ} (w573381 : v ∈ w487579 N a)
    (M : Matrix (Fin 2) (Fin 2) ℤ) : v ᵥ* M ∈ w487579 N (w136121 a M) := by
  change (↑) ∘ (v ᵥ* M) = a ᵥ* M.map (Int.castRingHom (ZMod N))
  ext i
  have hv' : (fun j => ((v j : ℤ) : ZMod N)) = a := w573381
  have := (Int.castRingHom (ZMod N)).map_vecMul M v i
  rw [← hv']
  simpa [Function.comp_def] using this

lemma w548283 (a : Fin 2 → ZMod N) (M M' : Matrix (Fin 2) (Fin 2) ℤ) :
    w136121 (w136121 a M) M' = w136121 a (M * M') := by
  simp only [w136121, vecMul_vecMul, Matrix.map_mul]

lemma w516735 (a : Fin 2 → ZMod N) : w136121 a 1 = a := by
  simp [w136121]

lemma w727892 (a : Fin 2 → ZMod N) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ(N)) :
    w136121 a γ = a := by
  rw [Gamma_mem] at hγ
  obtain ⟨w783849, w254759, w754179, w206190⟩ := hγ
  have h : (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod N)) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [w783849, w254759, w754179, w206190]
  rw [w136121, h, vecMul_one]

lemma w766568 (γ : SL(2, ℤ)) :
    (γ : Matrix (Fin 2) (Fin 2) ℤ) * ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
  simp [Matrix.mul_adjugate]

lemma w026613 (γ : SL(2, ℤ)) :
    ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * (γ : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
  simp [Matrix.adjugate_mul]

def w049993 (a : Fin 2 → ZMod N) (γ : SL(2, ℤ)) :
    w487579 N a ≃ w487579 N (w136121 a γ) where
  toFun v := ⟨v.1 ᵥ* γ, w834143 v.2 γ⟩
  invFun v := ⟨v.1 ᵥ* ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ), by
      have := w834143 v.2 ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)
      rwa [w548283, w766568, w516735] at this⟩
  left_inv v := by
    apply Subtype.ext
    change (v.1 ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) ᵥ* ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = v.1
    rw [vecMul_vecMul, w766568, vecMul_one]
  right_inv v := by
    apply Subtype.ext
    change (v.1 ᵥ* ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ) = v.1
    rw [vecMul_vecMul, w026613, vecMul_one]

lemma w398344 (a : Fin 2 → ZMod N) (γ : SL(2, ℤ)) (v : w487579 N a) :
    (w049993 a γ v : Fin 2 → ℤ) = v.1 ᵥ* γ := rfl

noncomputable def w051881 (a : Fin 2 → ZMod N) (k : ℤ) (z : ℍ) : ℂ :=
  ∑' x : w487579 N a, eisSummand k x z

lemma w332198 (a : Fin 2 → ZMod N) (k : ℤ) (γ : SL(2, ℤ)) :
    w051881 a k ∣[k] γ = w051881 (w136121 a γ) k := by
  ext1 z
  simp_rw [SL_slash_apply, _root_.zpow_neg,
    mul_inv_eq_iff_eq_mul₀ (zpow_ne_zero _ <| denom_ne_zero _ z),
    w051881, eisSummand_SL2_apply, tsum_mul_left, mul_comm (_ ^ k)]
  congr 1
  rw [← (w049993 a γ).tsum_eq (eisSummand k · z)]
  simp only [w398344]

noncomputable def w959093 (a : Fin 2 → ZMod N) (k : ℤ) : SlashInvariantForm (Gamma N) k where
  toFun := w051881 a k
  slash_action_eq' A hA := by
    obtain ⟨A, (hA : A ∈ Γ(N)), rfl⟩ := hA
    simp [SpecialLinearGroup.mapGL, ← SL_slash, w332198, w727892 a hA]

lemma w254916 (a : Fin 2 → ZMod N) (k : ℤ) (z : ℍ) :
    w959093 a k z = w051881 a k z := rfl

lemma w829622 {k : ℤ} (hk : 3 ≤ k) (a : Fin 2 → ZMod N) :
    TendstoLocallyUniformly (fun (s : Finset (w487579 N a)) ↦ (∑ x ∈ s, eisSummand k x ·))
      (w051881 a k ·) Filter.atTop := by
  have hk' : (2 : ℝ) < k := by norm_cast
  have w905628 : Summable fun x : w487579 N a ↦ ‖x.val‖ ^ (-k) :=
    mod_cast (summable_one_div_norm_rpow hk').subtype (· ∈ w487579 N a)
  simp only [tendstoLocallyUniformly_iff_forall_isCompact, w051881]
  intro K hK
  obtain ⟨A, B, hB, w882938⟩ := subset_verticalStrip_of_isCompact hK
  refine (tendstoUniformlyOn_tsum (hu := w905628.mul_left <| r ⟨⟨A, B⟩, hB⟩ ^ (-k : ℝ))
    (fun p z hz ↦ ?_)).mono w882938
  simpa only [eisSummand, one_div, ← _root_.zpow_neg, norm_zpow, ← Real.rpow_intCast,
    Int.cast_neg] using summand_bound_of_mem_verticalStrip (by positivity) p hB hz

lemma w477447 {k : ℤ} (hk : 3 ≤ k) (a : Fin 2 → ZMod N) :
    TendstoLocallyUniformlyOn (fun (s : Finset (w487579 N a)) ↦
      ↑ₕ(fun (z : ℍ) ↦ ∑ x ∈ s, eisSummand k x z)) (↑ₕ(w959093 a k))
          Filter.atTop {z : ℂ | 0 < z.im} := by
  rw [← upperHalfPlaneSet, ← UpperHalfPlane.range_coe, ← Set.image_univ]
  apply TendstoLocallyUniformlyOn.comp (s := ⊤) _ _ _ (OpenPartialHomeomorph.continuousOn_symm _)
  · simp only [Set.top_eq_univ, tendstoLocallyUniformlyOn_univ]
    exact w829622 hk a
  · simp only [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target, Set.top_eq_univ,
      Set.mapsTo_range_iff, Set.mem_univ, forall_const]

theorem w794875 {k : ℤ} (hk : 3 ≤ k) (a : Fin 2 → ZMod N) :
    MDiff (w959093 a k) := by
  intro τ
  suffices DifferentiableAt ℂ (↑ₕw959093 a k) τ.1 by
    convert!
      MDifferentiableAt.comp τ (DifferentiableAt.mdifferentiableAt this) τ.mdifferentiable_coe
    exact funext fun z ↦ (comp_ofComplex (w959093 a k) z).symm
  refine DifferentiableOn.differentiableAt ?_ (isOpen_upperHalfPlaneSet.mem_nhds τ.2)
  exact (w477447 hk a).differentiableOn
    (Eventually.of_forall fun s ↦ DifferentiableOn.fun_sum
    fun _ _ ↦ eisSummand_extension_differentiableOn _ _) isOpen_upperHalfPlaneSet

lemma w669978 (a : Fin 2 → ZMod N) {k : ℤ} (hk : 3 ≤ k) (z : ℍ) :
    ‖w051881 a k z‖ ≤ ∑' (x : Fin 2 → ℤ), ‖eisSummand k x z‖ :=
  le_trans (norm_tsum_le_tsum_norm ((summable_norm_eisSummand hk z).subtype _))
    (Summable.tsum_subtype_le (fun (x : Fin 2 → ℤ) ↦ ‖(eisSummand k x z)‖) _ (fun _ ↦ norm_nonneg _)
      (summable_norm_eisSummand hk z))

theorem w230698 [NeZero N] (a : Fin 2 → ZMod N) {k : ℤ}
    (hk : 3 ≤ k) (A : SL(2, ℤ)) : IsBoundedAtImInfty (w959093 a k ∣[k] A) := by
  simp_rw [UpperHalfPlane.isBoundedAtImInfty_iff, w959093] at *
  refine ⟨∑'(x : Fin 2 → ℤ), r ⟨⟨N, 2⟩, Nat.ofNat_pos⟩ ^ (-k) * ‖x‖ ^ (-k), 2, ?_⟩
  intro z hz
  obtain ⟨n, hn⟩ := (ModularGroup_T_zpow_mem_verticalStrip z (NeZero.pos N))
  rw [SlashInvariantForm.coe_mk, w332198, ← w254916,
    ← SlashInvariantForm.T_zpow_width_invariant N k n (w959093 (w136121 a A) k) z]
  apply le_trans (w669978 (w136121 a A) hk _)
  have hk' : (2 : ℝ) < k := by norm_cast
  apply (summable_norm_eisSummand hk _).tsum_le_tsum _
  · exact_mod_cast (summable_one_div_norm_rpow hk').mul_left <| r ⟨⟨N, 2⟩, Nat.ofNat_pos⟩ ^ (-k)
  · intro x
    simp_rw [eisSummand, norm_zpow]
    exact_mod_cast
      summand_bound_of_mem_verticalStrip (lt_trans two_pos hk').le x two_pos
      (verticalStrip_anti_right N hz hn)

noncomputable def w255638 [NeZero N] {k : ℤ} (hk : 3 ≤ k) (a : Fin 2 → ZMod N) :
    ModularForm Γ(N) k where
  toFun := w959093 a k
  slash_action_eq' := (w959093 a k).slash_action_eq'
  holo' := w794875 hk a
  bdd_at_cusps' {c} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    exact fun γ _ ↦ w230698 a hk γ

end w717208

open w717208 in
theorem w357203 : w717208 := by
  intro p k _ hk a
  have hk' : (3 : ℤ) ≤ k := by exact_mod_cast hk
  have hc : (2 * (Real.pi : ℂ) * Complex.I) ^ k ≠ 0 := by
    apply pow_ne_zero
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  refine ⟨((2 * (Real.pi : ℂ) * Complex.I) ^ k)⁻¹ • w255638 hk' a, fun τ => ?_⟩
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  change ∑' x : w487579 p a, eisSummand k x τ = _
  rw [tsum_subtype (w487579 p a) (fun v => eisSummand k v τ)]
  refine tsum_congr fun v => ?_
  by_cases w573381 : (fun i => (v i : ZMod p)) = a
  · simp [Set.indicator_of_mem (show v ∈ w487579 p a from w573381), w573381]
  · simp [Set.indicator_of_notMem (show v ∉ w487579 p a from w573381), w573381]

end w439130.v262029.v131027
