import Mathlib
import P.M35656

set_option autoImplicit false

namespace w581521.w260135
open LieModule LieAlgebra Module LieAlgebra.IsKilling
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra


theorem w074464 {K L M : Type} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] [FiniteDimensional K M]
    {h e f : L} (t : IsSl2Triple h e f) {μ : K} {v : M} (w573381 : v ≠ 0) (hμ : ⁅h, v⁆ = μ • v) :
    ∃ z : ℤ, μ = z := by
  set φ : ℕ → M := fun k => (toEnd K L M e ^ k) v with hφ
  have w974735 : ∀ k : ℕ, ⁅h, φ k⁆ = (μ + 2 * k) • φ k := by
    intro k
    induction k with
    | zero => simpa [hφ] using hμ
    | succ k ih =>
      have e1 : φ (k + 1) = ⁅e, φ k⁆ := by
        simp only [hφ, pow_succ', Module.End.mul_apply, LieModule.toEnd_apply_apply]
      rw [e1, leibniz_lie h e, t.lie_h_e_smul K, ih, smul_lie, lie_smul, ← add_smul]
      congr 1; push_cast; ring
  have hfin : ∃ k, φ k = 0 := by
    by_contra! contra
    have hs : (Set.range fun (n : ℕ) ↦ μ + 2 * (n : K)).Infinite := by
      rw [Set.infinite_range_iff (fun n m hnm ↦ by simpa using hnm)]; infer_instance
    exact hs ((toEnd K L M h).eigenvectors_linearIndependent
      {μ + 2 * (n : K) | n : ℕ}
      (fun ⟨s, hs⟩ ↦ φ (Classical.choose hs))
      (fun ⟨r, hr⟩ ↦ by simp [w974735, Classical.choose_spec hr, contra,
        Module.End.hasEigenvector_iff])).finite
  obtain ⟨n, hn₁, hn₂⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := fun k => φ k = 0)
    (by simpa [hφ] using w573381) hfin
  have P : t.HasPrimitiveVectorWith (φ n) (μ + 2 * n) :=
    { ne_zero := hn₁
      lie_h := w974735 n
      lie_e := by
        have e1 : φ (n + 1) = ⁅e, φ n⁆ := by
          simp only [hφ, pow_succ', Module.End.mul_apply, LieModule.toEnd_apply_apply]
        rw [← e1]; exact hn₂ }
  obtain ⟨N, hN⟩ := P.exists_nat
  exact ⟨(N : ℤ) - 2 * n, by push_cast; linear_combination hN⟩

theorem w540764 {K L M : Type} [Field K] [IsAlgClosed K] [CharZero K] [LieRing L]
    [LieAlgebra K L] [FiniteDimensional K L] [AddCommGroup M] [Module K M] [LieRingModule L M]
    [LieModule K L M] [FiniteDimensional K M] (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
    {h e f : L} (t : IsSl2Triple h e f) (hH : h ∈ H) (he : toEnd K L M e ≠ 0) :
    ∃ N : ℕ, 0 < N ∧ traceForm K L M h h = N := by
  have : LieRing.IsNilpotent H := LieSubalgebra.IsCartanSubalgebra.nilpotent
  set h' : H := ⟨h, hH⟩ with hh'
  have hint : ∀ χ : Weight K H M, ∃ n : ℕ, χ h' * χ h' = n := by
    intro χ
    obtain ⟨v, w961853, w573381⟩ := exists_forall_lie_eq_smul K H M χ
    have hv' : ⁅h, v⁆ = χ h' • v := w573381 h'
    obtain ⟨z, hz⟩ := w074464 t w961853 hv'
    refine ⟨z.natAbs ^ 2, ?_⟩
    have w808970 : ((z.natAbs ^ 2 : ℕ) : ℤ) = z * z := by
      push_cast; rw [sq_abs, sq]
    rw [hz, ← Int.cast_mul, ← w808970, Int.cast_natCast]
  choose n hn using hint
  have w592256 : traceForm K L M h h = traceForm K H M h' h' := rfl
  have hsum : traceForm K L M h h = ((∑ χ : Weight K H M, finrank K (genWeightSpace M χ) * n χ : ℕ) : K) := by
    rw [w592256, traceForm_eq_sum_finrank_nsmul_mul]
    push_cast
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [nsmul_eq_mul, hn χ]
  refine ⟨_, ?_, hsum⟩
  by_contra hN
  have w595136 : (∑ χ : Weight K H M, finrank K (genWeightSpace M χ) * n χ) = 0 := by omega
  have hz : ∀ χ : Weight K H M, χ h' = 0 := by
    intro χ
    have h1 := (Finset.sum_eq_zero_iff.mp w595136) χ (Finset.mem_univ _)
    have : Nontrivial (genWeightSpace M χ) :=
      (LieSubmodule.nontrivial_iff_ne_bot K H M).mpr χ.genWeightSpace_ne_bot
    have hpos : 0 < finrank K (genWeightSpace M χ) := Module.finrank_pos
    have w143865 : n χ = 0 := by
      rcases Nat.mul_eq_zero.mp h1 with h2 | h2
      · omega
      · exact h2
    have := hn χ
    rw [w143865, Nat.cast_zero, mul_self_eq_zero] at this
    exact this
  have hX : IsNilpotent (toEnd K L M h) := by
    refine Module.End.isNilpotent_iff_of_finite.mpr fun m ↦ ?_
    have hm : m ∈ ⨆ χ : LieModule.Weight K H M, genWeightSpace M χ := by
      simp [iSup_genWeightSpace_eq_top' K H M]
    induction hm using LieSubmodule.iSup_induction' with
    | zero => exact ⟨0, map_zero _⟩
    | mem χ₂ m₂ hm₂ =>
      obtain ⟨k, hk⟩ := (mem_genWeightSpace M (χ₂ : H → K) m₂).mp hm₂ h'
      refine ⟨k, ?_⟩
      rw [hz χ₂, zero_smul, sub_zero] at hk
      exact hk
    | add m₁ m₂ hm₁ hm₂ w155329 w508750 =>
      obtain ⟨n₁, hn₁⟩ := w155329
      obtain ⟨n₂, hn₂⟩ := w508750
      refine ⟨max n₁ n₂, ?_⟩
      rw [map_add, Module.End.pow_map_zero_of_le le_sup_left hn₁,
        Module.End.pow_map_zero_of_le le_sup_right hn₂, add_zero]
  obtain ⟨k, hk⟩ := LieAlgebra.ad_nilpotent_of_nilpotent (R := K) hX
  have w751357 : ⁅toEnd K L M h, toEnd K L M e⁆ = (2 : K) • toEnd K L M e := by
    rw [← LieHom.map_lie, t.lie_h_e_smul K, map_smul]
  have w462571 : ∀ j : ℕ, (LieAlgebra.ad K (Module.End K M) (toEnd K L M h) ^ j) (toEnd K L M e)
      = (2 : K) ^ j • toEnd K L M e := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, LieAlgebra.ad_apply, w751357, smul_smul,
        pow_succ]
  have := w462571 k
  rw [hk, LinearMap.zero_apply, eq_comm, smul_eq_zero] at this
  rcases this with h2 | h2
  · exact (pow_ne_zero k (two_ne_zero : (2 : K) ≠ 0)) h2
  · exact he h2

theorem w106273 {K 𝔤 M : Type} [Field K] [IsAlgClosed K] [CharZero K] [LieRing 𝔤]
    [LieAlgebra K 𝔤] [FiniteDimensional K 𝔤] [LieAlgebra.IsKilling K 𝔤] [AddCommGroup M]
    [Module K M] [LieRingModule 𝔤 M] [LieModule K 𝔤 M] [FiniteDimensional K M]
    (hM : ∀ x : 𝔤, toEnd K 𝔤 M x = 0 → x = 0) (s : Module.End K 𝔤)
    (hs : ∀ x y, traceForm K 𝔤 M x y = killingForm K 𝔤 (s x) y) :
    ∃ q : ℚ, 0 < q ∧ LinearMap.det s = q := by
  have hnd := LieAlgebra.IsKilling.killingForm_nondegenerate K 𝔤
  have hc : ∀ x y : 𝔤, s ⁅x, y⁆ = ⁅s x, y⁆ := by
    intro x y
    have : ∀ z, killingForm K 𝔤 (s ⁅x, y⁆ - ⁅s x, y⁆) z = 0 := by
      intro z
      rw [map_sub, LinearMap.sub_apply, ← hs, traceForm_apply_lie_apply, hs,
        traceForm_apply_lie_apply K 𝔤 𝔤 (s x) y z, sub_self]
    exact sub_eq_zero.mp (hnd.1 _ this)
  have hc' : ∀ x y : 𝔤, s ⁅x, y⁆ = ⁅x, s y⁆ := by
    intro x y
    rw [← lie_skew x y, map_neg, hc, lie_skew]
  have hadj : ∀ x : 𝔤, toEnd K 𝔤 𝔤 x = 0 → x = 0 := by
    intro x hx
    refine hnd.1 _ fun z => ?_
    rw [traceForm_apply_apply, hx, LinearMap.zero_comp, map_zero]
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  obtain ⟨x0, hx0⟩ := LieAlgebra.exists_isCartanSubalgebra_engel K 𝔤
  set H := LieSubalgebra.engel K x0 with w736681
  have w432456 : ∀ α : Weight K H 𝔤, α.IsNonZero → ∃ c : ℚ, 0 < c ∧
      (∀ w ∈ rootSpace H α, s w = (c : K) • w) ∧ s (coroot α : 𝔤) = (c : K) • (coroot α : 𝔤) := by
    intro α hα
    obtain ⟨h, e, f, t, he, hf⟩ := exists_isSl2Triple_of_weight_isNonZero hα
    have w270960 : h = coroot α := t.h_eq_coroot hα he hf
    have w671154 : s e ∈ rootSpace H α := by
      rw [mem_genWeightSpace]
      intro x
      refine ⟨1, ?_⟩
      simp only [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
        LieModule.toEnd_apply_apply]
      rw [LieSubalgebra.coe_bracket_of_module, ← hc', ← LieSubalgebra.coe_bracket_of_module,
        lie_eq_smul_of_mem_rootSpace he x, map_smul, sub_self]
    have he0 : e ≠ 0 := t.e_ne_zero
    have hfr := finrank_rootSpace_eq_one α hα
    have w713276 : (⟨e, he⟩ : rootSpace H α) ≠ 0 := by
      intro h0; exact he0 (congrArg Subtype.val h0)
    have w313712 := (finrank_eq_one_iff_of_nonzero' (⟨e, he⟩ : rootSpace H α) w713276).mp hfr
    obtain ⟨c, hc1⟩ := w313712 ⟨s e, w671154⟩
    have w114966 : s e = c • e := by
      have := congrArg Subtype.val hc1; simpa using this.symm
    have w264725 : ∀ w ∈ rootSpace H α, s w = c • w := by
      intro w hw
      obtain ⟨d, hd⟩ := w313712 ⟨w, hw⟩
      have hw' : w = d • e := by
        have := congrArg Subtype.val hd; simpa using this.symm
      rw [hw', map_smul, w114966, smul_comm]
    have w800729 : s h = c • h := by rw [← t.lie_e_f, hc, w114966, smul_lie]
    have hH : h ∈ H := by rw [w270960]; exact (coroot α).2
    obtain ⟨w966260, hN1, w578897⟩ := w540764 (M := 𝔤) H t hH (fun h0 => he0 (hadj e h0))
    obtain ⟨N2, hN2, w053627⟩ := w540764 (M := M) H t hH (fun h0 => he0 (hM e h0))
    have key : c * (w966260 : K) = N2 := by
      rw [← w578897, ← w053627, hs, w800729, map_smul, LinearMap.smul_apply, smul_eq_mul]
    have w061437 : (w966260 : K) ≠ 0 := Nat.cast_ne_zero.mpr hN1.ne'
    have w173639 : c = (((N2 : ℚ) / w966260 : ℚ) : K) := by
      rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, eq_div_iff w061437, key]
    refine ⟨(N2 : ℚ) / w966260, by positivity, ?_, ?_⟩
    · intro w hw; rw [← w173639]; exact w264725 w hw
    · rw [← w173639, ← w270960]; exact w800729
  set P : Set 𝔤 := {v | ∃ q : ℚ, 0 < q ∧ s v = (q : K) • v} with hP
  have w477261 : ⊤ ≤ Submodule.span K P := by
    have htop := LieSubmodule.iSup_toSubmodule_eq_top.mpr (iSup_genWeightSpace_eq_top' K H 𝔤)
    rw [← htop, iSup_le_iff]
    intro χ w hw
    by_cases hχ : χ.IsZero
    · have w549795 : (χ : H → K) = 0 := hχ
      have hw0 : w ∈ rootSpace H (0 : H → K) := by rw [← w549795]; exact hw
      rw [rootSpace_zero_eq K 𝔤 H] at hw0
      have hwH : w ∈ H := hw0
      have hmem : (⟨w, hwH⟩ : H) ∈ Submodule.span K (Set.range (rootSystem H).coroot) := by
        rw [RootPairing.IsRootSystem.span_coroot_eq_top]; trivial
      have w815993 : ∀ y : H, y ∈ Submodule.span K (Set.range (rootSystem H).coroot) →
          (y : 𝔤) ∈ Submodule.span K P := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨α, rfl⟩ := hx
          have hα : α.1.IsNonZero := (Finset.mem_filter.mp α.2).2
          obtain ⟨c, hc0, -, w734129⟩ := w432456 α.1 hα
          exact Submodule.subset_span ⟨c, hc0, by rw [rootSystem_coroot_apply]; exact w734129⟩
        | zero => simp
        | add x y _ _ hx hy => simpa using Submodule.add_mem _ hx hy
        | smul a x _ hx => simpa using Submodule.smul_mem _ a hx
      exact w815993 _ hmem
    · obtain ⟨c, hc0, w264725, -⟩ := w432456 χ hχ
      exact Submodule.subset_span ⟨c, hc0, w264725 w hw⟩
  obtain ⟨b, w523364, w847326, w148642⟩ := exists_linearIndependent K P
  let B : Basis b K 𝔤 := Basis.mk w148642 (by rw [Subtype.range_coe, w847326]; exact w477261)
  have : Finite b := Module.Finite.finite_basis B
  classical
  have := Fintype.ofFinite b
  choose q w190203 hqs using fun i : b => w523364 i.2
  refine ⟨∏ i, q i, Finset.prod_pos fun i _ => w190203 i, ?_⟩
  rw [← LinearMap.det_toMatrix B]
  have hdiag : LinearMap.toMatrix B B s = Matrix.diagonal fun i => (q i : K) := by
    ext i j
    rw [LinearMap.toMatrix_apply, show s (B j) = (q j : K) • B j by
      rw [Basis.mk_apply]; exact hqs j, map_smul, B.repr_self]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hdiag, Matrix.det_diagonal, Rat.cast_prod]

open TensorProduct

theorem w412232 (F K L : Type) [Field F] [Field K] [Algebra F K] [LieRing L]
    [LieAlgebra F L] [FiniteDimensional F L] [LieAlgebra.IsKilling F L] :
    LieAlgebra.IsKilling K (K ⊗[F] L) := by
  have hB : (killingForm F L).Nondegenerate := LieAlgebra.IsKilling.killingForm_nondegenerate F L
  have hB' : ((killingForm F L).baseChange K).Nondegenerate := by
    classical
    let b := Module.finBasis F L
    let b' := Algebra.TensorProduct.basis K b
    rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b']
    rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b] at hB
    have hM : LinearMap.BilinForm.toMatrix b' ((killingForm F L).baseChange K) =
        (algebraMap F K).mapMatrix (LinearMap.BilinForm.toMatrix b (killingForm F L)) := by
      ext i j
      simp [LinearMap.BilinForm.toMatrix_apply, b', Algebra.TensorProduct.basis_apply,
        LinearMap.BilinForm.baseChange_tmul, Algebra.algebraMap_eq_smul_one]
    rw [hM, ← RingHom.map_det]
    exact (map_ne_zero (algebraMap F K)).mpr hB
  have e : killingForm K (K ⊗[F] L) = (killingForm F L).baseChange K :=
    LieModule.traceForm_baseChange (R := F) (A := K) (L := L) (M := L)
  refine ⟨?_⟩
  rw [eq_bot_iff]
  intro x hx
  rw [LieIdeal.mem_killingCompl] at hx
  rw [LieSubmodule.mem_bot]
  rw [LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot, ← e] at hB'
  have hx' : x ∈ LinearMap.ker (killingForm K (K ⊗[F] L)) := by
    rw [LinearMap.mem_ker]; refine LinearMap.ext fun y => ?_
    have h1 := hx y (LieSubmodule.mem_top y)
    rw [LinearMap.zero_apply]
    exact (LieModule.traceForm_comm (R := K) (L := K ⊗[F] L) (M := K ⊗[F] L) x y).trans h1
  rw [hB'] at hx'
  exact (Submodule.mem_bot K).mp hx'

noncomputable def w090145 {F K L : Type} [Field F] [Field K] [Algebra F K] [LieRing L]
    [LieAlgebra F L] (m : ℕ) (ρ : L →ₗ⁅F⁆ w427199 m F) : K ⊗[F] L →ₗ[K] w427199 m K :=
  LinearMap.liftBaseChange K
    (((Algebra.ofId F K).mapMatrix : w427199 m F →ₐ[F] w427199 m K).toLinearMap ∘ₗ (ρ : L →ₗ[F] w427199 m F))

theorem w531635 {F K L : Type} [Field F] [Field K] [Algebra F K] [LieRing L]
    [LieAlgebra F L] (m : ℕ) (ρ : L →ₗ⁅F⁆ w427199 m F) (a : K) (x : L) :
    w090145 m ρ (a ⊗ₜ x) = a • (ρ x).map (algebraMap F K) := by
  simp [w090145] <;> rfl

noncomputable def w879247 {F K L : Type} [Field F] [Field K] [Algebra F K] [LieRing L]
    [LieAlgebra F L] (m : ℕ) (ρ : L →ₗ⁅F⁆ w427199 m F) : K ⊗[F] L →ₗ⁅K⁆ w427199 m K :=
  { w090145 m ρ with
    map_lie' := by
      intro x y
      simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom]
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a u =>
        induction y using TensorProduct.induction_on with
        | zero => simp
        | tmul c v =>
          rw [LieAlgebra.ExtendScalars.bracket_tmul, w531635, w531635, w531635,
            LieHom.map_lie, Ring.lie_def, Ring.lie_def, Matrix.map_sub _ (map_sub (algebraMap F K)),
            Matrix.map_mul, Matrix.map_mul, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm c a,
            smul_sub]
        | add y₁ y₂ h₁ h₂ => rw [lie_add, map_add, map_add, lie_add, h₁, h₂]
      | add x₁ x₂ h₁ h₂ => rw [add_lie, map_add, map_add, add_lie, h₁, h₂] }

theorem w913122 {F K L : Type} [Field F] [Field K] [Algebra F K] [LieRing L]
    [LieAlgebra F L] (m : ℕ) (ρ : L →ₗ⁅F⁆ w427199 m F) (z : K ⊗[F] L) :
    w879247 m ρ z = w090145 m ρ z := rfl

theorem w142675 {F K L : Type} [Field F] [Field K] [Algebra F K] [LieRing L]
    [LieAlgebra F L] (m : ℕ) (ρ : L →ₗ⁅F⁆ w427199 m F) (z : K ⊗[F] L) :
    w090145 m ρ z = (matrixEquivTensor (Fin m) F K).symm
      (LinearMap.lTensor K (ρ : L →ₗ[F] w427199 m F) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a x => rw [w531635, LinearMap.lTensor_tmul, matrixEquivTensor_apply_symm]; rfl
  | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]

theorem w723236 {F K L : Type} [Field F] [Field K] [Algebra F K] [LieRing L]
    [LieAlgebra F L] (m : ℕ) (ρ : L →ₗ⁅F⁆ w427199 m F) (hρ : Function.Injective ρ) :
    Function.Injective (w090145 (K := K) m ρ) := by
  intro z₁ z₂ h
  rw [w142675, w142675] at h
  exact Module.Flat.lTensor_preserves_injective_linearMap _ hρ
    ((matrixEquivTensor (Fin m) F K).symm.injective h)

theorem w640182 : w834153 := by
  unfold w834153 w280016
  intro F _ _ 𝔤 _ _ _ hK m ρ hρ
  let B₁ : LinearMap.BilinForm F 𝔤 := LinearMap.mk₂ F (fun x y => (ρ x * ρ y).trace)
    (fun x₁ x₂ y => by simp [add_mul, Matrix.trace_add])
    (fun c x y => by simp [Matrix.trace_smul])
    (fun x y₁ y₂ => by simp [mul_add, Matrix.trace_add])
    (fun c x y => by simp [Matrix.trace_smul])
  let s := B₁.symmCompOfNondegenerate (killingForm F 𝔤)
    (LieAlgebra.IsKilling.killingForm_nondegenerate F 𝔤)
  have hsF : ∀ x y, (ρ x * ρ y).trace = killingForm F 𝔤 (s x) y := by
    intro x y
    rw [LinearMap.BilinForm.comp_symmCompOfNondegenerate_apply]; rfl
  refine ⟨s, ?_⟩
  let K := AlgebraicClosure F
  have w837817 : LieAlgebra.IsKilling K (K ⊗[F] 𝔤) := w412232 F K 𝔤
  let w865766 := w879247 (K := K) m ρ
  have w354601 : Function.Injective w865766 := w723236 (K := K) m ρ hρ
  let φ : K ⊗[F] 𝔤 →ₗ⁅K⁆ Module.End K (Fin m → K) :=
    (Matrix.toLinAlgEquiv' : w427199 m K ≃ₐ[K] Module.End K (Fin m → K)).toAlgHom.toLieHom.comp w865766
  letI : LieRingModule (K ⊗[F] 𝔤) (Fin m → K) := LieRingModule.compLieHom _ φ
  letI : LieModule K (K ⊗[F] 𝔤) (Fin m → K) := LieModule.compLieHom _ φ
  have hT : ∀ x, toEnd K (K ⊗[F] 𝔤) (Fin m → K) x = Matrix.toLin' (w865766 x) := fun x => rfl
  have w363334 : ∀ x, toEnd K (K ⊗[F] 𝔤) (Fin m → K) x = 0 → x = 0 := by
    intro x hx
    rw [hT] at hx
    have h0 : w865766 x = 0 := Matrix.toLin'.injective (by rw [hx, map_zero])
    exact w354601 (by rw [h0, map_zero])
  have w225853 : killingForm K (K ⊗[F] 𝔤) = (killingForm F 𝔤).baseChange K :=
    LieModule.traceForm_baseChange (R := F) (A := K) (L := 𝔤) (M := 𝔤)
  have w592256 : ∀ x y, traceForm K (K ⊗[F] 𝔤) (Fin m → K) x y = (w865766 x * w865766 y).trace := by
    intro x y
    rw [traceForm_apply_apply, hT, hT, ← Matrix.toLin'_mul, Matrix.trace_toLin'_eq]
  have htm : ∀ (a : K) (u : 𝔤), w865766 (a ⊗ₜ u) = a • (ρ u).map (algebraMap F K) :=
    fun a u => w531635 (K := K) m ρ a u
  have hs : ∀ x y, traceForm K (K ⊗[F] 𝔤) (Fin m → K) x y =
      killingForm K (K ⊗[F] 𝔤) (s.baseChange K x) y := by
    intro x y
    rw [w592256, w225853]
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x₁ x₂ h₁ h₂ =>
      rw [map_add, add_mul, Matrix.trace_add, h₁, h₂, map_add, map_add, LinearMap.add_apply]
    | tmul a u =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y₁ y₂ h₁ h₂ => rw [map_add, mul_add, Matrix.trace_add, h₁, h₂, map_add]
      | tmul b v =>
        rw [htm, htm, LinearMap.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul, ← hsF,
          smul_mul_smul_comm, ← Matrix.map_mul, Matrix.trace_smul, ← AddMonoidHom.map_trace,
          smul_eq_mul, Algebra.smul_def, mul_comm]
  obtain ⟨q, hq, w557112⟩ := w106273 w363334 (s.baseChange K) hs
  refine ⟨q, hq, ?_, hsF⟩
  apply (algebraMap F K).injective
  rw [← LinearMap.det_baseChange, w557112, map_ratCast]

end w581521.w260135
