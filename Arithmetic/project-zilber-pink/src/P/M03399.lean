import Mathlib
import P.M33870
import P.M96595
import P.M46765

namespace v648205

namespace w507089

open NumberField NumberField.InfinitePlace

noncomputable section

open Polynomial in
theorem w095519 {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] {Q : ℕ} (hQ : Q.Prime) :
    ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (_ : Algebra K L')
      (_ : IsScalarTower K L L') (_ : IsGalois K L') (ζ : 𝓞 L'), IsPrimitiveRoot ζ Q ∧
      (∀ g : Gal(L'/K), (∀ x : L, g (algebraMap L L' x) = algebraMap L L' x) → g • ζ = ζ →
        g = 1) ∧
      ∀ p : Ideal (𝓞 K), p.IsMaximal → (Q : 𝓞 K) ∉ p → ¬ w988379 K L p →
        ¬ w988379 K L' p := by
  classical
  have w307765 : Q ≠ 0 := hQ.ne_zero
  have w332728 : 0 < Q := hQ.pos
  have : Fact Q.Prime := ⟨hQ⟩
  have : NeZero Q := ⟨w307765⟩
  obtain ⟨f, w457979, w552098⟩ := IsGalois.is_separable_splitting_field K L
  have w029106 : f ≠ 0 := w457979.ne_zero
  have w767044 : (cyclotomic Q K) ≠ 0 := cyclotomic_ne_zero Q K
  let L' := SplittingField ((cyclotomic Q K).map (algebraMap K L))
  have : FiniteDimensional K L' := Module.Finite.trans L L'
  have : NumberField L' := NumberField.of_module_finite L L'
  have : IsSplittingField K L' (f * cyclotomic Q K) :=
    IsSplittingField.mul (F := K) (K := L) (L := L') f (cyclotomic Q K) w029106 w767044
  have : Normal K L' := Normal.of_isSplittingField (f * cyclotomic Q K)
  have w900837 : IsGalois K L' := { to_normal := inferInstance }
  have : NeZero (Q : L') := ⟨Nat.cast_ne_zero.mpr w307765⟩
  have w749051 : Splits (cyclotomic Q L') := by
    have := SplittingField.splits ((cyclotomic Q K).map (algebraMap K L))
    simpa only [map_cyclotomic] using this
  obtain ⟨μ, hμ0⟩ := w749051.exists_eval_eq_zero (degree_cyclotomic_pos Q L' w332728).ne'
  have hμ : IsPrimitiveRoot μ Q := (isRoot_cyclotomic_iff (R := L')).mp hμ0
  have w363334 : ∀ g : Gal(L'/K), (∀ x : L, g (algebraMap L L' x) = algebraMap L L' x) →
      g μ = μ → g = 1 := by
    intro g w977443 w304165
    let g' : L' →ₐ[L] L' := { g.toRingEquiv.toRingHom with commutes' := fun r => w977443 r }
    have hg' : g' = AlgHom.id L L' := by
      refine AlgHom.ext_of_adjoin_eq_top (SplittingField.adjoin_rootSet _) ?_
      intro x hx
      rw [mem_rootSet] at hx
      have hxr : (cyclotomic Q L').IsRoot x := by
        have h2 := hx.2
        simpa only [aeval_def, eval₂_eq_eval_map, map_cyclotomic, IsRoot.def] using h2
      have hxp : IsPrimitiveRoot x Q := (isRoot_cyclotomic_iff (R := L')).mp hxr
      obtain ⟨i, -, rfl⟩ := hμ.eq_pow_of_pow_eq_one hxp.pow_eq_one
      change g (μ ^ i) = μ ^ i
      rw [map_pow, w304165]
    ext x
    exact DFunLike.congr_fun hg' x
  refine ⟨L', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, w900837,
    hμ.toInteger, hμ.toInteger_isPrimitiveRoot, ?_, ?_⟩
  · intro g w977443 w816233
    exact w363334 g w977443 (congrArg Subtype.val w816233)
  · intro P w044968 hQP w749969 w092302
    obtain ⟨P', w892093, w268953, w713276⟩ := w092302
    apply w713276
    rw [Subgroup.eq_bot_iff_forall]
    intro g hg
    rw [Ideal.mem_inertia] at hg
    have : P'.IsMaximal := w892093
    have w867551 : (P'.under (𝓞 L)).under (𝓞 K) = P := by rw [Ideal.under_under]; exact w268953
    have : (P'.under (𝓞 L)).IsMaximal := Ideal.IsMaximal.under (𝓞 L) P'
    have hbot := w715210 w749969 (P'.under (𝓞 L)) w867551
    have hres : g.restrictNormal L ∈ (P'.under (𝓞 L)).inertia Gal(L/K) := by
      rw [Ideal.mem_inertia]
      intro y
      have hy : algebraMap (𝓞 L) (𝓞 L') (g.restrictNormal L • y) =
          g • algebraMap (𝓞 L) (𝓞 L') y := by
        apply Subtype.ext
        exact AlgEquiv.restrictNormal_commutes g L (y : L)
      change algebraMap (𝓞 L) (𝓞 L') _ ∈ P'
      rw [map_sub, hy]
      exact hg _
    rw [hbot, Subgroup.mem_bot] at hres
    have w977443 : ∀ x : L, g (algebraMap L L' x) = algebraMap L L' x := by
      intro x
      rw [← AlgEquiv.restrictNormal_commutes, hres]
      rfl
    apply w363334 g w977443
    set ζ : 𝓞 L' := hμ.toInteger with w629573
    have hζ : IsPrimitiveRoot ζ Q := hμ.toInteger_isPrimitiveRoot
    have w816233 : g • ζ - ζ ∈ P' := hg ζ
    suffices heq : g • ζ = ζ from congrArg Subtype.val heq
    by_contra hne'
    have w400042 : ζ ^ Q = 1 := hζ.pow_eq_one
    have w744308 : (g • ζ) ^ Q = 1 := by rw [← smul_pow', w400042, smul_one]
    have w313712 : ζ ^ (Q - 1) * ζ = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel hQ.one_lt.le, w400042]
    set ν : 𝓞 L' := ζ ^ (Q - 1) * g • ζ with w132548
    have w744605 : ν ^ Q = 1 := by
      rw [w132548, mul_pow, w744308, mul_one, ← pow_mul, mul_comm (Q - 1) Q, pow_mul, w400042, one_pow]
    have w563615 : ν ≠ 1 := by
      intro h1
      apply hne'
      calc g • ζ = (ζ ^ (Q - 1) * ζ) * g • ζ := by rw [w313712, one_mul]
        _ = ζ * ν := by rw [w132548]; ring
        _ = ζ := by rw [h1, mul_one]
    have hν : IsPrimitiveRoot ν Q := by
      rw [IsPrimitiveRoot.iff_orderOf]
      rcases hQ.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one w744605) with h | h
      · exact absurd (orderOf_eq_one_iff.mp h) w563615
      · exact h
    have w695499 : 1 - ν ∈ P' := by
      have : (1 : 𝓞 L') - ν = -(ζ ^ (Q - 1)) * (g • ζ - ζ) := by
        rw [w132548]
        linear_combination (-1 : 𝓞 L') * w313712
      rw [this]
      exact P'.mul_mem_left _ w816233
    have w728137 : (Q : 𝓞 L') = ∏ a ∈ primitiveRoots Q (𝓞 L'), (1 - a) := by
      rw [← eval_one_cyclotomic_prime (R := 𝓞 L') (p := Q),
        cyclotomic_eq_prod_X_sub_primitiveRoots hζ, eval_prod]
      simp
    have w877342 : (Q : 𝓞 L') ∈ P' := by
      rw [w728137]
      exact Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ ((mem_primitiveRoots w332728).2 hν)) w695499
    apply hQP
    rw [← w268953]
    change algebraMap (𝓞 K) (𝓞 L') (Q : 𝓞 K) ∈ P'
    rw [map_natCast]
    exact w877342

end

end w507089

end v648205
