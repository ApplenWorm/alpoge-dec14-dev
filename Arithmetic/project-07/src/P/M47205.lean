module
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.Fixed
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

@[expose] public section

namespace w387988

open Polynomial
open scoped IntermediateField

section Helpers

variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]

private theorem w167223 (s : Multiset ℝ) (h : ∀ x ∈ s, 0 ≤ x ∧ x ≤ 1) :
    s.prod ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons]
    have ha := h a (Multiset.mem_cons_self a s)
    have h0 : 0 ≤ s.prod := Multiset.prod_nonneg fun x hx => (h x (Multiset.mem_cons_of_mem hx)).1
    have h1 := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    nlinarith

omit [CompleteSpace K] in
private theorem w856380 {ζ : AlgebraicClosure K} {M : ℕ} (hM : 0 < M)
    (hζ : ζ ^ M = 1) : spectralNorm K (AlgebraicClosure K) ζ = 1 := by
  have h := isPowMul_spectralNorm (K := K) (L := AlgebraicClosure K) ζ hM
  rw [hζ, spectralNorm_one] at h
  exact (pow_eq_one_iff_of_nonneg (spectralNorm_nonneg ζ) hM.ne').mp h.symm

private theorem w127716 {M : ℕ} (hM : ‖(M : K)‖ = 1)
    {ζ r : AlgebraicClosure K} (hζ : ζ ^ M = 1) (hr : r ^ M = 1) (w713276 : r ≠ ζ) :
    spectralNorm K (AlgebraicClosure K) (ζ - r) = 1 := by
  classical
  have w646646 : 0 < M := Nat.pos_of_ne_zero (by rintro rfl; simp at hM)
  let P : (AlgebraicClosure K)[X] := X ^ M - 1
  have w022361 : P.Monic := monic_X_pow_sub_C 1 w646646.ne'
  have hmem : ∀ s, s ∈ P.roots ↔ s ^ M = 1 := by
    intro s
    simp [P, mem_roots w022361.ne_zero, sub_eq_zero]
  have w197245 := (IsAlgClosed.splits P).eval_root_derivative w022361 ((hmem ζ).2 hζ)
  have hr' : r ∈ P.roots.erase ζ := (Multiset.mem_erase_of_ne w713276).2 ((hmem r).2 hr)
  rw [← Multiset.cons_erase hr', Multiset.map_cons, Multiset.prod_cons] at w197245
  have hle : ∀ s : AlgebraicClosure K, s ^ M = 1 →
      spectralNorm K (AlgebraicClosure K) (ζ - s) ≤ 1 := by
    intro s hs
    have h := isNonarchimedean_spectralNorm (K := K) (L := AlgebraicClosure K) ζ (-s)
    rwa [← sub_eq_add_neg, spectralNorm_neg (Algebra.IsAlgebraic.isAlgebraic s),
      w856380 w646646 hζ, w856380 w646646 hs,
      max_self] at h
  have hN := congrArg (spectralMulAlgNorm K (AlgebraicClosure K)) w197245
  have hlhs : spectralMulAlgNorm K (AlgebraicClosure K) (eval ζ (derivative P)) = 1 := by
    have : eval ζ (derivative P) = algebraMap K (AlgebraicClosure K) (M : K) * ζ ^ (M - 1) := by
      simp [P, derivative_X_pow]
    rw [this, map_mul, map_pow, spectralMulAlgNorm_def, spectralMulAlgNorm_def, spectralNorm_extends,
      hM, w856380 w646646 hζ, one_pow, one_mul]
  rw [hlhs, map_mul, map_multiset_prod, Multiset.map_map] at hN
  have w728137 : (Multiset.map (spectralMulAlgNorm K (AlgebraicClosure K) ∘ fun a => ζ - a)
      ((P.roots.erase ζ).erase r)).prod ≤ 1 := by
    apply w167223
    intro x hx
    obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.1 hx
    have hs' : s ∈ P.roots := Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hs)
    exact ⟨apply_nonneg _ _, hle s ((hmem s).1 hs')⟩
  have h1 := hle r hr
  have h0 : 0 ≤ spectralNorm K (AlgebraicClosure K) (ζ - r) := spectralNorm_nonneg _
  rw [spectralMulAlgNorm_def] at hN
  nlinarith

private theorem w663764 {w273112 : K ≃+* K} (w660186 : ∀ x, ‖x‖ ≤ 1 → ‖w273112 x - x‖ < 1)
    {M : ℕ} (hM : ‖(M : K)‖ = 1) {ζ : AlgebraicClosure K} (hζ : ζ ^ M = 1) :
    (minpoly K ζ).eval₂ ((algebraMap K (AlgebraicClosure K)).comp (w273112 : K →+* K)) ζ = 0 := by
  classical
  have w646646 : 0 < M := Nat.pos_of_ne_zero (by rintro rfl; simp at hM)
  have hint : IsIntegral K ζ := Algebra.IsIntegral.isIntegral ζ
  have hfm : (minpoly K ζ).Monic := minpoly.monic hint
  set g := (minpoly K ζ).map (w273112 : K →+* K) with hg
  have hgm : g.Monic := hfm.map _
  rw [← eval₂_map, ← aeval_def]
  by_contra w713276
  have hζ1 := w856380 w646646 hζ
  have w639332 : ∀ i, ‖(minpoly K ζ).coeff i‖ ≤ 1 := (spectralValue_le_one_iff hfm).1 hζ1.le
  have hlt : spectralNorm K (AlgebraicClosure K) (aeval ζ g) < 1 := by
    have h0 : aeval ζ g = aeval ζ (g - minpoly K ζ) := by rw [map_sub, minpoly.aeval, sub_zero]
    rw [h0, aeval_eq_sum_range]
    obtain ⟨i, -, hle⟩ := (isNonarchimedean_spectralNorm (K := K) (L := AlgebraicClosure K)).finset_image_add_of_nonempty
      (g := fun i => (g - minpoly K ζ).coeff i • ζ ^ i) Finset.nonempty_range_add_one
    refine hle.trans_lt ?_
    rw [Algebra.smul_def, ← spectralMulAlgNorm_def, map_mul, map_pow, spectralMulAlgNorm_def,
      spectralMulAlgNorm_def, spectralNorm_extends, hζ1, one_pow, mul_one, coeff_sub, hg,
      coeff_map]
    exact w660186 _ (w639332 i)
  have hdvd : g ∣ X ^ M - 1 := by
    have h : minpoly K ζ ∣ X ^ M - 1 := minpoly.dvd K ζ (by simp [hζ])
    simpa [hg] using Polynomial.map_dvd (w273112 : K →+* K) h
  have hsplit : (g.map (algebraMap K (AlgebraicClosure K))).Splits := IsAlgClosed.splits _
  rw [hsplit.aeval_eq_prod_aroots_of_monic hgm] at hlt w713276
  have w313712 : spectralNorm K (AlgebraicClosure K) ((g.aroots (AlgebraicClosure K)).map
      (fun a => ζ - a)).prod = 1 := by
    rw [← spectralMulAlgNorm_def, map_multiset_prod, Multiset.map_map]
    apply Multiset.prod_eq_one
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
    have hr0 : aeval r g = 0 := (mem_aroots.1 hr).2
    have hrM : r ^ M = 1 := by
      obtain ⟨h, hh⟩ := hdvd
      have := congrArg (aeval r) hh
      simp only [map_sub, map_pow, aeval_X, map_one, map_mul, hr0, zero_mul] at this
      exact sub_eq_zero.1 this
    have w421475 : r ≠ ζ := by
      rintro rfl
      exact w713276 (Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨r, hr, sub_self r⟩))
    exact w127716 hM hζ hrM w421475
  linarith

omit [CompleteSpace K] [IsUltrametricDist K] in
private theorem w582557 {R : Subfield K} {y : AlgebraicClosure K}
    (hy : y ∈ Algebra.adjoin R {ζ : AlgebraicClosure K | ∃ m : ℕ, ‖(m : K)‖ = 1 ∧ ζ ^ m = 1}) :
    ∃ (M : ℕ) (ζ : AlgebraicClosure K), ‖(M : K)‖ = 1 ∧ ζ ^ M = 1 ∧
      y ∈ Algebra.adjoin R {ζ} := by
  have merge : ∀ (M₁ M₂ : ℕ) (ζ₁ ζ₂ : AlgebraicClosure K), ‖(M₁ : K)‖ = 1 → ‖(M₂ : K)‖ = 1 →
      ζ₁ ^ M₁ = 1 → ζ₂ ^ M₂ = 1 → ∃ ζ : AlgebraicClosure K, ζ ^ (M₁ * M₂) = 1 ∧
        Algebra.adjoin R {ζ₁} ≤ Algebra.adjoin R {ζ} ∧
        Algebra.adjoin R {ζ₂} ≤ Algebra.adjoin R {ζ} := by
    intro M₁ M₂ ζ₁ ζ₂ h₁ h₂ e₁ e₂
    have hM : ‖((M₁ * M₂ : ℕ) : K)‖ = 1 := by rw [Nat.cast_mul, norm_mul, h₁, h₂, one_mul]
    have : NeZero ((M₁ * M₂ : ℕ) : K) :=
      ⟨fun h => by rw [h, norm_zero] at hM; exact zero_ne_one hM⟩
    have : NeZero (M₁ * M₂) := .of_neZero_natCast K
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) (M₁ * M₂)
    have key : ∀ ξ : AlgebraicClosure K, ξ ^ (M₁ * M₂) = 1 →
        Algebra.adjoin R {ξ} ≤ Algebra.adjoin R {ζ} := by
      intro ξ hξ
      obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hξ
      rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
      exact pow_mem (Algebra.self_mem_adjoin_singleton R ζ) i
    refine ⟨ζ, hζ.pow_eq_one, key _ ?_, key _ ?_⟩
    · rw [pow_mul, e₁, one_pow]
    · rw [mul_comm, pow_mul, e₂, one_pow]
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨m, hm, hxm⟩ := hx
    exact ⟨m, x, hm, hxm, Algebra.subset_adjoin rfl⟩
  | algebraMap r => exact ⟨1, 1, by simp, one_pow _, Subalgebra.algebraMap_mem _ r⟩
  | add x y _ _ hx hy =>
    obtain ⟨M₁, ζ₁, h₁, e₁, m₁⟩ := hx
    obtain ⟨M₂, ζ₂, h₂, e₂, m₂⟩ := hy
    obtain ⟨ζ, e, l₁, l₂⟩ := merge M₁ M₂ ζ₁ ζ₂ h₁ h₂ e₁ e₂
    exact ⟨M₁ * M₂, ζ, by rw [Nat.cast_mul, norm_mul, h₁, h₂, one_mul], e, add_mem (l₁ m₁) (l₂ m₂)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨M₁, ζ₁, h₁, e₁, m₁⟩ := hx
    obtain ⟨M₂, ζ₂, h₂, e₂, m₂⟩ := hy
    obtain ⟨ζ, e, l₁, l₂⟩ := merge M₁ M₂ ζ₁ ζ₂ h₁ h₂ e₁ e₂
    exact ⟨M₁ * M₂, ζ, by rw [Nat.cast_mul, norm_mul, h₁, h₂, one_mul], e, mul_mem (l₁ m₁) (l₂ m₂)⟩

private theorem w575489 {w273112 : K ≃+* K}
    (w660186 : ∀ x, ‖x‖ ≤ 1 → ‖w273112 x - x‖ < 1) {F : Subfield K} (hF : ∀ c ∈ F, w273112 c = c) {x : K}
    (hx : algebraMap K (AlgebraicClosure K) x ∈
      Algebra.adjoin F {ζ : AlgebraicClosure K | ∃ m : ℕ, ‖(m : K)‖ = 1 ∧ ζ ^ m = 1}) :
    w273112 x = x := by
  obtain ⟨M, ζ, hM, hζ, hy⟩ := w582557 hx
  rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range] at hy
  obtain ⟨g, hg⟩ := hy
  set w763547 := g.map (algebraMap F K) with w333139
  have w816233 : aeval ζ w763547 = algebraMap K (AlgebraicClosure K) x := by
    rw [w333139, aeval_map_algebraMap, hg]
  have hfix : w763547.map (w273112 : K →+* K) = w763547 := by
    rw [w333139, Polynomial.map_map]
    congr 1
    ext c
    exact hF c c.2
  have w062960 : AdjoinRoot.mk (minpoly K ζ) (C x) = AdjoinRoot.mk (minpoly K ζ) w763547 := by
    rw [AdjoinRoot.mk_eq_mk]
    apply minpoly.dvd
    rw [map_sub, aeval_C, w816233, sub_self]
  have h := congrArg (AdjoinRoot.lift ((algebraMap K (AlgebraicClosure K)).comp (w273112 : K →+* K)) ζ
    (w663764 w660186 hM hζ)) w062960
  rw [AdjoinRoot.lift_mk, AdjoinRoot.lift_mk, eval₂_C, ← eval₂_map, hfix, ← aeval_def, w816233,
    RingHom.comp_apply] at h
  exact (algebraMap K (AlgebraicClosure K)).injective (by simpa using h)

end Helpers

theorem w851324 {K : Type} [NontriviallyNormedField K] [CompleteSpace K]
    [IsUltrametricDist K] {w273112 : K ≃+* K} (hiso : ∀ x, ‖w273112 x‖ = ‖x‖)
    (w660186 : ∀ x, ‖x‖ ≤ 1 → ‖w273112 x - x‖ < 1) {n : ℕ} (hn : 0 < n) (hper : ∀ x, (⇑w273112)^[n] x = x) :
    ∃ σ' : AlgebraicClosure K ≃+* AlgebraicClosure K,
      (∀ x, σ' (algebraMap K (AlgebraicClosure K) x) = algebraMap K (AlgebraicClosure K) (w273112 x)) ∧
      ∀ (m : ℕ) (ζ : AlgebraicClosure K), ‖(m : K)‖ = 1 → ζ ^ m = 1 → σ' ζ = ζ := by
  classical
  let G : Subgroup (K ≃+* K) := Subgroup.zpowers w273112
  have w462571 : w273112 ^ n = 1 := by
    have h : ∀ k x, (w273112 ^ k) x = (⇑w273112)^[k] x := by
      intro k
      induction k with
      | zero => intro x; rfl
      | succ k ih =>
        intro x
        rw [pow_succ, Function.iterate_succ_apply, ← ih]
        rfl
    ext x
    rw [h, hper]
    rfl
  have : Finite G := finite_zpowers.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, w462571⟩)
  let F : Subfield K := FixedPoints.subfield G K
  have hF : ∀ c ∈ F, w273112 c = c := fun c hc => hc ⟨w273112, Subgroup.mem_zpowers w273112⟩
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F K
  let S : Set (AlgebraicClosure K) := {ζ | ∃ m : ℕ, ‖(m : K)‖ = 1 ∧ ζ ^ m = 1}
  have w007513 : ∀ ζ ∈ S, IsAlgebraic F ζ := by
    rintro ζ ⟨m, hm, hζ⟩
    have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
    exact (IsIntegral.of_pow hm0 (by rw [hζ]; exact isIntegral_one)).isAlgebraic
  let U : IntermediateField F (AlgebraicClosure K) := IntermediateField.adjoin F S
  have hU : ∀ y, y ∈ U → y ∈ Algebra.adjoin F S := by
    intro y hy
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic w007513]
    exact hy
  have : Algebra.IsAlgebraic F (AlgebraicClosure K) := Algebra.IsAlgebraic.trans F K _
  have : Algebra.IsAlgebraic U (AlgebraicClosure K) := Algebra.IsAlgebraic.tower_top (K := F) (L := U)
  have : Normal U (AlgebraicClosure K) := ⟨fun x => IsAlgClosed.splits _⟩
  set a := algebraMap K (AlgebraicClosure K) α with ha
  have w952765 : IsIntegral U a := Algebra.IsIntegral.isIntegral a
  have hq : aeval (algebraMap K (AlgebraicClosure K) (w273112 α)) (minpoly U a) = 0 := by
    have hqm : (minpoly U a).Monic := minpoly.monic w952765
    have w859421 : ((minpoly F α).map (algebraMap F K)).Splits := Normal.splits inferInstance α
    have w878545 : ((minpoly F α).map (algebraMap F K)).map (algebraMap K (AlgebraicClosure K)) ≠ 0 :=
      Polynomial.map_ne_zero (Polynomial.map_ne_zero (minpoly.ne_zero (Algebra.IsIntegral.isIntegral α)))
    have hdvd : (minpoly U a).map (algebraMap U (AlgebraicClosure K)) ∣
        ((minpoly F α).map (algebraMap F K)).map (algebraMap K (AlgebraicClosure K)) := by
      have h : minpoly U a ∣ (minpoly F α).map (algebraMap F U) :=
        minpoly.dvd U a (by rw [aeval_map_algebraMap, ha, aeval_algebraMap_apply, minpoly.aeval, map_zero])
      have h' := Polynomial.map_dvd (algebraMap U (AlgebraicClosure K)) h
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
      rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at h'
    have hlift : (minpoly U a).map (algebraMap U (AlgebraicClosure K)) ∈
        Polynomial.lifts (algebraMap K (AlgebraicClosure K)) := by
      refine (IsAlgClosed.splits _).mem_lift_of_roots_mem_range (hqm.map _) _ fun r hr => ?_
      have hr' := Multiset.mem_of_le (Polynomial.roots.le_of_dvd w878545 hdvd) hr
      rw [w859421.roots_map] at hr'
      obtain ⟨s, -, rfl⟩ := Multiset.mem_map.1 hr'
      exact ⟨s, rfl⟩
    obtain ⟨w489474, w469301⟩ := hlift
    rw [Polynomial.coe_mapRingHom] at w469301
    have hfix : w489474.map (w273112 : K →+* K) = w489474 := by
      ext i
      rw [coeff_map]
      apply w575489 w660186 hF
      have h : algebraMap K (AlgebraicClosure K) (w489474.coeff i) =
          algebraMap U (AlgebraicClosure K) ((minpoly U a).coeff i) := by
        rw [← coeff_map, w469301, coeff_map]
      rw [h]
      exact hU _ ((minpoly U a).coeff i).2
    have h1 : eval α w489474 = 0 := by
      apply (algebraMap K (AlgebraicClosure K)).injective
      rw [map_zero, ← eval₂_at_apply, ← eval_map, w469301, eval_map_algebraMap, ← ha, minpoly.aeval]
    have h2 : eval (w273112 α) w489474 = 0 := by
      rw [← hfix, eval_map]
      change eval₂ (w273112 : K →+* K) ((w273112 : K →+* K) α) w489474 = 0
      rw [eval₂_at_apply, h1, map_zero]
    rw [← eval_map_algebraMap, ← w469301, eval_map, eval₂_at_apply, h2, map_zero]
  let φ : U⟮a⟯ →ₐ[U] AlgebraicClosure K := (IntermediateField.algHomAdjoinIntegralEquiv U w952765).symm
    ⟨_, mem_aroots.2 ⟨minpoly.ne_zero w952765, hq⟩⟩
  let χ : AlgebraicClosure K →ₐ[U] AlgebraicClosure K := φ.liftNormal (AlgebraicClosure K)
  have hbij : Function.Bijective χ := Algebra.IsAlgebraic.algHom_bijective χ
  refine ⟨RingEquiv.ofBijective χ hbij, fun x => ?_, fun m ζ hm hζ => ?_⟩
  · let g : G := ⟨w273112, Subgroup.mem_zpowers w273112⟩
    have heq : (χ.restrictScalars F).comp (IsScalarTower.toAlgHom F K (AlgebraicClosure K)) =
        (IsScalarTower.toAlgHom F K (AlgebraicClosure K)).comp
          (MulSemiringAction.toAlgHom F K g) := by
      refine AlgHom.ext_of_adjoin_eq_top (s := {α})
        (Algebra.adjoin_eq_top_of_primitive_element (Algebra.IsAlgebraic.isAlgebraic α) hα) ?_
      rintro y rfl
      have hgen := IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen U w952765
        ⟨_, mem_aroots.2 ⟨minpoly.ne_zero w952765, hq⟩⟩
      have hc := AlgHom.liftNormal_commutes φ (AlgebraicClosure K) (IntermediateField.AdjoinSimple.gen U a)
      rw [IntermediateField.AdjoinSimple.algebraMap_gen] at hc
      simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, IsScalarTower.coe_toAlgHom',
        MulSemiringAction.toAlgHom_apply]
      rw [← ha, hc]
      exact hgen
    exact DFunLike.congr_fun heq x
  · have hmem : ζ ∈ U := IntermediateField.subset_adjoin F S ⟨m, hm, hζ⟩
    exact χ.commutes ⟨ζ, hmem⟩

end w387988
