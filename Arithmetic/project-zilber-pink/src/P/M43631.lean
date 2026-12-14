import P.M61201
set_option autoImplicit false
noncomputable section
namespace w581521.w926680.w475027
open Algebra Module nonZeroDivisors
section
variable {A K L : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Field K] [CharZero K] [Field L]
  [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L] [FiniteDimensional K L] [IsGalois K L]

omit [IsDomain A] [IsDiscreteValuationRing A] [CharZero K] [FiniteDimensional K L] [IsGalois K L] in
include K in
theorem inj : Function.Injective (algebraMap A L) := by
  rw [IsScalarTower.algebraMap_eq A K L]
  exact (algebraMap K L).injective.comp (IsFractionRing.injective A K)
theorem w154373 {π : A} (hπ : Irreducible π) {x : L}
    (hx : ∀ b, IsIntegral A b → trace K L (x * b) ∈ (algebraMap A K).range) :
    IsIntegral A ((finrank K L * algebraMap A L π) * x) := by
  classical
  let B := integralClosure A L
  haveI : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective A L).2 (inj (K := K))
  haveI := integralClosure.isDedekindDomain A K L
  haveI := IsIntegralClosure.isFractionRing_of_finite_extension A K L B
  haveI : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).2 fun a b h => inj (K := K) (congrArg Subtype.val h)
  have mem : ∀ y, y ∈ FractionalIdeal.dual A K (1 : FractionalIdeal B⁰ L) ↔
      ∀ b, IsIntegral A b → trace K L (y * b) ∈ (algebraMap A K).range := fun y => by
    rw [FractionalIdeal.mem_dual one_ne_zero]
    exact ⟨fun h b hb => h b ((FractionalIdeal.mem_one_iff _).2 ⟨⟨b, hb⟩, rfl⟩), fun h b hb => by
      obtain ⟨b, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 hb
      exact h b b.2⟩
  have n0 := FractionalIdeal.dual_ne_zero A K (one_ne_zero : (1 : FractionalIdeal B⁰ L) ≠ 0)
  obtain ⟨g, hg⟩ := (FractionalIdeal.isPrincipal.of_finite_maximals_of_inv le_rfl
    ((IsDedekindDomain.primesOver_finite (IsLocalRing.maximalIdeal A) B).subset fun I (h : I.IsMaximal) => ⟨h.isPrime,
      ⟨(IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap A B)
        (fun b => Algebra.IsIntegral.isIntegral b) I)).symm⟩⟩) _ _ (mul_inv_cancel₀ n0)).1
  have gen : ∀ y, (∀ b, IsIntegral A b → trace K L (y * b) ∈ (algebraMap A K).range) ↔ ∃ b, IsIntegral A b ∧ b * g = y :=
    fun y => by
      rw [← mem, ← FractionalIdeal.mem_coe, hg, Submodule.mem_span_singleton]
      exact ⟨fun ⟨b, h⟩ => ⟨b, b.2, h⟩, fun ⟨b, h, e⟩ => ⟨⟨b, h⟩, e⟩⟩
  have hg1 := (gen g).2 ⟨1, isIntegral_one, one_mul g⟩
  have mp : ∀ (σ : L ≃ₐ[K] L) b, IsIntegral A b → IsIntegral A (σ b) := fun σ b h => h.map (σ.restrictScalars A)
  have w391106 : ∀ σ : L ≃ₐ[K] L, ∃ b, IsIntegral A b ∧ b * g = σ g := fun σ => (gen _).1 fun b hb => by
    rw [← σ.apply_symm_apply b, ← map_mul, trace_eq_of_algEquiv]
    exact hg1 _ (mp _ _ hb)
  obtain ⟨b, hb, rfl⟩ := (gen x).1 hx
  rw [mul_left_comm]
  refine hb.mul ?_
  set c : K := finrank K L * algebraMap A K π with hc
  have w382967 : (finrank K L * algebraMap A L π : L) = algebraMap K L c := by
    rw [hc, map_mul, map_natCast, ← IsScalarTower.algebraMap_apply]
  have p0 : algebraMap A K π ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).2 hπ.ne_zero
  have w085608 : (finrank K L : K) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  rw [w382967]
  by_cases w253539 : algebraMap K L c * g = 0
  · rw [w253539]; exact isIntegral_zero
  have u1 : ∀ σ : L ≃ₐ[K] L, ∃ b, IsIntegral A b ∧ b * (algebraMap K L c * g) = σ (algebraMap K L c * g) := fun σ =>
    (w391106 σ).imp fun b h => ⟨h.1, by rw [map_mul σ, AlgEquiv.commutes, ← h.2]; ring⟩
  have t := hg1 (algebraMap K L c * g)⁻¹
  rw [mul_inv, mul_left_comm, mul_inv_cancel₀ (right_ne_zero_of_mul w253539), mul_one, ← map_inv₀, trace_algebraMap,
    map_inv₀, ← mul_inv] at t
  generalize algebraMap K L c * g = y at w253539 u1 t
  choose β h1 h2 using u1
  have N := norm_eq_prod_automorphisms K y
  have cp : 0 < Fintype.card (L ≃ₐ[K] L) := Fintype.card_pos
  rcases ValuationRing.isInteger_or_isInteger A (norm K y) with ⟨a, h⟩ | ⟨a, h⟩
  · refine IsIntegral.of_pow cp ?_
    have : y ^ Fintype.card (L ≃ₐ[K] L) = (∏ σ : L ≃ₐ[K] L, σ (β σ.symm)) * algebraMap A L a := by
      rw [IsScalarTower.algebraMap_apply A K L, h, N, ← Finset.prod_mul_distrib,
        Finset.prod_congr rfl fun σ _ => by rw [← map_mul, h2, AlgEquiv.apply_symm_apply], Finset.prod_const, Finset.card_univ]
    rw [this]
    exact (IsIntegral.prod _ fun σ _ => mp _ _ (h1 _)).mul isIntegral_algebraMap
  · have : y⁻¹ ^ Fintype.card (L ≃ₐ[K] L) = (∏ σ : L ≃ₐ[K] L, β σ) * algebraMap A L a := by
      rw [IsScalarTower.algebraMap_apply A K L, h, map_inv₀, N, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib,
        Finset.prod_congr rfl fun σ _ => by
          rw [← h2, mul_inv, mul_inv_cancel_left₀ (left_ne_zero_of_mul (h2 σ ▸ (map_ne_zero σ).2 w253539))],
        Finset.prod_const, Finset.card_univ]
    obtain ⟨a', e⟩ := t (IsIntegral.of_pow cp (this ▸ (IsIntegral.prod _ fun σ _ => h1 σ).mul isIntegral_algebraMap))
    refine (hπ.not_isUnit (IsUnit.of_mul_eq_one a' (IsFractionRing.injective A K ?_))).elim
    rw [map_mul, e, map_one, hc, nsmul_eq_mul]
    field_simp
end

theorem v840495 : w624951 := by
  intro A K L _ _ _ _ _ _ _ _ _ _ _ _ _ π σ _ m T hπ w744651 hT
  classical
  let B := integralClosure A L
  haveI : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective A L).2 (inj (K := K))
  haveI := IsIntegralClosure.module_free A K L B
  haveI := IsIntegralClosure.finite A K L B
  haveI := IsIntegralClosure.isLocalization A K L B
  let e₀ := Free.chooseBasis A B
  let e := e₀.localizationLocalization K A⁰ L
  have w070244 : ∀ i, IsIntegral A (e i) := fun i => by
    rw [show e i = _ from e₀.localizationLocalization_apply K A⁰ L i]; exact (e₀ i).2
  have w460362 : ∀ y i, e.repr y i = trace K L (y * e.traceDual i) := fun y i => by
    have := e.traceDual.traceDual_repr_apply y i
    rwa [Basis.traceDual_traceDual] at this
  have w425014 : ∀ y i, IsIntegral A y → ∃ a, algebraMap A K a = e.repr y i := fun y i h =>
    ⟨_, (e₀.localizationLocalization_repr_algebraMap K A⁰ L ⟨y, h⟩ i).symm⟩
  have w845117 : ∀ i, IsIntegral A ((finrank K L * algebraMap A L π) * e.traceDual i) := fun i =>
    w154373 hπ fun b hb => by rw [mul_comm, ← w460362]; exact w425014 b i hb
  have ci : IsIntegral A (finrank K L * algebraMap A L π : L) := by
    rw [← map_natCast (algebraMap A L), ← map_mul]; exact isIntegral_algebraMap
  have one : ∑ i, e i * e.traceDual i = 1 := by
    refine e.traceDual.repr.injective (Finsupp.ext fun k => ?_)
    rw [Basis.traceDual_repr_apply, Basis.traceDual_repr_apply, traceForm_apply, traceForm_apply, one_mul, Finset.sum_mul, map_sum,
      trace_eq_matrix_trace e (e k)]
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.diag_apply, leftMulMatrix_eq_repr_mul, w460362]; congr 1; ring
  generalize (finrank K L * algebraMap A L π : L) = c at w845117 ci
  intro f ν
  induction' hd : ν.degree using Nat.strong_induction_on with d ih generalizing f ν
  intro w293545 hf
  by_cases n0 : ν = 0
  · subst n0; rw [w744651]; exact (ci.pow _).mul hf
  have d0 : 0 < d := Nat.pos_of_ne_zero fun h => n0 ((Finsupp.degree_eq_zero_iff ν).1 (hd.trans h))
  choose M hM using fun i j => w425014 (f * e i) j (hf.mul (w070244 i))
  have e1 : ∀ i, f * e i = ∑ j, algebraMap A L (M i j) * e j := fun i => (e.sum_repr _).symm.trans
    (Finset.sum_congr rfl fun j _ => by rw [← hM, Algebra.smul_def, ← IsScalarTower.algebraMap_apply])
  have e2 : ∀ j, f * e.traceDual j = ∑ i, algebraMap A L (M i j) * e.traceDual i := fun j => (e.traceDual.sum_repr _).symm.trans
    (Finset.sum_congr rfl fun i _ => by
      rw [Basis.traceDual_repr_apply, traceForm_apply, mul_right_comm, ← w460362, ← hM, Algebra.smul_def, ← IsScalarTower.algebraMap_apply])
  set S := Finset.HasAntidiagonal.antidiagonal ν
  have lb := (hT ν (hd ▸ w293545)).1
  have k : ∑ p ∈ S, ∑ i, T p.1 f * T p.2 (e i) * e.traceDual i =
      ∑ p ∈ S, ∑ i, ∑ j, T p.1 (algebraMap A L (M i j)) * T p.2 (e j) * e.traceDual i := by
    rw [Finset.sum_comm, Finset.sum_comm (s := S)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, ← lb, e1, map_sum, Finset.sum_comm, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [lb, Finset.sum_mul]
  have m1 : (0, ν) ∈ S := by simp [S]
  have w066881 : (ν, 0) ∈ S.erase (0, ν) := by simp [S, n0]
  have z : ∑ i, T 0 f * T ν (e i) * e.traceDual i = ∑ i, ∑ j, T 0 (algebraMap A L (M i j)) * T ν (e j) * e.traceDual i := by
    rw [Finset.sum_comm, w744651]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [AddMonoidHom.id_apply, mul_right_comm, e2, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [AddMonoidHom.id_apply]; ring
  have z' : ∑ i, T ν f * T 0 (e i) * e.traceDual i = T ν f := by
    simp only [w744651, AddMonoidHom.id_apply, mul_assoc]
    rw [← Finset.mul_sum, one, mul_one]
  rw [← Finset.add_sum_erase _ _ m1, ← Finset.add_sum_erase _ _ m1, z, add_right_inj, ← Finset.add_sum_erase _ _ w066881, z'] at k
  have dg : ∀ p ∈ S.erase (0, ν), p.1.degree + p.2.degree = d ∧ 0 < p.1.degree := fun p hp => by
    have a := Finset.HasAntidiagonal.mem_antidiagonal.1 (Finset.mem_of_mem_erase hp)
    refine ⟨by rw [← map_add, a, hd], Nat.pos_of_ne_zero fun h => Finset.ne_of_mem_erase hp ?_⟩
    have := (Finsupp.degree_eq_zero_iff _).1 h
    exact Prod.ext this (by rw [← a, this, zero_add])
  rw [eq_sub_of_add_eq k, mul_sub, Finset.mul_sum, Finset.mul_sum]
  refine IsIntegral.sub (IsIntegral.sum _ fun p hp => ?_) (IsIntegral.sum _ fun p hp => ?_)
  · obtain ⟨a, b⟩ := dg p hp
    simp only [Finset.mul_sum]
    refine IsIntegral.sum _ fun i _ => IsIntegral.sum _ fun j _ => ?_
    convert (((ci.pow (2 * d - 2 - (2 * p.2.degree - 1))).mul ((hT p.1 (by omega)).2 (M i j))).mul
      (ih _ (by omega) (e j) p.2 rfl (by omega) (w070244 j))).mul (w845117 i) using 1
    rw [show 2 * d - 1 = 2 * d - 2 - (2 * p.2.degree - 1) + (2 * p.2.degree - 1) + 1 by omega]
    ring
  · obtain ⟨a, b⟩ := dg p (Finset.mem_of_mem_erase hp)
    have b' : 0 < p.2.degree := Nat.pos_of_ne_zero fun h => Finset.ne_of_mem_erase hp (by
      have a := Finset.HasAntidiagonal.mem_antidiagonal.1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
      have := (Finsupp.degree_eq_zero_iff _).1 h
      exact Prod.ext (by rw [← a, this, add_zero]) this)
    simp only [Finset.mul_sum]
    refine IsIntegral.sum _ fun i _ => ?_
    convert ((ih _ (by omega) f p.1 rfl (by omega) hf).mul (ih _ (by omega) (e i) p.2 rfl (by omega) (w070244 i))).mul (w845117 i) using 1
    rw [show 2 * d - 1 = 2 * p.1.degree - 1 + (2 * p.2.degree - 1) + 1 by omega]
    ring
end w581521.w926680.w475027
