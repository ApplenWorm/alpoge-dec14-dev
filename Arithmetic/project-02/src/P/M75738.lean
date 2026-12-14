import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.MvPolynomial.Ideal
import P.M47448
import P.M16497

section
open w403962.v310521
namespace w403962.w730781

open MvPolynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {ι : Type}
  [Fintype ι] {U : Set E} {g : E → ι → ℂ}

theorem w728753 {σ : Type} (p : MvPolynomial σ ℂ) {v : σ →
    ℂ} (h : ∀ c : ℂ, eval (c • v) p = 0)
    (d : ℕ) : eval v (homogeneousComponent d p) = 0 := by
  by_cases hd : p.totalDegree < d
  · rw [homogeneousComponent_eq_zero _ _ hd, map_zero]
  have : ∑ k ∈ Finset.range (p.totalDegree + 1),
      Polynomial.monomial k (eval v (homogeneousComponent k p)) = 0 := by
    refine Polynomial.funext fun c => ?_
    rw [Polynomial.eval_zero, ← h c, Polynomial.eval_finsetSum]
    conv_rhs => rw [← sum_homogeneousComponent p, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [w032387 (homogeneousComponent_isHomogeneous k p),
      Polynomial.eval_monomial, mul_comm]
  have := congrArg (Polynomial.coeff · d) this
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
    Finset.mem_range, Polynomial.coeff_zero] at this
  rwa [ite_eq_left (by omega)] at this

theorem w342072 {n : ℕ} (p : MvPolynomial (Fin (n + 1)) ℂ) {c : ℂ}
    (h : eval (c • (Fin.cons 1 0 : Fin (n + 1) → ℂ)) p ≠ 0) :
    ∃ Q : Polynomial (MvPolynomial (Fin n) ℂ), Q.Monic ∧ ∀ (y : ℂ) (s : Fin n → ℂ),
      (∀ c : ℂ, eval (c • (Fin.cons y s : Fin (n + 1) → ℂ)) p = 0) → Q.eval₂ (eval s) y = 0 := by
  obtain ⟨d, hd⟩ : ∃ d, eval (Fin.cons 1 0 : Fin (n + 1) → ℂ) (homogeneousComponent d p) ≠ 0 := by
    by_contra! k
    apply h
    rw [← sum_homogeneousComponent p, map_sum]
    exact Finset.sum_eq_zero fun d _ => by
      rw [w032387 (homogeneousComponent_isHomogeneous d p), k, mul_zero]
  have hq := homogeneousComponent_isHomogeneous d p
  set q := homogeneousComponent d p with hq'
  set a := eval (Fin.cons 1 0 : Fin (n + 1) → ℂ) q with ha
  have e1 : (finSuccEquiv ℂ n q).map (eval (0 : Fin n → ℂ)) = Polynomial.monomial d a := by
    refine Polynomial.funext fun t => ?_
    rw [← eval_eq_eval_mv_eval', Polynomial.eval_monomial, mul_comm, ha,
      ← w032387 hq]
    congr 2
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp
  have e2 : (finSuccEquiv ℂ n q).coeff d = C a := by
    have z := (hq.finSuccEquiv_coeff_isHomogeneous d 0 rfl).totalDegree_le
    have z := totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 z)
    have := congrArg (Polynomial.coeff · d) e1
    simp only [Polynomial.coeff_map, Polynomial.coeff_monomial_same] at this
    rw [z, eval_C] at this
    rw [z, this]
  refine ⟨Polynomial.C (C a⁻¹) * finSuccEquiv ℂ n q,
    Polynomial.monic_of_natDegree_le_of_coeff_eq_one d ?_ ?_, fun y s k => ?_⟩
  · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_finSuccEquiv]
    exact (degreeOf_le_totalDegree _ _).trans hq.totalDegree_le
  · rw [Polynomial.coeff_C_mul, e2, ← map_mul, inv_mul_cancel₀ hd, map_one]
  · rw [Polynomial.eval₂_mul, Polynomial.eval₂_eq_eval_map (p := finSuccEquiv ℂ n q),
      ← eval_eq_eval_mv_eval', hq', w728753 p k, mul_zero]

theorem w704754 (h : w213930 U g) (A : E × ℂ →ₗ[ℂ] ι → ℂ) {m : ℕ}
    (hm : Module.finrank ℂ E + 1 ≤ m) (L : (ι → ℂ) →ₗ[ℂ] Fin (m + 1) → ℂ)
    (h₁ : ∀ u ∈ U, L (g u) ≠ 0) (h₂ : ∀ x, L (A x) = 0 → x = 0) :
    ∃ L' : (ι → ℂ) →ₗ[ℂ] Fin m → ℂ, (∀ u ∈ U, L' (g u) ≠ 0) ∧ ∀ x, L' (A x) = 0 → x = 0 := by
  classical
  obtain ⟨P, P0, hP⟩ := h.w131308 (κ := Fin (m + 1)) (by rw [Fintype.card_fin]; omega)
    fun j => ∑ i, C (L (Pi.single i 1) j) * X i
  have ev : ∀ v : ι → ℂ, (fun j => eval v (∑ i, C (L (Pi.single i 1) j) * X i)) = L v := by
    intro v
    funext j
    conv_rhs => rw [pi_eq_sum_univ' v, map_sum]
    simp [mul_comm]
  simp only [ev] at hP
  have ne : LinearMap.range (L.comp A) ≠ ⊤ := fun k => by
    have := LinearMap.finrank_range_le (L.comp A)
    rw [k] at this
    simp at this
    omega
  obtain ⟨η, hη⟩ : ∃ η, η ∉ LinearMap.range (L.comp A) := by
    by_contra! k
    exact ne (Submodule.eq_top_iff'.2 k)
  obtain ⟨w, w247127, w187560⟩ := ((w834890 P0 η).and_eventually
    ((LinearMap.range (L.comp A)).closed_of_finiteDimensional.isOpen_compl.mem_nhds hη)).exists
  have w187560 : w ∉ LinearMap.range (L.comp A) := w187560
  have w579066 : w ≠ 0 := fun k => w187560 (k ▸ zero_mem _)
  have rk : Module.finrank ℂ ((Fin (m + 1) → ℂ) ⧸ Submodule.span ℂ {w}) =
      Module.finrank ℂ (Fin m → ℂ) := by
    have := (Submodule.span ℂ {w}).finrank_quotient_add_finrank
    rw [finrank_span_singleton w579066] at this
    simp only [Module.finrank_fin_fun] at this ⊢
    omega
  let π := (LinearEquiv.ofFinrankEq _ _ rk).toLinearMap.comp (Submodule.span ℂ {w}).mkQ
  have hπ : ∀ y, π y = 0 → ∃ c : ℂ, c • w = y := fun y k => by
    simpa [π, Submodule.mem_span_singleton] using k
  refine ⟨π.comp L, fun u hu k => ?_, fun x k => ?_⟩
  · obtain ⟨c, hc⟩ := hπ _ k
    have c0 : c ≠ 0 := by
      rintro rfl
      exact h₁ u hu (by rw [← hc, zero_smul])
    apply w247127
    rw [← hP u hu c⁻¹, map_smul, ← hc, inv_smul_smul₀ c0]
  · obtain ⟨c, hc⟩ := hπ _ k
    by_cases c0 : c = 0
    · exact h₂ x (by rw [← hc, c0, zero_smul])
    · refine absurd ⟨c⁻¹ • x, ?_⟩ w187560
      rw [map_smul, LinearMap.comp_apply, ← hc, inv_smul_smul₀ c0]

theorem w601016 (h : w213930 U g) {u₀ : E} (hu : u₀ ∈ U) :
    ∃ L : Matrix (Fin (Module.finrank ℂ E + 1)) ι ℂ,
      (∀ (t : E) (c : ℂ), L.mulVec (fderiv ℂ g u₀ t + c • g u₀) = 0 → t = 0 ∧ c = 0) ∧
      ∀ i, ∃ Q : Polynomial (MvPolynomial (Fin (Module.finrank ℂ E + 1)) ℂ), Q.Monic ∧
        ∀ u ∈ U, ∀ c : ℂ, Q.eval₂ (eval (L.mulVec (c • g u))) (c * g u i) = 0 := by
  classical
  let A : E × ℂ →ₗ[ℂ] ι → ℂ :=
    (fderiv ℂ g u₀).toLinearMap.coprod (LinearMap.toSpanSingleton ℂ _ (g u₀))
  have hA : ∀ x, A x = 0 → x = 0 := by
    rintro ⟨t, c⟩ k
    have k : fderiv ℂ g u₀ t + c • g u₀ = 0 := k
    obtain rfl := h.w729444 u₀ hu t (-c) (by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left k)
    rw [map_zero, zero_add, smul_eq_zero, or_iff_left (h.ne u₀ hu)] at k
    rw [k]
    rfl
  have le : Module.finrank ℂ E + 1 ≤ Fintype.card ι := by
    simpa using LinearMap.finrank_le_finrank_of_injective
      ((injective_iff_map_eq_zero A).2 hA)
  have key : ∀ m, Module.finrank ℂ E + 1 ≤ m → (∃ L : (ι → ℂ) →ₗ[ℂ] Fin m → ℂ,
      (∀ u ∈ U, L (g u) ≠ 0) ∧ ∀ x, L (A x) = 0 → x = 0) →
      ∃ L : (ι → ℂ) →ₗ[ℂ] Fin (Module.finrank ℂ E + 1) → ℂ,
        (∀ u ∈ U, L (g u) ≠ 0) ∧ ∀ x, L (A x) = 0 → x = 0 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact id
    | succ m hm ih => exact fun ⟨L, a, b⟩ => ih (w704754 h A hm L a b)
  let e := LinearEquiv.funCongrLeft ℂ ℂ (Fintype.equivFin ι).symm
  obtain ⟨L, h₁, h₂⟩ := key _ le ⟨e.toLinearMap, fun u hu k => h.ne u hu (e.map_eq_zero_iff.1 k),
    fun x k => hA x (e.map_eq_zero_iff.1 k)⟩
  refine ⟨LinearMap.toMatrix' L, fun t c k => ?_, fun i => ?_⟩
  · rw [LinearMap.toMatrix'_mulVec] at k
    exact Prod.ext_iff.1 (h₂ (t, c) k)
  simp only [LinearMap.toMatrix'_mulVec]
  let T : (ι → ℂ) →ₗ[ℂ] Fin (Module.finrank ℂ E + 1 + 1) → ℂ :=
    { toFun := fun v => Fin.cons (v i) (L v)
      map_add' := fun a b => funext fun j => Fin.cases (by simp) (fun j => by simp) j
      map_smul' := fun c a => funext fun j => Fin.cases (by simp) (fun j => by simp) j }
  have w744651 : ∀ u ∈ U, T (g u) ≠ 0 := fun u hu k =>
    h₁ u hu (funext fun j => congrFun k j.succ)
  have cones : w518533 (J := Unit) (ι := fun _ => ι) U fun _ => g :=
    ⟨h.isOpen, h.conn, fun _ => h.w464246, fun u hu _ => h.ne u hu, by
      obtain ⟨K, a, b, c⟩ := h.w115587
      exact ⟨K, a, b, fun u hu => (c u hu).imp fun k hk => ⟨hk.1, fun _ => hk.2⟩⟩,
      fun u hu t k => (k ()).elim (h.w729444 u hu t)⟩
  obtain ⟨S, hS⟩ := cones.w335576 (J := Unit)
    (ι := fun _ => Fin (Module.finrank ℂ E + 1 + 1)) (f := fun _ u => T (g u))
    (fun _ u hu => (T.toContinuousLinearMap.analyticAt _).comp (h.w464246 u hu))
    (fun u hu _ => w744651 u hu) (by
      obtain ⟨K, a, b, c⟩ := h.w115587
      refine ⟨K, a, b, fun u hu => ?_⟩
      obtain ⟨k, hk, d, hd⟩ := c u hu
      exact ⟨k, hk, fun _ => ⟨d, by rw [hd, map_smul]⟩, fun _ => ⟨d, hd⟩⟩)
  have no : ¬ w950495 (RingHom.id ℂ) S
      fun _ => (Fin.cons 1 0 : Fin (Module.finrank ℂ E + 1 + 1) → ℂ) := fun k => by
    obtain ⟨u, hu, k⟩ := (hS _ fun _ k => one_ne_zero (congrFun k 0)).1 k
    obtain ⟨c, hc⟩ := k ()
    have e1 : (1 : ℂ) = c * g u i := congrFun hc 0
    have e2 : 0 = c • L (g u) := funext fun j => congrFun hc j.succ
    rcases smul_eq_zero.1 e2.symm with k | k
    · simp [k] at e1
    · exact h₁ u hu k
  simp only [w950495, not_forall] at no
  obtain ⟨c, p, hp, no⟩ := no
  obtain ⟨Q, w413276, w565278⟩ := w342072 (rename (fun x => x.2) p) (c := c ()) (by
    rw [eval_rename]
    exact no)
  refine ⟨Q, w413276, fun u hu d => w565278 _ _ fun c' => ?_⟩
  have := (hS (fun _ => T (g u)) fun _ => w744651 u hu).2 ⟨u, hu, fun _ => ⟨1, (one_smul _ _).symm⟩⟩
    (fun _ => c' * d) p hp
  rw [eval_rename, ← this]
  change eval _ p = eval _ p
  congr 2
  funext x
  have : (Fin.cons (d * g u i) (L (d • g u)) : Fin (Module.finrank ℂ E + 1 + 1) → ℂ) =
      d • T (g u) := by
    rw [← map_smul]
    rfl
  simp only [Function.comp, this, Pi.smul_apply, smul_eq_mul, mul_assoc]

end w403962.w730781

end

section
open w403962.v310521
namespace w403962.w730781

open Polynomial

theorem w775090 {K L : Type} [Field K] [Field L] [Algebra K L]
    [CharZero K]
    [FiniteDimensional K L] (s p : L) (top : ∀ M : IntermediateField K L, p ∈ M → M = ⊤) :
    {t : ℕ | Algebra.adjoin K {s + t * p} ≠ ⊤}.Finite := by
  have fin := Field.finite_intermediateField_of_exists_primitive_element K L
    (Field.exists_primitive_element K L)
  let M : ℕ → IntermediateField K L := fun t => IntermediateField.adjoin K {s + t * p}
  have f2 : {t | M t ≠ ⊤}.Finite := Set.Finite.of_finite_image (f := M) (Set.toFinite _)
    fun t ht t' _ e => by_contra fun c => ht (top _ (by
      have h1 : s + t * p ∈ M t := IntermediateField.mem_adjoin_simple_self _ _
      have h2 : s + t' * p ∈ M t := e ▸ IntermediateField.mem_adjoin_simple_self _ _
      have c' : (t : K) - t' ≠ 0 := sub_ne_zero.2 (Nat.cast_injective.ne c)
      have := (M t).smul_mem (x := ((t : K) - t')⁻¹) (sub_mem h1 h2)
      convert this using 1
      rw [eq_inv_smul_iff₀ c', Algebra.smul_def, map_sub, map_natCast, map_natCast]
      ring))
  refine f2.subset fun t ht c => ht ?_
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic _)]
  exact congrArg IntermediateField.toSubalgebra c

variable {A R : Type} [CommRing A] [IsDomain A] [CommRing R] [IsDomain R] [Algebra A R]
  [Module.Finite A R] [IsIntegrallyClosed A]
section
variable (K L : Type) [Field K] [Field L] [Algebra K L] [Algebra A K] [Algebra R L] [Algebra A L]
  [IsFractionRing A K] [IsFractionRing R L] [IsScalarTower A K L] [IsScalarTower A R L]

omit [IsDomain A] [IsDomain R] [Module.Finite A R] [IsIntegrallyClosed A] in
theorem w139544 {p : R} (hp : ∀ x : R, ∃ (D : A) (G : A[X]),
    D ≠ 0 ∧
    algebraMap A R D * x = aeval p G) (M : IntermediateField K L) (hM : algebraMap R L p ∈ M) :
    M = ⊤ := by
  have k : ∀ x : R, algebraMap R L x ∈ M := fun x => by
    obtain ⟨D, G, w109557, e⟩ := hp x
    have d1 : algebraMap A K D ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).2 w109557
    have e' := congrArg (algebraMap R L) e
    rw [map_mul, ← aeval_algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply A K L, ← Algebra.smul_def, ← eq_inv_smul_iff₀ d1,
      ← aeval_map_algebraMap K] at e'
    rw [e']
    exact M.smul_mem (Algebra.adjoin_le (S := M.toSubalgebra) (Set.singleton_subset_iff.2 hM)
      (aeval_mem_adjoin_singleton _ _))
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  exact div_mem (k a) (k b)

theorem w488154 [CharZero K] [FiniteDimensional K L]
    {h : R}
    (c : Algebra.adjoin K {algebraMap R L h} = ⊤) {a b : R} {Q : R[X]} (w277002 : b ≠ 0) (hQ : Q.Monic)
    (e : (Q.scaleRoots b).eval a = 0) :
    ∃ G : A[X], aeval h (minpoly A h).derivative * a = aeval h G * b := by
  have inj := IsFractionRing.injective R L
  have w747348 : algebraMap R L b ≠ 0 := (map_ne_zero_iff _ inj).2 w277002
  have hi : IsIntegral A h := Algebra.IsIntegral.isIntegral h
  have hi' : IsIntegral A (algebraMap R L h) := hi.map (IsScalarTower.toAlgHom A R L)
  have w344810 : IsIntegral A (algebraMap R L a / algebraMap R L b) := isIntegral_trans (A := R) _
    ⟨Q, hQ, by
      have := scaleRoots_eval₂_mul (p := Q) (algebraMap R L) (algebraMap R L a / algebraMap R L b) b
      rw [mul_div_cancel₀ _ w747348, eval₂_at_apply, e, map_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ w747348)⟩
  have m : algebraMap R L a / algebraMap R L b ∈ (Algebra.traceForm K L).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin A {algebraMap R L h})) := fun y hy =>
    Submodule.mem_one.2 (IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace (w344810.mul
      (adjoin_le_integralClosure hi' hy))))
  rw [traceForm_dualSubmodule_adjoin A K c hi', Submodule.mem_smul_pointwise_iff_exists] at m
  obtain ⟨y, hy, e⟩ := m
  rw [Subalgebra.mem_toSubmodule, Algebra.adjoin_singleton_eq_range_aeval] at hy
  obtain ⟨G, rfl⟩ := hy
  have n := (Algebra.IsSeparable.isSeparable K (algebraMap R L h)).aeval_derivative_ne_zero
    (minpoly.aeval K (algebraMap R L h))
  rw [inv_smul_eq_iff₀ n, minpoly.isIntegrallyClosed_eq_field_fractions K L hi, derivative_map,
    aeval_map_algebraMap, smul_eq_mul, ← mul_div_assoc, eq_div_iff w747348] at e
  refine ⟨G, inj ?_⟩
  rw [map_mul, map_mul, ← aeval_algebraMap_apply, ← aeval_algebraMap_apply]
  exact e.symm

end

theorem w852469 [FaithfulSMul A R] [CharZero A] (s : R) : ∃ p : R,
    {t : ℕ | ¬ ∀ (a b : R) (Q : R[X]), b ≠ 0 → Q.Monic → (Q.scaleRoots b).eval a = 0 → ∃ G : A[X],
      aeval (s + t * p) (minpoly A (s + t * p)).derivative * a = aeval
        (s + t * p) G * b}.Finite := by
  let K := FractionRing A
  let L := FractionRing R
  let _ : Algebra K L := FractionRing.liftAlgebra A L
  have := FractionRing.isScalarTower_liftAlgebra A L
  have : CharZero K := IsFractionRing.charZero A
  have : FiniteDimensional K L := .of_isLocalization A R (nonZeroDivisors A)
  obtain ⟨p, hp⟩ := w417443 (A := A) (R := R)
  refine ⟨p, (w775090 (algebraMap R L s) _
    (w139544 K L hp)).subset fun t ht c =>
    ht fun a b Q => w488154 K L ?_⟩
  rwa [map_add, map_mul, map_natCast]

end w403962.w730781

end

section
open w403962.v310521 w403962.v227629
namespace w403962.w730781

open MvPolynomial
variable {σ κ I R : Type} [CommRing R]

theorem w770820 {q : MvPolynomial σ ℂ} {x : σ →
    ℂ} (h : ∀ c : ℂ, eval (c • x) q = 0) (n : ℕ) :
    eval x (homogeneousComponent n q) = 0 := by
  by_cases hn : q.totalDegree < n
  · rw [homogeneousComponent_eq_zero _ _ hn, map_zero]
  have e : ∑ i ∈ Finset.range (q.totalDegree + 1),
      Polynomial.monomial i (eval x (homogeneousComponent i q)) = 0 := Polynomial.funext fun c => by
    rw [Polynomial.eval_zero, ← h c, Polynomial.eval_finsetSum]
    conv_rhs => rw [← sum_homogeneousComponent q, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_monomial,
      w032387 (homogeneousComponent_isHomogeneous i q), mul_comm]
  have := congrArg (Polynomial.coeff · n) e
  simpa [Polynomial.coeff_monomial, Nat.lt_succ_iff, not_lt.1 hn] using this

theorem w002266 {S : Type} [CommRing S] (e : R →+* S) (n : ℕ)
    (q : MvPolynomial σ R) :
    map e (homogeneousComponent n q) = homogeneousComponent n (map e q) := by
  ext d
  simp only [coeff_map, coeff_homogeneousComponent]
  split_ifs <;> simp

theorem w897346 [Finite σ] {A : Ideal (MvPolynomial σ ℂ)}
    {q : MvPolynomial σ ℂ}
    (h : ∀ z : σ → ℂ, (∀ j ∈ A, eval z j = 0) → eval z q = 0) : q ∈ A.radical := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
  exact h

theorem w061460 [Finite κ] {Ω : Type} [Field Ω] [Algebra R Ω]
    (ev : R →+* ℂ)
    (w000881 : Function.Surjective ev) (φ : MvPolynomial κ R →ₐ[R] Ω) {k₀ : κ} (h₀ : φ (X k₀) = 1)
    (A : Ideal (MvPolynomial κ R)) (hA : ∀ j ∈ A, ∀ n, φ (homogeneousComponent n j) = 0)
    (hz : ∀ y : κ → ℂ, (∀ j ∈ A, eval₂ ev y j = 0) → y k₀ = 0 → y = 0) :
    ∃ a, ev a ≠ 0 ∧ ∀ k, IsIntegral R (a • φ (X k)) := by
  classical
  have sj := map_surjective (σ := κ) ev w000881
  obtain ⟨M, hM⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := idealOfVars κ ℂ)
    (J := A.map (map ev) ⊔ Ideal.span {X k₀}) (Ideal.span_le.2 (by
      rintro _ ⟨k, rfl⟩
      refine w897346 fun y hy => ?_
      rw [hz y (fun j hj => (eval₂_eq_eval_map _ _ _).trans
        (hy _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hj))))
        (by simpa using hy _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))), eval_X,
        Pi.zero_apply])) (idealOfVars_fg _ _)
  let N : ℕ → Submodule R Ω := fun n => (homogeneousSubmodule κ R n).map φ.toLinearMap
  have fg : ∀ n, (N n).FG := fun n => (homogeneousSubmodule_fg κ R n).map _
  have le : N (M + 1) ≤ N M ⊔ RingHom.ker ev • N (M + 1) := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨_, h1, _, h2, e⟩ := Submodule.mem_sup.1 (hM (Ideal.pow_le_pow_right M.le_succ
      ((mem_pow_idealOfVars_iff' _ (map ev p)).2 fun d hd =>
        (IsHomogeneous.map hp ev).coeff_eq_zero hd.ne)))
    obtain ⟨j, hj, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ sj).1 h1
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 h2
    obtain ⟨q, rfl⟩ := sj q
    have e1 : map ev (homogeneousComponent (M + 1) (p - j - q * X k₀)) = 0 := by
      rw [w002266, map_sub (map ev), map_sub (map ev), ← e, map_mul, map_X]
      simp
    have e2 : φ p = φ (homogeneousComponent (M + 1) (q * X k₀)) +
        φ (homogeneousComponent (M + 1) (p - j - q * X k₀)) := by
      simp only [map_sub, hA j hj, homogeneousComponent_eq_self hp]
      ring
    change φ p ∈ _
    rw [e2]
    refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
    · rw [← sum_homogeneousComponent q, Finset.sum_mul, map_sum, map_sum]
      refine sum_mem fun n _ => ?_
      rw [homogeneousComponent_of_mem
        ((homogeneousComponent_isHomogeneous n q).mul (isHomogeneous_X R k₀))]
      split_ifs with a
      · rw [map_mul, h₀, mul_one, ← Nat.succ_injective a]
        exact ⟨_, homogeneousComponent_mem _ _, rfl⟩
      · simp
    · have hh := homogeneousComponent_isHomogeneous (M + 1) (p - j - q * X k₀)
      generalize homogeneousComponent (M + 1) (p - j - q * X k₀) = r at e1 hh
      rw [r.as_sum, map_sum]
      refine sum_mem fun d hd => ?_
      rw [← mul_one (r.coeff d), ← smul_eq_mul, ← smul_monomial, map_smul]
      refine Submodule.smul_mem_smul ?_ ⟨_, isHomogeneous_monomial 1 (by_contra fun a =>
        mem_support_iff.1 hd (hh.coeff_eq_zero a)), rfl⟩
      simpa [coeff_map] using congrArg (·.coeff d) e1
  obtain ⟨a, a1, a2⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup (fg _) le_rfl le
  refine ⟨a, fun e => by simp [RingHom.mem_ker, e] at a1, fun k =>
    isIntegral_of_smul_mem_submodule (N M) (fun e => ?_) (fg M) _ ?_⟩
  · have : (1 : Ω) ∈ N M := ⟨_, isHomogeneous_X_pow k₀ M, by simp [h₀]⟩
    simp [e] at this
  · rintro _ ⟨p, hp, rfl⟩
    rw [smul_assoc]
    refine a2 (Submodule.smul_mem_pointwise_smul _ _ _ ⟨p * X k, hp.mul (isHomogeneous_X R k), ?_⟩)
    simp [mul_comm]

theorem w271551 [Finite κ] [Finite I] {Ω : Type} [Field Ω]
    [IsAlgClosed Ω] [CharZero Ω]
    (φ : MvPolynomial κ (MvPolynomial I ℂ) →+* Ω) {i₀ : I} (h₀ : φ (C (X i₀)) ≠ 0)
    (h : ∀ (x : I → ℂ) (y y' : κ → ℂ), x ≠ 0 → (∀ j, φ j = 0 → eval₂ (eval x) y j = 0) →
      (∀ j, φ j = 0 → eval₂ (eval x) y' j = 0) → y = y') (k : κ) :
    ∃ a b, φ (C b) ≠ 0 ∧ φ (C b) * φ (X k) = φ (C a) := by
  obtain ⟨n, hn⟩ :=
    w618520 1 (Subfield.closure (φ.comp C).range) (x := φ (X k)) fun s hs => by
    have hs' : ∀ r, s (φ (C r)) = φ (C r) := fun r => hs _ (Subfield.subset_closure ⟨r, rfl⟩)
    let ψ : MvPolynomial (I ⊕ κ ⊕ κ) ℂ →+* Ω := eval₂Hom ((φ.comp C).comp C)
      (Sum.elim (fun i => φ (C (X i))) (Sum.elim (fun l => φ (X l)) fun l => s (φ (X l))))
    let θ : (κ → κ ⊕ κ) → MvPolynomial κ (MvPolynomial I ℂ) →+* MvPolynomial (I ⊕ κ ⊕ κ) ℂ :=
      fun u => eval₂Hom (rename Sum.inl).toRingHom fun l => X (.inr (u l))
    have e1 : ψ.comp (θ .inl) = φ := ringHom_ext' (ringHom_ext (fun _ => by simp [ψ, θ])
      fun _ => by simp [ψ, θ]) fun _ => by simp [ψ, θ]
    have e2 : ψ.comp (θ .inr) = s.toRingHom.comp φ := ringHom_ext' (ringHom_ext
      (fun _ => by simp [ψ, θ, hs']) fun _ => by simp [ψ, θ, hs']) fun _ => by simp [ψ, θ]
    have w694113 : ∀ (z : I ⊕ κ ⊕ κ → ℂ) u, (eval z).comp (θ u) =
        eval₂Hom (eval fun i => z (.inl i)) fun l => z (.inr (u l)) := fun z u =>
      ringHom_ext' (ringHom_ext (fun _ => by simp [θ]) fun _ => by simp [θ]) fun _ => by simp [θ]
    have := w897346 (A := RingHom.ker ψ)
      (q := X (.inl i₀) * (X (.inr (.inr k)) - X (.inr (.inl k)))) fun z hz => by
        by_cases a : z (.inl i₀) = 0
        · simp [a]
        have := h (fun i => z (.inl i)) (fun l => z (.inr (.inl l))) (fun l => z (.inr (.inr l)))
          (fun e => a (congrFun e i₀))
          (fun j hj => (RingHom.congr_fun (w694113 z .inl) j).symm.trans
            (hz _ ((RingHom.congr_fun e1 j).trans hj)))
          fun j hj => (RingHom.congr_fun (w694113 z .inr) j).symm.trans
            (hz _ ((RingHom.congr_fun e2 j).trans (by simp [hj])))
        simp [congrFun this k]
    rw [(RingHom.ker_isPrime ψ).radical, RingHom.mem_ker] at this
    simpa [ψ, h₀, sub_eq_zero] using this
  rw [one_pow, pow_one, Subfield.mem_closure_iff, Subring.closure_eq] at hn
  obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, e⟩ := hn
  by_cases hb : φ (C b) = 0
  · exact ⟨0, 1, by simp, by simp [← e, hb]⟩
  · exact ⟨a, b, hb, by rw [← e]; exact mul_div_cancel₀ _ hb⟩

end w403962.w730781

end
