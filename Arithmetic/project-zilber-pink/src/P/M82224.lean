import P.M74626

set_option autoImplicit false
noncomputable section
namespace w581521.w167885.w318617
open Polynomial TensorProduct Function

variable {R A Q : Type} [CommRing R] [CommRing A] [CommRing Q]

theorem v767815 {n : Type} [IsDomain A] [Algebra R A] [Fintype n] [DecidableEq n] (M : Matrix n n A) (h : IsIntegral R M) :
    IsIntegral R M.trace := by
  let Ω := AlgebraicClosure (FractionRing A)
  let f : A →ₐ[R] Ω := IsScalarTower.toAlgHom R A Ω
  rw [← isIntegral_algHom_iff f ((algebraMap (FractionRing A) Ω).injective.comp (IsFractionRing.injective A _)), AddMonoidHom.map_trace f,
    Matrix.trace_eq_sum_roots_charpoly]
  refine IsIntegral.multiset_sum fun μ u => ?_
  obtain ⟨P, m, e⟩ := h.map f.mapMatrix
  have := spectrum.subset_polynomial_aeval (f.mapMatrix M) (P.map (algebraMap R Ω))
    ⟨μ, Matrix.mem_spectrum_iff_isRoot_charpoly.2 (isRoot_of_mem_roots u), rfl⟩
  rw [aeval_map_algebraMap, aeval_def, e, spectrum.mem_iff, sub_zero] at this
  exact ⟨P, m, by_contra fun z => this ((Ne.isUnit (by simpa only [eval_map] using z)).map _)⟩

theorem v159054 [IsDomain A] [Algebra R A] [Algebra A Q] [Algebra R Q] [IsScalarTower R A Q] [Algebra.Etale A Q] [Module.Finite A Q] :
    ∃ (τ : Q →ₗ[A] A) (s : Finset (Q × Q)), (∀ b, ∑ j ∈ s, τ (b * j.1) • j.2 = b) ∧ ∀ b, IsIntegral R b → IsIntegral R (τ b) := by
  have : Module.FinitePresentation A Q := .of_finite_of_finitePresentation A Q
  have : Module.Projective A Q := Module.Flat.projective_of_finitePresentation
  obtain ⟨n, f, g, -, -, e⟩ := Module.Finite.exists_comp_eq_id_of_projective A Q
  obtain ⟨x, hx⟩ : ∃ x : Fin n → Q, ∀ c, ∑ k, g c k • x k = c :=
    ⟨_, fun c => (LinearMap.pi_apply_eq_sum_univ f (g c)).symm.trans (LinearMap.congr_fun e c)⟩
  let M : Q →ₗ[A] Matrix (Fin n) (Fin n) A := ⟨⟨fun b => .of fun i k => g (b * x k) i, fun a b => by ext; simp [add_mul]⟩,
    fun a b => by ext; simp⟩
  have m : ∀ b c, M b * M c = M (b * c) := fun b c => Matrix.ext fun i l => by
    show ∑ k, g (b * x k) i * g (c * x l) k = g (b * c * x l) i
    conv_rhs => rw [mul_assoc, ← hx (c * x l), Finset.mul_sum, map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_smul_comm, map_smul, mul_comm]; rfl
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset (Algebra.FormallyUnramified.elem A Q)
  have w456038 : ∑ j ∈ s, j.1 * j.2 = 1 := by simpa [hs] using Algebra.FormallyUnramified.lmul_elem (R := A) (S := Q)
  have w475049 : ∀ i b, ∑ j ∈ s, g j.1 i • (b * j.2) = ∑ j ∈ s, g (b * j.1) i • j.2 := fun i b => by
    simpa [hs, Finset.mul_sum] using congrArg (fun t => TensorProduct.lid A Q ((LinearMap.proj i ∘ₗ g).rTensor Q t))
      (Algebra.FormallyUnramified.one_tmul_mul_elem (R := A) b)
  refine ⟨Matrix.traceLinearMap _ A A ∘ₗ M, s, fun b => ?_, fun b ⟨P, p1, p2⟩ => v767815 (M b) ⟨P * X, p1.mul monic_X, ?_⟩⟩
  · show ∑ j ∈ s, (∑ i, g (b * j.1 * x i) i) • j.2 = b
    simp only [Finset.sum_smul, mul_right_comm b _ (x _)]
    rw [Finset.sum_comm]
    simp only [← w475049]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← mul_smul_comm _ b, ← Finset.mul_sum]
    simp only [← smul_mul_assoc, ← Finset.sum_mul, hx, w456038, mul_one]
  · have : ∀ (P : R[X]) c, aeval (M b) P * M c = M (aeval b P * c) := fun P => by
      induction P using Polynomial.induction_on with
      | C a => intro c; rw [aeval_C, aeval_C, ← Algebra.smul_def, ← Algebra.smul_def, LinearMap.map_smul_of_tower]
      | add p q u v => intro c; simp only [map_add, add_mul, u, v]
      | monomial n a u => intro c; simp only [pow_succ, ← mul_assoc, map_mul _ _ X, aeval_X]; rw [mul_assoc, m, u, ← mul_assoc]
    rw [← aeval_def, map_mul, aeval_X, this, aeval_def, p2, zero_mul, map_zero]

variable (π : R)
theorem w853816 [IsNoetherianRing (R ⧸ Ideal.span {π})] (m : ℕ) : ∀ (X : Type) [AddCommGroup X] [Module R X] [Module.Finite R X],
    (∀ x : X, π ^ m • x = 0) → IsNoetherian R X := by
  induction m with
  | zero =>
    intro X _ _ _ h
    have : Subsingleton X := subsingleton_of_forall_eq 0 fun x => by simpa using h x
    infer_instance
  | succ m ih =>
    intro X _ _ _ h
    refine (isNoetherian_iff_submodule_quotient (LinearMap.range (LinearMap.lsmul R X π))).2 ⟨ih _ ?_, ?_⟩
    · rintro ⟨_, x, rfl⟩
      exact Subtype.ext (by simpa [pow_succ, mul_smul] using h x)
    have t : Module.IsTorsionBySet R (X ⧸ LinearMap.range (LinearMap.lsmul R X π)) (Ideal.span {π}) :=
      (Module.isTorsionBySet_span_singleton_iff π).2 fun x => by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        exact (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩
    let := t.module
    have := t.isScalarTower (S := R)
    have := Module.Finite.of_restrictScalars_finite R (R ⧸ Ideal.span {π}) (X ⧸ LinearMap.range (LinearMap.lsmul R X π))
    exact (LinearMap.isNoetherian_iff_of_bijective t.semilinearMap bijective_id).2 inferInstance
theorem v704198 [IsNoetherianRing (R ⧸ Ideal.span {π})] {X : Type} [AddCommGroup X] [Module R X] {B C : Submodule R X} (c : C.FG)
    (l : B ≤ C) (h : ∀ x, ∃ n : ℕ, π ^ n • x ∈ B) : B.FG := by
  choose n h using h
  obtain ⟨m, k⟩ : ∃ m : ℕ, C.map (LinearMap.lsmul R X (π ^ m)) ≤ B := by
    obtain ⟨s, rfl⟩ := c
    refine ⟨s.sup n, Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 fun x u => ?_)⟩
    obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le' (Finset.le_sup (f := n) u)
    show π ^ _ • x ∈ B
    rw [e, pow_add, mul_smul]
    exact B.smul_mem _ (h x)
  refine Submodule.fg_of_fg_map_of_fg_inf_ker (C.map (LinearMap.lsmul R X (π ^ m))).mkQ ?_ (by
    rw [Submodule.ker_mkQ, inf_eq_right.2 k]; exact c.map _)
  have := Module.Finite.iff_fg.2 (c.map (C.map (LinearMap.lsmul R X (π ^ m))).mkQ)
  refine isNoetherian_submodule.1 (w853816 π m _ ?_) _ (Submodule.map_mono l)
  rintro ⟨_, x, u, rfl⟩
  exact Subtype.ext ((Submodule.Quotient.mk_eq_zero _).2 ⟨x, u, rfl⟩)

variable [IsDomain A] [Algebra R A] [IsLocalization.Away π A] [(Ideal.span {π}).IsPrime] (j : Injective (algebraMap R A))
include π j
theorem v510590 {a : A} (h : IsIntegral R a) : ∃ r, algebraMap R A r = a := by
  obtain ⟨q, -, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := integralClosure R A) (Ideal.span {π})
    fun r u => by rw [(injective_iff_map_eq_zero _).1 j r (congrArg Subtype.val u)]; exact zero_mem _
  obtain ⟨n, r, k⟩ := IsLocalization.Away.surj π a
  induction n generalizing r with
  | zero => exact ⟨r, by simpa using k.symm⟩
  | succ n ih =>
    obtain ⟨c, rfl⟩ : π ∣ r := by
      rw [← Ideal.mem_span_singleton, ← e, Ideal.mem_comap, show algebraMap R (integralClosure R A) r =
        ⟨a, h⟩ * algebraMap R _ π ^ (n + 1) from Subtype.ext k.symm]
      exact q.mul_mem_left _ (q.pow_mem_of_mem (e.ge (Ideal.mem_span_singleton_self π)) _ n.succ_pos)
    exact ih c ((IsLocalization.Away.algebraMap_isUnit (S := A) π).mul_left_cancel (by rw [← map_mul, ← k]; ring))
variable [Algebra A Q] [Algebra R Q] [IsScalarTower R A Q] [Module.Finite A Q]
omit [IsDomain A] [(Ideal.span {π}).IsPrime] j in
include A in
theorem den (q : Q) : ∃ n : ℕ, IsIntegral R (π ^ n • q) :=
  let ⟨⟨_, n, rfl⟩, h⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (Rₘ := A) (.powers π) q (.of_finite A q)
  ⟨n, h⟩
theorem fin [Algebra.Etale A Q] [IsNoetherianRing (R ⧸ Ideal.span {π})] : Module.Finite R (integralClosure R Q) := by
  classical
  obtain ⟨τ, s, h1, h2⟩ := v159054 (R := R) (A := A) (Q := Q)
  choose n h using den (A := A) (Q := Q) π
  refine Module.Finite.iff_fg (N := (integralClosure R Q).toSubmodule).2 (v704198 π
    ⟨s.image fun i => IsLocalization.Away.invSelf (S := A) π ^ n i.1 • i.2, rfl⟩ (fun b u => ?_) fun x => ⟨_, h x⟩)
  rw [← h1 b]
  refine sum_mem fun i v => ?_
  obtain ⟨r, e⟩ := v510590 π j (h2 _ (IsIntegral.mul u (h i.1)))
  convert Submodule.smul_mem _ r (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ v))) using 1
  rw [← algebraMap_smul A r, e, mul_smul_comm, ← algebraMap_smul A (π ^ _), map_smul, smul_smul, smul_eq_mul, mul_right_comm, map_pow,
    ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, one_mul]

omit π j in
theorem w465250 : w539235 := by
  intro p R Q _ _ _ μ w510753 d n w368920 w379032
  let := μ.toAlgebra
  let := (μ.comp (algebraMap R _)).toAlgebra
  have : IsScalarTower R (Localization.Away (p : R)) Q := .of_algebraMap_eq' rfl
  have : Algebra.Etale (Localization.Away (p : R)) Q := w368920
  have : Module.Finite (Localization.Away (p : R)) Q := w379032
  have := (Ideal.Quotient.isDomain_iff_prime _).1 d
  have z := powers_le_nonZeroDivisors_of_noZeroDivisors w510753.ne_zero
  have := IsLocalization.isDomain_localization z
  have f := fin (Q := Q) (p : R) (IsLocalization.injective (Localization.Away (p : R)) z)
  have l : IsLocalization.Away (algebraMap R (integralClosure R Q) p) Q := .mk _
    ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : R)) (p : R)).map μ) (fun q => by
      obtain ⟨n, h⟩ := den (A := Localization.Away (p : R)) (p : R) q
      exact ⟨n, ⟨_, h⟩, by rw [mul_comm, ← map_pow, ← map_pow, ← Algebra.smul_def, algebraMap_smul]; rfl⟩)
    fun _ _ e => ⟨0, by rw [Subtype.ext e]⟩
  let e := IsLocalization.algEquiv (.powers (algebraMap R (integralClosure R Q) p)) Q
    (Localization.Away (algebraMap R (integralClosure R Q) p))
  have c : IsIntegrallyClosedIn (integralClosure R Q) _ := e.isIntegrallyClosedIn.1 (isIntegrallyClosedIn_iff.2
    ⟨Subtype.val_injective, fun {x} u => ⟨⟨x, isIntegral_trans x u⟩, rfl⟩⟩)
  have t : (Localization.awayMap (algebraMap R (integralClosure R Q)) p).Etale := by
    rw [show Localization.awayMap (algebraMap R (integralClosure R Q)) p = e.toRingEquiv.toRingHom.comp μ from
      IsLocalization.ringHom_ext (.powers (p : R)) ((IsLocalization.map_comp _).trans (RingHom.ext fun a => (e.commutes _).symm))]
    exact RingHom.Etale.stableUnderComposition _ _ w368920 (.of_bijective e.bijective)
  clear e
  rw [map_natCast] at c l
  exact ⟨(integralClosure R Q).toSubring, algebraMap R (integralClosure R Q), rfl, (RingHom.finite_algebraMap.2 f :), t, c, l⟩

end w581521.w167885.w318617
