import P.M18148

set_option autoImplicit false
noncomputable section
open Filter Topology

namespace w675311.w677702
open Polynomial

theorem w107538 {S A : Type} [CommRing S] [CommRing A] (f : S →+* A) (φ : A →+* ℂ) (d : A → ℂ) (ad : ∀ x y, d (x + y) = d x + d y)
    (mu : ∀ x y, d (x * y) = φ x * d y + φ y * d x) (z : ∀ s, d (f s) = 0) (x : A) (q : S[X]) :
    d (q.eval₂ f x) = φ ((derivative q).eval₂ f x) * d x := by
  induction q using Polynomial.induction_on with
  | C a => simp [z]
  | add p q a b => rw [eval₂_add, ad, a, b, derivative_add, eval₂_add, map_add, add_mul]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, eval₂_mul_X, mu, ih, derivative_mul (f := C a * X ^ n), derivative_X, mul_one, eval₂_add, eval₂_mul_X, φ.map_add, φ.map_mul]
    ring

theorem v709014 {S E : Type} [CommRing S] [IsDomain S] [CharZero S] [CommRing E] [Algebra S E] (inj : Function.Injective (algebraMap S E)) {x : E}
    (n : ℕ) : ∀ q : S[X], q.natDegree < n → q ≠ 0 → aeval x q = 0 → ∃ q : S[X], aeval x q = 0 ∧ aeval x (derivative q) ≠ 0 := by
  induction n with
  | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro q l q0 e
    have d0 : q.natDegree ≠ 0 := fun d => q0 (by
      rw [eq_C_of_natDegree_eq_zero d] at e ⊢
      rw [inj ((aeval_C x _).symm.trans (e.trans (map_zero _).symm)), C_0])
    by_cases h : aeval x (derivative q) = 0
    · exact ih _ ((natDegree_derivative_lt d0).trans_le (Nat.le_of_lt_succ l)) (fun z => d0 (natDegree_eq_zero_of_derivative_eq_zero z)) h
    · exact ⟨q, e, h⟩

variable {k E : Type} [Field k] [Field E] [Algebra k E] {A A' : Subalgebra k E}

theorem den (h : A ≤ A') {t : A} (t0 : (t : E) ≠ 0) (e : A' = Algebra.adjoin k (insert (t : E)⁻¹ (A : Set E))) (x : A') :
    ∃ (n : ℕ) (a : A), x * Subalgebra.inclusion h t ^ n = Subalgebra.inclusion h a := by
  have : ∀ y ∈ Algebra.adjoin k (insert (t : E)⁻¹ (A : Set E)), ∃ n : ℕ, y * t ^ n ∈ A := fun y m => by
    induction m using Algebra.adjoin_induction with
    | mem y m =>
      rcases m with rfl | m
      · exact ⟨1, by rw [pow_one, inv_mul_cancel₀ t0]; exact one_mem A⟩
      · exact ⟨0, by rwa [pow_zero, mul_one]⟩
    | algebraMap c => exact ⟨0, by rw [pow_zero, mul_one]; exact A.algebraMap_mem c⟩
    | add x y _ _ a b =>
      obtain ⟨n, a⟩ := a
      obtain ⟨m, b⟩ := b
      exact ⟨n + m, by convert add_mem (mul_mem a (pow_mem t.2 m)) (mul_mem b (pow_mem t.2 n)) using 1; ring⟩
    | mul x y _ _ a b =>
      obtain ⟨n, a⟩ := a
      obtain ⟨m, b⟩ := b
      exact ⟨n + m, by convert mul_mem a b using 1; ring⟩
  obtain ⟨n, m⟩ := this x (e.le x.2)
  exact ⟨n, ⟨_, m⟩, Subtype.ext rfl⟩

theorem v791575 (h : A ≤ A') {t : A} (t0 : (t : E) ≠ 0) (e : A' = Algebra.adjoin k (insert (t : E)⁻¹ (A : Set E))) : IsUnit (Subalgebra.inclusion h t) :=
  .of_mul_eq_one ⟨(t : E)⁻¹, e.ge (Algebra.subset_adjoin (Set.mem_insert _ _))⟩ (Subtype.ext (mul_inv_cancel₀ t0))

theorem ext [Algebra k ℂ] (h : A ≤ A') {t : A} (t0 : (t : E) ≠ 0) (e : A' = Algebra.adjoin k (insert (t : E)⁻¹ (A : Set E))) (φ : A →ₐ[k] ℂ) (n : φ t ≠ 0) :
    ∃ φ' : A' →ₐ[k] ℂ, φ'.comp (Subalgebra.inclusion h) = φ := by
  letI : Algebra A A' := (Subalgebra.inclusion h).toRingHom.toAlgebra
  have : IsLocalization.Away t A' := .mk t (v791575 h t0 e) (den h t0 e) fun a b c => ⟨0, by rw [Subalgebra.inclusion_injective h c]⟩
  have u : IsUnit (φ.toRingHom t) := .mk0 _ n
  have l := IsLocalization.Away.lift_eq (S := A') t u
  exact ⟨⟨IsLocalization.Away.lift t u, fun c => (l (algebraMap k A c)).trans (φ.commutes c)⟩, AlgHom.ext l⟩

end w675311.w677702

open w675311.w677702 MvPolynomial in
theorem w675311.w807341 : v119115 → w112353 → w742713 := by
  intro _ dp k E _ _ _ _ p m A τ δ₀ δ y hb hr hδ U Φ sh
  replace dp := dp k E p m A τ δ₀ δ y hb hr hδ
  obtain ⟨o, w464246, co⟩ := id sh
  refine ⟨fun w hw x v => ?_, fun Δ A' h w024994 e => ?_⟩
  · have : CharZero k := (algebraMap k ℂ).charZero
    have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
    obtain ⟨d, hd⟩ : ∃ d : (Fin p → ℂ) → A → ℂ, ∀ w x, d w x = fderiv ℂ (fun w' => Φ w' x) w v - ∑ a, v a * Φ w (δ a x) := ⟨_, fun _ _ => rfl⟩
    have ad : ∀ w ∈ U, ∀ x y, d w (x + y) = d w x + d w y := fun w hw x y => by
      simp only [hd, map_add, fderiv_fun_add (w464246 x w hw).differentiableAt (w464246 y w hw).differentiableAt, mul_add, Finset.sum_add_distrib,
        ContinuousLinearMap.add_apply]
      ring
    have mu : ∀ w ∈ U, ∀ x y, d w (x * y) = Φ w x * d w y + Φ w y * d w x := fun w hw x y => by
      simp only [hd, map_mul, map_add, fderiv_fun_mul (w464246 x w hw).differentiableAt (w464246 y w hw).differentiableAt, Derivation.leibniz, smul_eq_mul, mul_add,
        Finset.sum_add_distrib, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, mul_sub, Finset.mul_sum, mul_left_comm (v _)]
      ring
    have le : Algebra.adjoin k (Set.range fun i => (τ i : E)) ≤ A := Algebra.adjoin_le (Set.range_subset_iff.2 fun i => (τ i).2)
    have z : ∀ w ∈ U, ∀ s, d w (Subalgebra.inclusion le s) = 0 := by
      rintro w hw ⟨s, ms⟩
      induction ms using Algebra.adjoin_induction with
      | mem s ms =>
        obtain ⟨i, rfl⟩ := ms
        have e1 : (fun w' => Φ w' (τ i)) =ᶠ[𝓝 w] ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) i := eventually_of_mem (o.mem_nhds hw) fun w' h => co w' h i
        have e2 : ∀ a, δ a (τ i) = if a = i then 1 else 0 := fun a => Subtype.ext (by rw [hδ, hb.dual]; split_ifs <;> rfl)
        show d w (τ i) = 0
        rw [hd, e1.fderiv_eq, ContinuousLinearMap.fderiv]
        simp [e2, apply_ite (Φ w)]
      | algebraMap c =>
        show d w (algebraMap k A c) = 0
        simp [hd]
      | add s s' ms ms' a b => exact (ad w hw ⟨s, le ms⟩ ⟨s', le ms'⟩).trans ((congrArg₂ _ a b).trans (add_zero _))
      | mul s s' ms ms' a b =>
        refine (mu w hw ⟨s, le ms⟩ ⟨s', le ms'⟩).trans ?_
        rw [show d w ⟨s, le ms⟩ = 0 from a, show d w ⟨s', le ms'⟩ = 0 from b, mul_zero, mul_zero, add_zero]
    obtain ⟨q, q0, e⟩ := hb.basis.isAlgebraic.1 (x : E)
    obtain ⟨q, e, n⟩ := v709014 Subtype.val_injective _ q (Nat.lt_succ_self _) q0 e
    have up : ∀ q : Polynomial _, ((q.eval₂ (Subalgebra.inclusion le).toRingHom x : A) : E) = Polynomial.aeval (x : E) q := fun q =>
      Polynomial.hom_eval₂ q (Subalgebra.inclusion le).toRingHom A.val.toRingHom x
    have fr := (dp _ fun h => n ((up _).symm.trans (congrArg Subtype.val h))).2 U Φ sh w hw
    have c : ContinuousAt (d · x) w := by
      simp only [hd]
      exact ((w464246 x w hw).fderiv.continuousAt.clm_apply continuousAt_const).sub
        (Finset.analyticAt_fun_sum Finset.univ fun a _ => analyticAt_const.fun_mul (w464246 (δ a x) w hw)).continuousAt
    rw [← sub_eq_zero, ← hd]
    refine tendsto_nhds_unique_of_frequently_eq c tendsto_const_nhds ((fr.and_eventually (o.mem_nhds hw)).mono fun w' h => ?_)
    have := w107538 (Subalgebra.inclusion le).toRingHom (Φ w').toRingHom (d w') (ad w' h.2) (mu w' h.2) (z w' h.2) x q
    rw [show q.eval₂ (Subalgebra.inclusion le).toRingHom x = Subalgebra.inclusion le 0 from Subtype.ext ((up q).trans e), z w' h.2] at this
    exact (mul_eq_zero.1 this.symm).resolve_left h.1
  obtain ⟨t, ht⟩ : ∃ t : A, t = aeval τ Δ := ⟨_, rfl⟩
  have ev : ∀ {B : Type} [CommRing B] [Algebra k B] (f : A →ₐ[k] B), aeval (fun i => f (τ i)) Δ = f t := fun f => by rw [ht, comp_aeval_apply]
  have e1 : aeval (fun i => (τ i : E)) Δ = t := ev A.val
  have t0 : (t : E) ≠ 0 := fun z => w024994 (hb.basis.1 ((e1.trans z).trans (map_zero _).symm))
  rw [e1] at e
  have nz : ∀ φ : A' →ₐ[k] ℂ, φ (Subalgebra.inclusion h t) ≠ 0 := fun φ => ((v791575 h t0 e).map φ).ne_zero
  have w357546 : ∀ x : A', ∃ (n : ℕ) (a : A), ∀ φ : A' →ₐ[k] ℂ, φ x = φ.comp (Subalgebra.inclusion h) a / φ.comp (Subalgebra.inclusion h) t ^ n := fun x => by
    obtain ⟨n, a, b⟩ := den h t0 e x
    exact ⟨n, a, fun φ => eq_div_of_mul_eq (pow_ne_zero n (nz φ)) (by rw [AlgHom.comp_apply, AlgHom.comp_apply, ← b, map_mul, map_pow])⟩
  refine ⟨fun φ φ' => ⟨(ev (φ.comp (Subalgebra.inclusion h))).trans_ne (nz φ), fun c => AlgHom.ext fun x => ?_⟩, ?_⟩
  · obtain ⟨n, a, b⟩ := w357546 x
    rw [b, b, c]
  have : Nonempty (A' →ₐ[k] ℂ) := (dp t fun z => t0 (congrArg Subtype.val z)).1.elim fun φ n => (w677702.ext h t0 e φ n).nonempty
  choose! F hF using w677702.ext h t0 e
  have e2 : ∀ w ∈ U, Φ w t = aeval w Δ := fun w hw => (ev (Φ w)).symm.trans (congrArg (aeval · Δ) (funext (co w hw)))
  have w456038 : ∀ w ∈ U, aeval w Δ ≠ 0 → (F (Φ w)).comp (Subalgebra.inclusion h) = Φ w := fun w hw n => hF _ ((e2 w hw).trans_ne n)
  have o' : IsOpen {w ∈ U | aeval w Δ ≠ 0} := by
    convert (w464246 t).continuousOn.isOpen_inter_preimage o (isOpen_ne (x := 0)) using 1
    exact Set.ext fun w => and_congr_right fun hw => by rw [← e2 w hw]; rfl
  refine ⟨fun w => F (Φ w), ⟨o', fun x => ?_, fun w hw i => (AlgHom.congr_fun (w456038 w hw.1 hw.2) (τ i)).trans (co w hw.1 i)⟩, w456038⟩
  obtain ⟨n, a, b⟩ := w357546 x
  refine AnalyticOnNhd.congr o' (f := fun w => Φ w a / Φ w t ^ n) (fun w hw => (w464246 a w hw.1).fun_div ((w464246 t w hw.1).fun_pow n)
    (pow_ne_zero n ((e2 w hw.1).trans_ne hw.2))) fun w hw => ?_
  show _ = F (Φ w) x
  rw [b, w456038 w hw.1 hw.2]
