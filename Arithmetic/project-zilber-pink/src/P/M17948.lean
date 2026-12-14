import P.M67528

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w248003.w534253
open Module Module.End Finset Complex LieAlgebra Polynomial LieSubalgebra LieModule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤] {g σ : End ℂ 𝔤} {x y : 𝔤} {ζ : ℂ} {m : ℕ}

theorem v857391 {γ : ℂ → End ℂ 𝔤} (h : γ ∈ w707904 𝔤) (l : ∀ z, w024037 (γ z)) (C : Submodule ℂ 𝔤) (q : ∀ c ∈ C, ∃ q : ℂ[X], ad ℂ 𝔤 c = aeval (γ 0) q * γ 0)
    (nd : ∀ v ∈ C, (∀ c ∈ C, killingForm ℂ 𝔤 c v = 0) → v = 0) : finrank ℂ C ≤ finrank ℂ (γ 1 - 1).ker := by
  choose q hq using fun i => q _ (finBasis ℂ C i).2
  obtain ⟨F, hF⟩ : ∃ F : ℂ → 𝔤 →ₗ[ℂ] _ → ℂ, ∀ z v i, F z v i = LinearMap.trace ℂ 𝔤 (aeval (γ z) (q i) * γ z * ad ℂ 𝔤 v) :=
    ⟨fun z => .pi fun i => LinearMap.trace ℂ 𝔤 ∘ₗ LinearMap.mulLeft ℂ (aeval (γ z) (q i) * γ z) ∘ₗ (ad ℂ 𝔤).toLinearMap, fun _ _ _ => rfl⟩
  obtain ⟨D, c⟩ := (γ 1 - 1).ker.exists_isCompl
  obtain ⟨δ, d1, d2, d3⟩ := w516521 (A := fun z => F z ∘ₗ C.subtype) (z₀ := 0) (fun v φ =>
    φ.toContinuousLinearMap.differentiable.comp (differentiable_pi.2 fun i => by
      have := w002954 (mul_mem (Algebra.adjoin_le (Set.singleton_subset_iff.2 h) (aeval_mem_adjoin_singleton ℂ γ (p := q i))) h)
        (LinearMap.trace ℂ 𝔤 ∘ₗ LinearMap.mulRight ℂ (ad ℂ 𝔤 v))
      have e : ∀ z, aeval γ (q i) z = aeval (γ z) (q i) := fun z => (aeval_algHom_apply (Pi.evalAlgHom ℂ (fun _ => End ℂ 𝔤) z) γ (q i)).symm
      simpa only [LinearMap.comp_apply, hF, Pi.mul_apply, e, LinearMap.mulRight_apply, Submodule.subtype_apply] using this))
    (LinearMap.ker_eq_bot'.2 fun v e => Subtype.ext (nd v v.2 fun c m => LinearMap.congr_fun ((finBasis ℂ C).ext
      (f₁ := (killingForm ℂ 𝔤).flip v ∘ₗ C.subtype) (f₂ := 0) fun i => by
        have := (hF 0 v i).symm.trans (congrFun e i)
        rwa [← hq] at this) ⟨c, m⟩))
  obtain ⟨δ', e1, e2, w694113⟩ := w516521 (A := fun z => (γ z - 1) ∘ₗ D.subtype) (z₀ := 1)
    (fun v φ => w002954 (sub_mem h (one_mem _)) (φ ∘ₗ LinearMap.applyₗ v.1))
    (LinearMap.ker_eq_bot'.2 fun v e => Subtype.ext (Submodule.disjoint_def.1 c.1 _ (LinearMap.mem_ker.2 e) v.2))
  obtain ⟨z, n⟩ : ∃ z, δ z * δ' z ≠ 0 := not_forall.1 fun a => (AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero (fun z _ => d1.analyticAt z)
    (fun z _ => e1.analyticAt z) (fun z _ => a z) isPreconnected_univ).elim (fun a => d2 (a 0 trivial)) fun a => e2 (a 1 trivial)
  have k := LinearMap.finrank_le_finrank_of_injective (f := C.subtype.coprod ((γ z - 1) ∘ₗ D.subtype))
    ((injective_iff_map_eq_zero _).2 fun ⟨a, b⟩ e => by
      change a.1 + (γ z b - b) = 0 at e
      have u : F z (γ z b) = F z b := funext fun i => by
        rw [hF, hF, mul_assoc _ _ (ad ℂ 𝔤 b.1), l, ← mul_assoc, LinearMap.trace_mul_comm ℂ _ (γ z), ← mul_assoc]
        congr 2
        simpa using congrArg (aeval (γ z)) (mul_comm (q i) X)
      obtain rfl := d3 z (left_ne_zero_of_mul n) a (by simpa [u] using congrArg (F z) e)
      obtain rfl := w694113 z (right_ne_zero_of_mul n) b ((zero_add _).symm.trans e)
      rfl)
  rw [finrank_prod, ← Submodule.finrank_add_eq_of_isCompl c] at k
  omega
theorem w723568 (P : LieSubalgebra ℂ 𝔤) : ∃ b ∈ P, ∀ x ∈ P, x ∈ engel ℂ b → engel ℂ b ≤ engel ℂ x := by
  obtain ⟨_, ⟨b, m, rfl⟩, k⟩ := (measure fun E : LieSubalgebra ℂ 𝔤 => finrank ℂ E.toSubmodule).wf.has_min (engel ℂ '' P) ⟨_, 0, zero_mem _, rfl⟩
  refine ⟨b, m, fun x a a' => engel_isBot_of_isMin (Cardinal.natCast_le_aleph0.trans (Cardinal.aleph0_le_mk ℂ)) (P ⊓ engel ℂ b)
    ⟨_, b, ⟨m, self_mem_engel ℂ b⟩, rfl⟩ inf_le_right ?_ ⟨_, x, ⟨a, a'⟩, rfl⟩⟩
  rintro ⟨_, y, c, rfl⟩ d
  exact (Submodule.eq_of_le_of_finrank_le (S₁ := (engel ℂ y).toSubmodule) d (not_lt.1 (k _ ⟨y, c.1, rfl⟩))).ge
theorem w232229 : y ∈ engel ℂ x ↔ y ∈ (ad ℂ 𝔤 x).maxGenEigenspace 0 := by simp [mem_engel_iff, mem_maxGenEigenspace]
theorem w433166 {h : 𝔤} (l : w024037 σ) (z : ζ ≠ 0) : ∃ W : LieSubalgebra ℂ 𝔤,
    W.toSubmodule = ⨆ k : ℤ, (ad ℂ 𝔤 h).eigenspace k ⊓ σ.eigenspace (ζ ^ k) := by
  refine ⟨⟨_, fun {x y} a b => ?_⟩, rfl⟩
  induction a using Submodule.iSup_induction' with
  | zero => rw [zero_lie]; exact Submodule.zero_mem _
  | add _ _ _ _ p q => rw [add_lie]; exact Submodule.add_mem _ p q
  | mem i x a =>
    induction b using Submodule.iSup_induction' with
    | zero => rw [lie_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ p q => rw [lie_add]; exact Submodule.add_mem _ p q
    | mem j y b =>
      simp only [Submodule.mem_inf, mem_eigenspace_iff, ad_apply] at a b
      refine Submodule.mem_iSup_of_mem (i + j) ⟨mem_eigenspace_iff.2 ?_, mem_eigenspace_iff.2 ?_⟩
      · rw [ad_apply, leibniz_lie, a.1, b.1, smul_lie, lie_smul, Int.cast_add, add_smul]
      · rw [l.w059037, a.2, b.2, smul_lie, lie_smul, smul_smul, zpow_add₀ z]

variable [IsKilling ℂ 𝔤]
section
variable (C : LieSubalgebra ℂ 𝔤) [C.IsCartanSubalgebra]
theorem w225302 (h : g ∈ w775528 𝔤) : finrank ℂ C.toSubmodule ≤ finrank ℂ (g - 1).ker := by
  classical
  obtain ⟨γ, a, b, rfl, l⟩ := h
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun p : {p : Weight ℂ C 𝔤 × Weight ℂ C 𝔤 // p.1 ≠ p.2} =>
    LinearMap.eqLocus (Weight.toLinear ℂ C 𝔤 p.1.1) (Weight.toLinear ℂ C 𝔤 p.1.2)) fun p e => p.2 (Weight.ext fun x => e.ge (Submodule.mem_top (x := x)))
  obtain ⟨s, hs⟩ := v709014 _ (Set.finite_range fun χ : Weight ℂ C 𝔤 => χ x)
  have inj : Function.Injective fun χ : Weight ℂ C 𝔤 => exp (s * χ x) := fun χ χ' e => by_contra fun n =>
    hx ⟨(χ, χ'), n⟩ (hs ⟨χ, rfl⟩ ⟨χ', rfl⟩ e)
  have := v857391 (γ := γ * fun z => Φ (ad ℂ 𝔤 x) fun μ => exp ((1 - z) * (s * μ))) (mul_mem a (w022332 _ _ fun μ => by fun_prop))
    (fun z => (l z).mul ((w553162 _).w168457 fun μ ν _ _ => by rw [mul_add, mul_add, exp_add])) C.toSubmodule (fun c m =>
      ⟨Lagrange.interpolate univ (fun χ : Weight ℂ C 𝔤 => exp (s * χ x)) fun χ => χ ⟨c, m⟩ / exp (s * χ x), ?_⟩) fun v m e =>
      congrArg Subtype.val ((IsKilling.traceForm_cartan_nondegenerate ℂ 𝔤 C).2 ⟨v, m⟩ fun c => e c c.2)
  · rwa [Pi.mul_apply, w556405 fun _ _ => by simp, mul_one] at this
  refine LinearMap.ext fun v => ?_
  have t := congrArg LieSubmodule.toSubmodule (iSup_genWeightSpace_eq_top' ℂ C 𝔤)
  rw [LieSubmodule.iSup_toSubmodule] at t
  refine (t.ge.trans (iSup_le (a := LinearMap.eqLocus _ _) fun χ v m' => ?_)) (Submodule.mem_top (x := v))
  have e := w645933 (T := ad ℂ 𝔤 x) (fun μ => exp (s * μ)) (IsKilling.lie_eq_smul_of_mem_rootSpace m' x)
  simp only [LinearMap.mem_eqLocus, Pi.mul_apply, b, one_mul, sub_zero, mul_apply]
  rw [e, map_smul, aeval_apply_of_mem_apply_eq_smul e, Lagrange.eval_interpolate_at_node _ inj.injOn (mem_univ χ), smul_smul,
    mul_div_cancel₀ _ (exp_ne_zero _)]
  exact IsKilling.lie_eq_smul_of_mem_rootSpace m' ⟨c, m⟩
theorem w772817 (l : w024037 σ) (m0 : 0 < m) (z : IsPrimitiveRoot ζ m) (o : σ ^ m = 1) (f : ∀ c ∈ C, σ c = c) :
    ∃ h, ⨆ k : ℤ, (ad ℂ 𝔤 h).eigenspace k ⊓ σ.eigenspace (ζ ^ k) = ⊤ := by
  haveI : NeZero m := ⟨m0.ne'⟩
  obtain ⟨b⟩ := (IsKilling.rootSystem C).nonempty_base
  have nz := fun α : b.support => C.isNonZero_coe_root α.1
  choose H e f' t he hf using fun α => IsKilling.exists_isSl2Triple_of_weight_isNonZero (nz α)
  have sc : ∀ (α : Weight ℂ C 𝔤) v, α.IsNonZero → v ≠ 0 → v ∈ rootSpace C α → ∃ c : ℂ, c • v = σ v := fun α v a n p =>
    Submodule.mem_span_singleton.1 ((IsKilling.toSubmodule_rootSpace_eq_span α a v n p).le ((mem_genWeightSpace _ _ _).2 fun x => ⟨1, by
      have := congrArg σ (IsKilling.lie_eq_smul_of_mem_rootSpace p x)
      rw [map_smul, coe_bracket_of_module, l.w059037, f _ x.2] at this
      simpa [sub_eq_zero] using this⟩))
  have w525304 := fun α => (t α).h_eq_coroot (nz α) (he α) (hf α)
  have : ∀ α, ∃ k : ℤ, σ (e α) = ζ ^ k • e α ∧ σ (f' α) = ζ ^ (-k) • f' α := fun α => by
    obtain ⟨c, p⟩ := sc _ _ (nz α) (t α).e_ne_zero (he α)
    obtain ⟨c', q⟩ := sc _ _ (nz α).neg (t α).f_ne_zero (hf α)
    obtain ⟨k, -, rfl⟩ := z.eq_pow_of_pow_eq_one (ξ := c) (smul_left_injective ℂ (t α).e_ne_zero ((HasEigenvector.pow_apply
      ⟨mem_eigenspace_iff.2 p.symm, (t α).e_ne_zero⟩ m).symm.trans (by rw [o]; exact (one_smul _ _).symm)))
    have := l.w059037 (e α) (f' α)
    rw [← p, ← q, smul_lie, lie_smul, smul_smul, (t α).lie_e_f, f _ (w525304 α ▸ Subtype.mem _)] at this
    exact ⟨k, p.symm, by rw [← q, zpow_neg, zpow_natCast, inv_eq_of_mul_eq_one_right
      (smul_left_injective ℂ (t α).h_ne_zero (this.symm.trans (one_smul _ _).symm))]⟩
  choose k w456038 w475049 using this
  obtain ⟨h, hh⟩ := (evalEquiv ℂ C).surjective (b.toWeightBasis.constr ℂ fun α => (k α : ℂ))
  have v : ∀ α : b.support, α.1.1 h = k α := fun α => by
    have := LinearMap.congr_fun hh (b.toWeightBasis α)
    rw [Basis.constr_basis, b.toWeightBasis_apply] at this
    exact this
  obtain ⟨W, hW⟩ := w433166 (h := h.1) l (z.ne_zero m0.ne')
  refine ⟨h, hW ▸ congrArg LieSubalgebra.toSubmodule (top_unique ((lieSpan_range_union_eq_top_of_mem_rootSpace b e f'
    (fun α => w525304 α ▸ t α) he hf).ge.trans (lieSpan_le.2 ?_)))⟩
  rintro _ (⟨α, rfl⟩ | ⟨α, rfl⟩)
  · exact hW.ge (Submodule.mem_iSup_of_mem (k α) ⟨mem_eigenspace_iff.2 (v α ▸ IsKilling.lie_eq_smul_of_mem_rootSpace (he α) h),
      mem_eigenspace_iff.2 (w456038 α)⟩)
  · refine hW.ge (Submodule.mem_iSup_of_mem (-k α) ⟨mem_eigenspace_iff.2 ?_, mem_eigenspace_iff.2 (w475049 α)⟩)
    rw [Int.cast_neg, ← v]
    exact IsKilling.lie_eq_smul_of_mem_rootSpace (hf α) h
end
theorem w526568 (x : 𝔤) : ∃ s, Φ (ad ℂ 𝔤 x) (fun μ => μ) = ad ℂ 𝔤 s := by
  obtain ⟨s, e⟩ := LieDerivation.IsKilling.exists_eq_ad (R := ℂ) ⟨Φ (ad ℂ 𝔤 x) fun μ => μ, fun a b => by
    have := w307637 (ad ℂ 𝔤 x) (A := LinearMap.mulLeft ℂ (Φ (ad ℂ 𝔤 x) fun μ => μ) ∘ₗ (ad ℂ 𝔤).toLinearMap)
      (B := LinearMap.mulRight ℂ (Φ (ad ℂ 𝔤 x) fun μ => μ) ∘ₗ (ad ℂ 𝔤).toLinearMap + (ad ℂ 𝔤).toLinearMap ∘ₗ Φ (ad ℂ 𝔤 x) fun μ => μ)
      (fun μ ν _ _ a p b q => show Φ _ _ ⁅a, b⁆ = ⁅a, Φ _ _ b⁆ + ⁅Φ _ _ a, b⁆ by
        rw [w272691 _ p, w272691 _ q, w272691 _ (w553162 x μ ν a p b q), smul_lie, lie_smul, add_smul, add_comm]) a
    rw [sub_eq_add_neg, lie_skew]
    exact LinearMap.congr_fun this b⟩
  exact ⟨s, LinearMap.ext fun y => (DFunLike.congr_fun e y).symm.trans (by simp)⟩
theorem w450000 : ∀ x : 𝔤, killingForm ℂ 𝔤 x = 0 → x = 0 := LinearMap.ker_eq_bot'.1 (IsKilling.ker_killingForm_eq_bot ℂ 𝔤)
theorem v888293 (l : w024037 g) (e : g x = x) : Commute (ad ℂ 𝔤 x) g := ((l x).trans (by rw [e])).symm
theorem w481399 (l : w024037 g) (u : IsUnit g) (E : LieSubalgebra ℂ 𝔤) [LieRing.IsNilpotent E] (fx : ∀ x, x ∈ E ↔ g x = x)
    (nd : ∀ x ∈ E, (∀ y ∈ E, killingForm ℂ 𝔤 x y = 0) → x = 0) : ∀ x ∈ E, ∀ y ∈ engel ℂ x, ⁅x, y⁆ = 0 := fun x a y a' => by
  have w085426 : ∀ x ∈ E, ∀ y ∈ E, ⁅x, y⁆ = 0 := fun x a y a' => nd _ (lie_mem _ a a') fun z c => by
    have := traceForm_eq_sum_finrank_nsmul_mul ℂ E 𝔤 ⁅(⟨x, a⟩ : E), (⟨y, a'⟩ : E)⁆ ⟨z, c⟩
    simp only [Weight.apply_lie, zero_mul, smul_zero, sum_const_zero] at this
    exact this
  obtain ⟨s, e⟩ := w526568 x
  have c := w880866 (v888293 l ((fx x).1 a)) fun μ => μ
  rw [e] at c
  have s0 : ad ℂ 𝔤 (g s - s) = 0 := by rw [map_sub, ← u.mul_right_cancel (c.eq.trans (l s)), sub_self]
  have s1 := sub_mem a ((fx s).2 (sub_eq_zero.1 (w450000 (g s - s) (LinearMap.ext fun y => by rw [killingForm_apply_apply, s0]; simp))))
  have n : IsNilpotent (ad ℂ 𝔤 (x - s)) := w438327 (T := ad ℂ 𝔤 x) fun μ _ => ⟨1, fun y q => by
    rw [map_sub, ← e, LinearMap.sub_apply, w272691 _ q, one_smul]⟩
  obtain rfl := sub_eq_zero.1 (nd _ s1 fun y q => by
    have : Commute (ad ℂ 𝔤 (x - s)) (ad ℂ 𝔤 y) := commute_iff_lie_eq.2 (by rw [← LieHom.map_lie, w085426 _ s1 y q, map_zero])
    rw [killingForm_apply_apply]
    exact (LinearMap.isNilpotent_trace_of_isNilpotent (this.isNilpotent_mul_right n)).eq_zero)
  rw [← ad_apply ℂ, ← e, w272691 _ (w232229.1 a'), zero_smul]
theorem w986581 (h : σ ∈ w775528 𝔤) (m0 : 0 < m) (o : σ ^ m = 1) : ∃ C : LieSubalgebra ℂ 𝔤, C.IsCartanSubalgebra ∧ ∀ c ∈ C, σ c = c := by
  have l := w687743 h
  have u := IsUnit.of_pow_eq_one o m0.ne'
  have m1 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m0.ne'
  obtain ⟨P, hP⟩ : ∃ P : LieSubalgebra ℂ 𝔤, ∀ x, x ∈ P ↔ σ x = x :=
    ⟨⟨LinearMap.eqLocus σ 1, fun {x y} (a : σ x = x) (b : σ y = y) => (l.w059037 x y).trans (by rw [a, b]; rfl)⟩, fun _ => Iff.rfl⟩
  obtain ⟨b, w747348, w583709⟩ := w723568 P
  have w246440 := v888293 l ((hP b).1 w747348)
  obtain ⟨s, hs⟩ := v709014 _ ((ad ℂ 𝔤 b).finite_hasEigenvalue.insert 0)
  replace hs : ∀ μ, (ad ℂ 𝔤 b).HasEigenvalue μ → exp (s / m * μ) ^ m = 1 → μ = 0 := fun μ a e => hs (.inr a) (.inl rfl) (by
    rw [← exp_nat_mul, ← mul_assoc, mul_div_cancel₀ _ m1] at e
    simpa using e)
  obtain ⟨t, ht⟩ : ∃ t, t = Φ (ad ℂ 𝔤 b) fun μ => exp (s / m * μ) := ⟨_, rfl⟩
  have w525304 : t ∈ w775528 𝔤 := ht ▸ (w553162 b).w321856 fun _ _ _ _ => mul_add _ _ _
  have w753228 : IsUnit t := .of_mul_eq_one (Φ (ad ℂ 𝔤 b) fun μ => (exp (s / m * μ))⁻¹) (by
    rw [ht, w582334, w556405 fun _ _ => mul_inv_cancel₀ (exp_ne_zero _)])
  have t0 : ∀ x ∈ engel ℂ b, t x = x := fun x a => by rw [ht, w272691 _ (w232229.1 a), mul_zero, exp_zero, one_smul]
  have w857491 : ∀ {g : End ℂ 𝔤} {x} (k : ℕ), g x = x → (g ^ k) x = x := fun k e => (pow_apply _ _ _).trans (Function.iterate_fixed e k)
  have fx : ∀ x, x ∈ P ⊓ engel ℂ b ↔ (σ * t) x = x := fun x => ⟨fun a => by rw [mul_apply, t0 x a.2, (hP x).1 a.1], fun a => by
    have e := w857491 m a
    rw [ht, (w880866 w246440 _).symm.mul_pow, o, one_mul, w923652] at e
    have := w232229.2 (w879513 hs e)
    exact ⟨(hP x).2 (by rwa [mul_apply, t0 x this] at a), this⟩⟩
  have nd : ∀ x ∈ P ⊓ engel ℂ b, (∀ y ∈ P ⊓ engel ℂ b, killingForm ℂ 𝔤 x y = 0) → x = 0 := fun x a e => w450000 x (ext1 (ad ℂ 𝔤 b) fun μ p y q => by
    rcases eq_or_ne μ 0 with rfl | n
    · have := e ((∑ i ∈ range m, σ ^ i) y) ⟨(hP _).2 (sub_eq_zero.1 ((LinearMap.congr_fun (mul_geom_sum σ m) y).trans (by simp [o]))),
        w232229.2 (mapsTo_maxGenEigenspace_of_comm (Commute.sum_right _ _ _ fun i _ => w246440.pow_right i) 0 q)⟩
      rw [LinearMap.sum_apply, map_sum, sum_congr rfl fun i _ => (congrArg (killingForm ℂ 𝔤 · _) (w857491 i ((hP x).1 a.1)).symm).trans
        ((l.pow i).w825663 (u.pow i) x y), sum_const, card_range] at this
      exact (nsmul_eq_zero_iff.1 this).resolve_right m0.ne'
    · have := (w687743 w525304).w825663 w753228 x y
      rw [t0 x a.2, ht, w272691 _ q, map_smul, smul_eq_mul, mul_left_eq_self₀] at this
      exact this.resolve_left fun e => n (hs μ p (by rw [e, one_pow])))
  haveI := isNilpotent_of_forall_le_engel (P ⊓ engel ℂ b) fun x a => inf_le_right.trans (w583709 x a.1 a.2)
  have ce := fun x a y a' => w481399 (l.mul (w687743 w525304)) (u.mul w753228) _ fx nd x a y (w583709 x a.1 a.2 a')
  obtain ⟨y, w223984, y2⟩ := w723568 (engel ℂ b)
  have le : P ⊓ engel ℂ b ≤ engel ℂ y := fun x a => (mem_engel_iff _ _ _).2 ⟨1, by rw [pow_one, ad_apply, ← lie_skew, ce x a y w223984, neg_zero]⟩
  have c : (engel ℂ y).IsCartanSubalgebra := ⟨isNilpotent_of_forall_le_engel _ fun x a =>
    y2 x (y2 b (self_mem_engel ℂ b) (le ⟨w747348, self_mem_engel ℂ b⟩) a) a, normalizer_engel ℂ y⟩
  exact ⟨_, c, fun x a => (hP x).1 ((fx x).2 (sub_eq_zero.1 ((Submodule.eq_of_le_of_finrank_le (S₁ := (σ * t - 1).ker)
    (fun x a => le ((fx x).2 (sub_eq_zero.1 a))) (w225302 _ (mul_mem h w525304))).ge a))).1⟩
theorem w809617 {a : ℂ} {k l : ℕ} (h : a ^ k = 1) (d : k ∣ l) : a ^ l = 1 := by
  obtain ⟨c, rfl⟩ := d
  rw [pow_mul, h, one_pow]
theorem w172778 (h : g ∈ w775528 𝔤) (u : IsUnit g) : ∃ (m : ℕ) (ζ : ℂ) (a : 𝔤) (σ : End ℂ 𝔤), 0 < m ∧ IsPrimitiveRoot ζ m ∧
    ⨆ k : ℤ, (ad ℂ 𝔤 a).eigenspace k ⊓ σ.eigenspace (ζ ^ k) = ⊤ ∧ ∀ x N, 0 < N → (g ^ N) x = x → σ x = g x := by
  obtain ⟨ℓ, l⟩ := w560527
  choose! l1 w079641 w166225 using l
  choose! M M0 hM using w079641
  obtain ⟨-, -, v, a, -, e⟩ := w473848 (w687743 h) u
  have c := mul_mem (mul_mem a h) ((w687743 h).w779923.w321856 fun μ ν p q => l1 μ (w584159 u p) ν (w584159 u q))
  rw [← e, w582334] at c
  have m0 := prod_pos (s := g.finite_hasEigenvalue.toFinset) fun μ p => M0 μ (w584159 u (g.finite_hasEigenvalue.mem_toFinset.1 p))
  have o := (w923652 (T := g) _ _).trans (w556405 fun μ p => w809617 (hM μ (w584159 u p))
    (dvd_prod_of_mem M (g.finite_hasEigenvalue.mem_toFinset.2 p)))
  obtain ⟨C, _, f⟩ := w986581 c m0 o
  obtain ⟨b, hb⟩ := w772817 C (w687743 c) m0 (isPrimitiveRoot_exp _ m0.ne') o f
  exact ⟨_, _, b, _, m0, isPrimitiveRoot_exp _ m0.ne', hb, fun x N w314287 => w605141 w314287 fun μ p => by
    rw [w166225 μ (ne_zero_pow w314287.ne' (p ▸ one_ne_zero)) N w314287 p, exp_zero, mul_one]⟩
end w581521.w248003.w534253
