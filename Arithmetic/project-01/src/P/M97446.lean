import Mathlib

set_option autoImplicit false
noncomputable section
open Polynomial Filter Topology Finset
namespace w341306.w506625

theorem v973109 {A B : Type} [CommRing A] [CommRing B] (j : A →+* B) (hj : j.IsIntegral) (inj : Function.Injective j) (f : A →+* ℂ) :
    ∃ g : B →+* ℂ, ∀ a, g (j a) = f a := by
  let _ := j.toAlgebra
  have : Algebra.IsIntegral A B := ⟨hj⟩
  have := RingHom.ker_isPrime f
  obtain ⟨q, -, hq, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := B) (RingHom.ker f) ⊥
    ((Ideal.comap_bot_of_injective j inj).le.trans bot_le)
  have : q.LiesOver (RingHom.ker f) := ⟨e.symm⟩
  let _ : Algebra (A ⧸ RingHom.ker f) ℂ := (RingHom.kerLift f).toAlgebra
  have : FaithfulSMul (A ⧸ RingHom.ker f) ℂ := (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.kerLift_injective f)
  have : Module.IsTorsionFree (A ⧸ RingHom.ker f) (B ⧸ q) := Module.isTorsionFree_iff_algebraMap_injective.2 (FaithfulSMul.algebraMap_injective _ _)
  let g : (B ⧸ q) →ₐ[A ⧸ RingHom.ker f] ℂ := IsAlgClosed.lift
  exact ⟨g.toRingHom.comp (Ideal.Quotient.mk q), fun a => g.commutes (Ideal.Quotient.mk _ a)⟩

theorem v485831 {F : ℂ × ℂ → ℂ} (hF : ContDiff ℂ 1 F) {t y d : ℂ} (hd : HasDerivAt (fun y => F (t, y)) d y) (d0 : d ≠ 0) :
    ∃ Y : ℂ → ℂ, Y t = y ∧ ∀ᶠ s in 𝓝 t, DifferentiableAt ℂ Y s ∧ F (s, Y s) = F (t, y) := by
  have c : ContDiffAt ℂ 1 F (t, y) := hF.contDiffAt
  have i : (fderiv ℂ F (t, y) ∘L .inr ℂ ℂ ℂ).IsInvertible := by
    have h1 : HasFDerivAt (fun y => F (t, y)) (fderiv ℂ F (t, y) ∘L .inr ℂ ℂ ℂ) y :=
      (c.differentiableAt one_ne_zero).hasFDerivAt.comp y (hasFDerivAt_prodMk_right t y)
    exact ⟨_, (hd.hasFDerivAt_equiv d0).unique h1⟩
  exact ⟨c.implicitFunction one_ne_zero i, c.implicitFunction_apply_self _ i,
    (((c.contDiffAt_implicitFunction _ i).eventually (by simp)).mono fun s h => h.differentiableAt one_ne_zero).and (c.eventually_apply_implicitFunction _ i)⟩

variable {k B G : Type} [Field k] [Algebra k ℂ] [CommRing B] [Algebra k B] [Group G] {ρ : G →* B ≃ₐ[k] B} {x : B}

omit [Algebra k ℂ] in
theorem co (hf : ∀ b, (∀ g, ρ g b = b) ↔ b ∈ Algebra.adjoin k {x}) {Q : B[X]} (h : ∀ g, Q.map (ρ g : B →+* B) = Q) (i : ℕ) : ∃ c : k[X], aeval x c = Q.coeff i := by
  have := (hf (Q.coeff i)).1 fun g => (coeff_map (ρ g : B →+* B) i).symm.trans (by rw [h])
  rwa [Algebra.adjoin_singleton_eq_range_aeval] at this

theorem v467982 (hf : ∀ b, (∀ g, ρ g b = b) ↔ b ∈ Algebra.adjoin k {x}) {Q : B[X]} (h : ∀ g, Q.map (ρ g : B →+* B) = Q) :
    ∃ F : ℂ × ℂ → ℂ, ContDiff ℂ 1 F ∧ ∀ (φ : B →ₐ[k] ℂ) y, F (φ x, y) = Q.eval₂ (φ : B →+* ℂ) y := by
  choose c hc using co hf h
  refine ⟨fun p => ∑ i ∈ Q.support, aeval p.1 (c i) * p.2 ^ i,
    ContDiff.sum fun i _ => ((c i).differentiable_aeval.contDiff.comp contDiff_fst).mul (contDiff_snd.pow i), fun φ y => ?_⟩
  rw [eval₂_eq_sum, Polynomial.sum]
  exact sum_congr rfl fun i _ => by rw [aeval_algHom_apply, hc]; rfl

variable [Fintype G]

omit [Algebra k ℂ] in
theorem w407309 (b : B) (h : G) : (∏ g, (X - C (ρ g b))).map (ρ h : B →+* B) = ∏ g, (X - C (ρ g b)) := by
  rw [Polynomial.map_prod]
  exact Fintype.prod_equiv (Equiv.mulLeft h) _ _ fun g => by simp

theorem norm (hf : ∀ b, (∀ g, ρ g b = b) ↔ b ∈ Algebra.adjoin k {x}) (b : B) :
    ∃ F : ℂ × ℂ → ℂ, ContDiff ℂ 1 F ∧ ∀ (φ : B →ₐ[k] ℂ) y, F (φ x, y) = ∏ g, (y - φ (ρ g b)) := by
  obtain ⟨F, h1, h2⟩ := v467982 hf (w407309 b)
  exact ⟨F, h1, fun φ y => by simp [h2, eval₂_finsetProd]⟩

theorem w972899 [DecidableEq G] (hf : ∀ b, (∀ g, ρ g b = b) ↔ b ∈ Algebra.adjoin k {x}) (b a : B) :
    ∃ F : ℂ × ℂ → ℂ, ContDiff ℂ 1 F ∧ ∀ φ : B →ₐ[k] ℂ, F (φ x, φ b) = φ a * ∏ u ∈ univ.erase 1, (φ b - φ (ρ u b)) := by
  obtain ⟨F, h1, h2⟩ := v467982 hf (Q := ∑ g, C (ρ g a) * ∏ u ∈ univ.erase 1, (X - C (ρ (g * u) b))) fun h => by
    rw [Polynomial.map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => by simp [Polynomial.map_prod]
  refine ⟨F, h1, fun φ => ?_⟩
  rw [h2, eval₂_finsetSum, sum_eq_single 1]
  · simp [eval₂_finsetProd]
  · intro g _ hg
    rw [eval₂_mul, eval₂_finsetProd, prod_eq_zero (i := g⁻¹) (by simpa using hg) (by simp), mul_zero]
  · simp

theorem v779970 (hx : Transcendental k x) (hf : ∀ b, (∀ g, ρ g b = b) ↔ b ∈ Algebra.adjoin k {x}) (t : ℂ) : ∃ φ : B →ₐ[k] ℂ, φ x = t := by
  obtain ⟨g, hg⟩ := v973109 (aeval x : k[X] →ₐ[k] B).toRingHom (fun b => by
    obtain ⟨q, e, -, m⟩ := lifts_and_natDegree_eq_and_monic (f := (aeval x : k[X] →ₐ[k] B).toRingHom)
      ((lifts_iff_coeff_lifts _).2 (co hf (w407309 b))) (monic_prod_of_monic _ _ fun g _ => monic_X_sub_C _)
    refine ⟨q, m, ?_⟩
    rw [eval₂_eq_eval_map, e, eval_prod]
    exact prod_eq_zero (mem_univ 1) (by simp)) (transcendental_iff_injective.1 hx) (aeval t : k[X] →ₐ[k] ℂ).toRingHom
  exact ⟨⟨g, fun c => by simpa using hg (C c)⟩, by simpa using hg X⟩

omit [Fintype G] in
theorem v207764 {I : Type} [Finite I] (φ ψ : I → B →ₐ[k] ℂ) (h : ∀ i, ¬ ∀ b, φ i b = ψ i b) : ∃ b, ∀ i, φ i b ≠ ψ i b := by
  have : CharZero k := (algebraMap k ℂ).charZero
  exact Submodule.exists_forall_notMem_of_forall_ne_top (fun i => LinearMap.eqLocus (φ i).toLinearMap (ψ i).toLinearMap)
    fun i e => h i fun b => e.ge (Submodule.mem_top (x := b))

theorem trans (hf : ∀ b, (∀ g, ρ g b = b) ↔ b ∈ Algebra.adjoin k {x}) (φ ψ : B →ₐ[k] ℂ) (h : ψ x = φ x) : ∃ g, ∀ b, ψ b = φ (ρ g b) := by
  by_contra e
  obtain ⟨b, hb⟩ := v207764 (fun _ => ψ) (fun g => φ.comp (ρ g : B →ₐ[k] B)) fun g hg => e ⟨g, hg⟩
  obtain ⟨F, -, h2⟩ := norm hf b
  have := h2 φ (ψ b)
  rw [← h, h2, prod_eq_zero (mem_univ 1) (by simp)] at this
  obtain ⟨g, -, hg⟩ := prod_eq_zero_iff.1 this.symm
  exact hb g (sub_eq_zero.1 hg)

theorem v807956 (hx : Transcendental k x) (hf : ∀ b, (∀ g, ρ g b = b) ↔ b ∈ Algebra.adjoin k {x}) (t : ℂ)
    (fr : ∀ (φ : B →ₐ[k] ℂ) (g : G), φ x = t → (∀ b, φ (ρ g b) = φ b) → g = 1) :
    ∃ (U : Set ℂ) (Φ : ℂ → B →ₐ[k] ℂ), IsOpen U ∧ t ∈ U ∧ (∀ t ∈ U, Φ t x = t) ∧ ∀ b, DifferentiableOn ℂ (fun t => Φ t b) U := by
  classical
  obtain ⟨φ, rfl⟩ := v779970 hx hf t
  obtain ⟨b, hb⟩ := v207764 (fun g : {g : G // g ≠ 1} => φ.comp (ρ g : B →ₐ[k] B)) (fun _ => φ) fun g hg => g.2 (fr φ g rfl hg)
  have d0 : ∏ u ∈ univ.erase 1, (φ b - φ (ρ u b)) ≠ 0 := prod_ne_zero_iff.2 fun u hu => sub_ne_zero.2 (hb ⟨u, ne_of_mem_erase hu⟩).symm
  obtain ⟨F, h1, h2⟩ := norm hf b
  choose Q w087246 w105579 using w972899 hf b
  have hd : HasDerivAt (fun y => F (φ x, y)) (∏ u ∈ univ.erase 1, (φ b - φ (ρ u b))) (φ b) := by
    have r : DifferentiableAt ℂ (fun y => ∏ u ∈ univ.erase 1, (y - φ (ρ u b))) (φ b) := by fun_prop
    have := ((hasDerivAt_id' (φ b)).sub_const (φ b)).fun_mul r.hasDerivAt
    rw [sub_self, zero_mul, add_zero, one_mul] at this
    convert this using 2 with y
    rw [h2, ← mul_prod_erase univ _ (mem_univ 1), map_one]
    rfl
  obtain ⟨Y, w253539, hY⟩ := v485831 h1 hd d0
  have dq : ∀ a s, DifferentiableAt ℂ Y s → DifferentiableAt ℂ (fun s => Q a (s, Y s)) s := fun a s h =>
    ((w087246 a).differentiable one_ne_zero _).comp s (differentiableAt_id.prodMk h)
  have n0 : ∀ᶠ s in 𝓝 (φ x), Q 1 (s, Y s) ≠ 0 := (dq 1 _ hY.self_of_nhds.1).continuousAt.eventually_ne (by
    rw [w253539, w105579, map_one, one_mul]; exact d0)
  obtain ⟨U, hU, op, mem⟩ := eventually_nhds_iff.1 (hY.and n0)
  have ex : ∀ s, ∃ ψ : B →ₐ[k] ℂ, s ∈ U → ψ x = s ∧ ψ b = Y s := fun s => by
    by_cases hs : s ∈ U
    swap
    · exact ⟨φ, fun h => (hs h).elim⟩
    obtain ⟨ψ, rfl⟩ := v779970 hx hf s
    have := (hU _ hs).1.2
    rw [h2, h2, prod_eq_zero (f := fun g => φ b - φ (ρ g b)) (mem_univ 1) (by simp)] at this
    obtain ⟨g, -, hg⟩ := prod_eq_zero_iff.1 this
    exact ⟨ψ.comp (ρ g : B →ₐ[k] B), fun _ => ⟨congrArg ψ ((hf x).2 (Algebra.self_mem_adjoin_singleton k x) g), (sub_eq_zero.1 hg).symm⟩⟩
  choose Φ hΦ using ex
  refine ⟨U, Φ, op, mem, fun s hs => (hΦ s hs).1, fun a => DifferentiableOn.congr (f := fun s => Q a (s, Y s) / Q 1 (s, Y s))
    (fun s hs => ((dq a s (hU s hs).1.1).div (dq 1 s (hU s hs).1.1) (hU s hs).2).differentiableWithinAt) fun s hs => ?_⟩
  have e := fun a => w105579 a (Φ s)
  rw [(hΦ s hs).1] at e
  rw [eq_div_iff (hU s hs).2, ← (hΦ s hs).2, e, e, map_one, one_mul]

end w341306.w506625
