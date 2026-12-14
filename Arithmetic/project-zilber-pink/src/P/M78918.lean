import P.M69084

set_option autoImplicit false
noncomputable section
namespace w581521.W.w703024
open MvPolynomial w933133 TensorProduct

theorem w322285 {κ : Type} [Fintype κ] (p : MvPolynomial κ ℂ) (d : ℕ) (M : ℝ) (h : ∀ x, ‖eval x p‖ ≤ M * ‖x‖ ^ d) :
    p.IsHomogeneous d := by
  refine v224196 p d (MvPolynomial.funext fun x => ?_)
  have h1 : Differentiable ℂ fun s : ℂ => eval (Complex.exp s • x) p * Complex.exp (-s) ^ d := by
    simp only [eval_eq', Pi.smul_apply, smul_eq_mul]
    fun_prop
  have h2 := h1.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.2 ⟨M * ‖x‖ ^ d, by
    rintro _ ⟨s, rfl⟩
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_right (h _) (norm_nonneg _)).trans (le_of_eq ?_)
    rw [norm_smul, norm_pow, mul_assoc, ← mul_pow, mul_right_comm, ← norm_mul, ← Complex.exp_add]
    simp⟩) (Complex.log 2) 0
  simp only [Complex.exp_neg, Complex.exp_log two_ne_zero, Complex.exp_zero, one_smul, inv_one, one_pow, mul_one] at h2
  have h3 : eval x (eval₂ C (fun i => C 2 * X i) p) = eval ((2 : ℂ) • x) p :=
    (comp_aeval_apply _ (aeval x) p).trans (congrArg (fun y => aeval y p) (funext fun i => by simp))
  rw [h3, map_mul, map_pow, eval_C, ← h2, mul_assoc, ← mul_pow]
  simp

abbrev w048350 : Subring ℂ := (integralClosure ℤ ℂ).toSubring
theorem w176196 {A κ : Type} [Fintype κ] (Y : Set A) (B : ℝ) (k : ℕ) (a : A → ℂ) (b : A → κ → ℂ) : v441415 Y B k a b ↔
    ∃ P : Polynomial (MvPolynomial κ w048350), P.Monic ∧ (∀ y ∈ Y, P.eval₂ (eval₂Hom w048350.subtype (b y)) (a y) = 0) ∧
      ∀ (σ : ℂ ≃+* ℂ) x t, P.eval₂ (eval₂Hom (σ.toRingHom.comp w048350.subtype) x) t = 0 → ‖t‖ ≤ Real.exp B * ‖x‖ ^ k := by
  have ev : ∀ (P : Polynomial (MvPolynomial κ w048350)) (σ : ℂ →+* ℂ) x τ, (P.map (map w048350.subtype)).eval₂ (eval₂Hom σ x) τ =
      P.eval₂ (eval₂Hom (σ.comp w048350.subtype) x) τ := fun P σ x τ => by
    rw [Polynomial.eval₂_map]
    exact congrArg (fun f => P.eval₂ f τ) (RingHom.ext fun p => eval₂_map _ _ _ p)
  constructor
  · rintro ⟨P, p1, p2, w042049, w182631⟩
    obtain ⟨q, rfl, -, w105579⟩ := Polynomial.lifts_and_natDegree_eq_and_monic ((Polynomial.lifts_iff_coeff_lifts
      (f := map (σ := κ) w048350.subtype) P).2 fun m => lift w048350 _ (p2 m).2) p1
    exact ⟨q, w105579, fun y hy => (ev q (RingHom.id ℂ) _ _).symm.trans (w042049 y hy), fun σ x t h => w182631 σ x t ((ev q _ _ _).trans h)⟩
  · rintro ⟨P, p1, p2, w042049⟩
    refine ⟨P.map (map w048350.subtype), p1.map _, fun m => ⟨?_, fun μ => ?_⟩, fun y hy => (ev P (RingHom.id ℂ) _ _).trans (p2 y hy),
      fun σ x t h => w042049 σ x t ((ev P _ _ _).symm.trans h)⟩
    · rw [p1.natDegree_map, Polynomial.coeff_map]
      refine w322285 _ _ (Real.exp B ^ (P.natDegree - m) * P.natDegree.choose m) fun x => ?_
      rw [eval_map, ← coe_eval₂Hom, ← Polynomial.coeff_map]
      refine (Polynomial.coeff_le_of_roots_le m p1 (IsAlgClosed.splits _) fun z hz => w042049 (RingEquiv.refl ℂ) x z
        ((Polynomial.eval_map _ _).symm.trans (Polynomial.isRoot_of_mem_roots hz))).trans (le_of_eq ?_)
      ring
    · rw [Polynomial.coeff_map, coeff_map]
      exact (_ : w048350).2

theorem w225675 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Module.Free R S] [Module.Finite R S] (α : S) :
    ∃ N : Polynomial R, N.Monic ∧ ∀ (χ : R →+* ℂ) τ, N.eval₂ χ τ = 0 ↔ ∃ θ : S →+* ℂ, θ.comp (algebraMap R S) = χ ∧ θ α = τ := by
  refine ⟨(Algebra.lmul R S α).charpoly, LinearMap.charpoly_monic _, fun χ τ => ⟨fun h => ?_, ?_⟩⟩
  · let _ := χ.toAlgebra
    have h1 : (Algebra.lmul ℂ (ℂ ⊗[R] S) (1 ⊗ₜ α)).charpoly.IsRoot τ := by
      rw [← Algebra.baseChange_lmul, LinearMap.charpoly_baseChange]
      exact (Polynomial.eval_map _ _).trans h
    obtain ⟨v, w573381⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).2 h1).exists_hasEigenvector
    obtain ⟨m, hm, h2⟩ := exists_max_ideal_of_mem_nonunits (a := (1 ⊗ₜ α - algebraMap ℂ _ τ : ℂ ⊗[R] S)) fun hu =>
      w573381.2 (hu.mul_right_eq_zero.1 (by rw [sub_mul, ← Algebra.smul_def]; exact sub_eq_zero.2 w573381.apply_eq_smul))
    let _ := Ideal.Quotient.field m
    let l : ℂ ⊗[R] S →ₐ[ℂ] ℂ := (IsAlgClosed.lift : (ℂ ⊗[R] S ⧸ m) →ₐ[ℂ] ℂ).comp (Ideal.Quotient.mkₐ ℂ m)
    have h3 : l (1 ⊗ₜ α - algebraMap ℂ _ τ) = 0 := by
      rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.2 h2, map_zero]
    rw [map_sub, l.commutes] at h3
    refine ⟨l.toRingHom.comp (Algebra.TensorProduct.includeRight : S →ₐ[R] ℂ ⊗[R] S).toRingHom, RingHom.ext fun r => ?_,
      sub_eq_zero.1 h3⟩
    exact (congrArg l ((Algebra.TensorProduct.includeRight : S →ₐ[R] ℂ ⊗[R] S).commutes r)).trans (l.commutes (χ r))
  · rintro ⟨θ, rfl, rfl⟩
    rw [← Polynomial.hom_eval₂, ← Polynomial.aeval_def, Algebra.aeval_self_charpoly_lmul, map_zero]

theorem w719260 {R ι : Type} [CommRing R] (P : ι → Polynomial R) (hP : ∀ i, (P i).Monic) (U : Finset ι) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra R S) (β : ι → S), Module.Free R S ∧ Module.Finite R S ∧
      (∀ i ∈ U, Polynomial.aeval (β i) (P i) = 0) ∧ ∀ (χ : R →+* ℂ) (b : ι → ℂ), (∀ i ∈ U, (P i).eval₂ χ (b i) = 0) →
        ∃ θ : S →+* ℂ, θ.comp (algebraMap R S) = χ ∧ ∀ i ∈ U, θ (β i) = b i := by
  classical
  induction U using Finset.induction_on with
  | empty => exact ⟨R, _, Algebra.id R, 0, inferInstance, inferInstance, by simp, fun χ _ _ => ⟨χ, rfl, by simp⟩⟩
  | insert i U hi ih =>
    obtain ⟨S, _, _, β, _, _, h1, h2⟩ := ih
    let Q := (P i).map (algebraMap R S)
    have := ((hP i).map (algebraMap R S)).free_adjoinRoot
    have := ((hP i).map (algebraMap R S)).finite_adjoinRoot
    have ne : ∀ j ∈ U, j ≠ i := fun j hj h => hi (h ▸ hj)
    refine ⟨AdjoinRoot Q, inferInstance, inferInstance, fun j => if j = i then AdjoinRoot.root Q else algebraMap S _ (β j),
      Module.Free.trans (S := S), Module.Finite.trans S _, fun j hj => ?_, fun χ b hb => ?_⟩
    · rcases Finset.mem_insert.1 hj with rfl | hj <;> beta_reduce
      · rw [if_pos rfl, ← Polynomial.aeval_map_algebraMap S, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
      · rw [if_neg (ne j hj), Polynomial.aeval_algebraMap_apply, h1 j hj, map_zero]
    · obtain ⟨θ, rfl, h3⟩ := h2 χ b fun j hj => hb j (Finset.mem_insert_of_mem hj)
      have h4 : Q.eval₂ θ (b i) = 0 := (Polynomial.eval₂_map _ _ _).trans (hb i (Finset.mem_insert_self _ _))
      refine ⟨AdjoinRoot.lift θ (b i) h4, RingHom.ext fun r => AdjoinRoot.lift_of h4, fun j hj => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj <;> beta_reduce
      · rw [if_pos rfl, AdjoinRoot.lift_root]
      · rw [if_neg (ne j hj)]; exact (AdjoinRoot.lift_of h4).trans (h3 j hj)

theorem elim {R R₀ ι : Type} [CommRing R] [CommRing R₀] [Fintype ι] (c : R₀ →+* R) (P : ι → Polynomial R) (hP : ∀ i, (P i).Monic)
    (Q : Polynomial (MvPolynomial ι R₀)) (hQ : Q.Monic) (r : R) (j : ℕ) : ∃ N : Polynomial R, N.Monic ∧ ∀ (χ : R →+* ℂ) τ,
      N.eval₂ χ τ = 0 ↔ ∃ (b : ι → ℂ) (a : ℂ), (∀ i, (P i).eval₂ χ (b i) = 0) ∧ Q.eval₂ (eval₂Hom (χ.comp c) b) a = 0 ∧
        χ r * a ^ j = τ := by
  obtain ⟨S, _, _, β, _, _, h1, h2⟩ := w719260 P hP Finset.univ
  let Q' := Q.map (eval₂Hom ((algebraMap R S).comp c) β)
  have := (hQ.map (eval₂Hom ((algebraMap R S).comp c) β)).free_adjoinRoot
  have := (hQ.map (eval₂Hom ((algebraMap R S).comp c) β)).finite_adjoinRoot
  have : Module.Free R (AdjoinRoot Q') := Module.Free.trans (S := S)
  have : Module.Finite R (AdjoinRoot Q') := Module.Finite.trans S _
  have ev : ∀ (θ : S →+* ℂ) a, Q'.eval₂ θ a = Q.eval₂ (eval₂Hom ((θ.comp (algebraMap R S)).comp c) fun i => θ (β i)) a :=
    fun θ a => by rw [Polynomial.eval₂_map, comp_eval₂Hom]; rfl
  obtain ⟨N, n1, w570428⟩ := w225675 (R := R) (algebraMap R (AdjoinRoot Q') r * AdjoinRoot.root Q' ^ j)
  refine ⟨N, n1, fun χ τ => (w570428 χ τ).trans ⟨?_, ?_⟩⟩
  · rintro ⟨θ, rfl, rfl⟩
    refine ⟨fun i => θ (AdjoinRoot.of Q' (β i)), θ (AdjoinRoot.root Q'), fun i => ?_, ?_, by simp⟩
    · refine (Polynomial.hom_eval₂ _ (algebraMap R S) (θ.comp (AdjoinRoot.of Q')) _).symm.trans ?_
      rw [← Polynomial.aeval_def, h1 i (Finset.mem_univ i), map_zero]
    · refine (ev (θ.comp (AdjoinRoot.of Q')) _).symm.trans ?_
      rw [← Polynomial.hom_eval₂, AdjoinRoot.eval₂_root, map_zero]
  · rintro ⟨b, a, w747348, w583709, rfl⟩
    obtain ⟨θ, rfl, h3⟩ := h2 χ b fun i _ => w747348 i
    have h4 : Q'.eval₂ θ a = 0 := by rw [ev, funext fun i => h3 i (Finset.mem_univ i)]; exact w583709
    have h5 : ∀ r, AdjoinRoot.lift θ a h4 (algebraMap R _ r) = θ (algebraMap R S r) := fun r => AdjoinRoot.lift_of h4
    exact ⟨AdjoinRoot.lift θ a h4, RingHom.ext h5, by rw [map_mul, map_pow, h5, AdjoinRoot.lift_root]; rfl⟩

theorem v044035 {A κ κ' : Type} [Fintype κ] [Fintype κ'] {Y : Set A} {B : ℝ} {k : ℕ} {a : A → ℂ} {b : A → κ → ℂ}
    (h : v441415 Y B k a b) (c : A → κ' → ℂ) (P : κ → Polynomial (MvPolynomial κ' w048350)) (hP : ∀ i, (P i).Monic)
    (hc : ∀ y ∈ Y, ∀ i, (P i).eval₂ (eval₂Hom w048350.subtype (c y)) (b y i) = 0) (d : w048350) (j : ℕ) (B' : ℝ) (K : ℕ)
    (hb : ∀ (σ : ℂ ≃+* ℂ) x (β : κ → ℂ), (∀ i, (P i).eval₂ (eval₂Hom (σ.toRingHom.comp w048350.subtype) x) (β i) = 0) →
      ‖σ d‖ * (Real.exp B * ‖β‖ ^ k) ^ j ≤ Real.exp B' * ‖x‖ ^ K) : v441415 Y B' K (fun y => d * a y ^ j) c := by
  obtain ⟨Q, w087246, w105579, w358612⟩ := (w176196 _ _ _ _ _).1 h
  obtain ⟨N, n1, w570428⟩ := elim C P hP Q w087246 (C d) j
  have cc : ∀ (φ : w048350 →+* ℂ) (x : κ' → ℂ), (eval₂Hom φ x).comp C = φ := fun φ x => RingHom.ext fun r => eval₂Hom_C _ _ r
  refine (w176196 _ _ _ _ _).2 ⟨N, n1, fun y hy => (w570428 _ _).2 ⟨b y, a y, hc y hy, by rw [cc]; exact w105579 y hy,
    by rw [eval₂Hom_C]; rfl⟩,
    fun σ x t ht => ?_⟩
  obtain ⟨β, α, w747348, w583709, rfl⟩ := (w570428 _ _).1 ht
  rw [cc] at w583709
  rw [eval₂Hom_C, norm_mul, norm_pow]
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (w358612 σ β α w583709) j) (norm_nonneg _)) (hb σ x β w747348)

theorem w255593 : w926680.w727806 := by
  intro A κ κ' _ _ Y B B' k k' a b c w450000 h
  have lin : ∀ (d : w048350) j B' K, (∀ (σ : ℂ ≃+* ℂ) (x : κ → ℂ), ‖σ d‖ * (Real.exp B * ‖x‖ ^ k) ^ j ≤ Real.exp B' * ‖x‖ ^ K) →
      v441415 Y B' K (fun y => d * a y ^ j) b := fun d j B' K hb =>
    v044035 h b (fun i => Polynomial.X - Polynomial.C (X i)) (fun i => Polynomial.monic_X_sub_C _) (fun y _ i => by simp) d j B' K
      fun σ x β hβ => by
        rw [show β = x from funext fun i => by simpa [sub_eq_zero] using hβ i]
        exact hb σ x
  refine ⟨fun hb => ?_, ?_, ?_, fun d hd => ?_, fun ρ => ?_⟩
  · choose P p1 p2 w042049 using fun i => (w176196 _ _ _ _ _).1 (hb i)
    have := v044035 h c P p1 (fun y hy i => p2 i y hy) 1 1 (B + k * B') (k * k') fun σ x β hβ => by
      have h1 : ‖β‖ ≤ Real.exp B' * ‖x‖ ^ k' := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => w042049 i σ x _ (hβ i)
      rw [OneMemClass.coe_one, map_one, norm_one, one_mul, pow_one, Real.exp_add, Real.exp_nat_mul, mul_comm k, pow_mul,
        mul_assoc, ← mul_pow]
      gcongr
    simpa using this
  · have := v044035 h (fun y i => b y i ^ k') (fun i => Polynomial.X ^ k' - Polynomial.C (X i))
      (fun i => Polynomial.monic_X_pow_sub_C _ w450000.ne') (fun y _ i => by simp) 1 k' (k' * B) k fun σ x β hβ => by
      have h1 : ‖β‖ ≤ ‖x‖ ^ (k'⁻¹ : ℝ) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
        have h2 : β i ^ k' = x i := by simpa [sub_eq_zero] using hβ i
        rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) w450000.ne', Real.rpow_inv_natCast_pow (norm_nonneg _) w450000.ne',
          ← norm_pow, h2]
        exact norm_le_pi_norm x i
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 k'
      rw [Real.rpow_inv_natCast_pow (norm_nonneg _) w450000.ne'] at h2
      rw [OneMemClass.coe_one, map_one, norm_one, one_mul, Real.exp_nat_mul, mul_pow, pow_right_comm]
      gcongr
    simpa using this
  · simpa using lin 1 k' (k' * B) (k * k') fun σ x => by
      rw [OneMemClass.coe_one, map_one, norm_one, one_mul, Real.exp_nat_mul, mul_pow, pow_mul]
  · simpa using lin ⟨d, hd.1⟩ 1 (B + B') k fun σ x => by
      rw [pow_one, add_comm, Real.exp_add, mul_assoc]
      exact mul_le_mul_of_nonneg_right (hd.2 σ) (by positivity)
  · obtain ⟨P, p1, p2, w042049, w182631⟩ := h
    exact ⟨P, p1, p2, fun y hy => (w269974 (RingHom.id ℂ) (fun m => (p2 m).1) (ρ y) (a y) (b y)).trans
      (mul_eq_zero_of_right _ (w042049 y hy)), w182631⟩

end w581521.W.w703024
