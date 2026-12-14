import P.M98786
import P.M47903
import P.M13017

set_option autoImplicit false
noncomputable section
namespace w581521.w632733.V
open MvPolynomial W W.w438850 A K Pointwise
open w810138.F (w340002 w071643)

variable {κ τ σ Λ : Type} {e : ℕ}
abbrev w859874 (ω : κ → ℂ) : Set (κ → ℂ) := zeroLocus ℂ (w071643 w340002 ω)
theorem w772659 (ω : κ → ℂ) : ω ∈ w859874 ω := by
  exact w163892.2 fun _ h => h
theorem w480026 [Fintype κ] {ω : κ → ℂ} {P P' : MvPolynomial κ ℂ} (h : ∀ v ∈ w859874 ω, eval v P * eval v P' = 0) :
    (∀ v ∈ w859874 ω, eval v P = 0) ∨ ∀ v ∈ w859874 ω, eval v P' = 0 := by
  exact ((v113605 ω).mem_or_mem (w684590.2 fun v w573381 => (map_mul _ _ _).trans (h v w573381))).imp w684590.1 w684590.1
theorem w403806 [Fintype κ] (ω : κ → ℂ) (wt : σ → ℕ) (p : σ → MvPolynomial κ ℂ) : w346320 (w859874 ω) wt fun v o => eval v (p o) := by
  intro j j' P P' _ _ h
  simp only [← w750584, map_mul] at h ⊢
  exact w480026 h
theorem w929114 [Fintype κ] [Fintype τ] {ω : κ → ℂ} {j : τ → κ} (h : AlgebraicIndependent w340002 (ω ∘ j)) (F : MvPolynomial τ ℂ)
    (h0 : ∀ v ∈ w859874 ω, eval (v ∘ j) F = 0) : F = 0 := by
  by_contra hn
  obtain ⟨μ, hμ⟩ := exists_coeff_ne_zero hn
  obtain ⟨R, -, r1, r2⟩ := desc' (w684590.2 fun v w573381 => (eval_rename _ _ _).trans (h0 v w573381)) μ hμ h.injective.of_comp
  rw [algebraicIndependent_iff.1 h R r2] at r1
  exact zero_ne_one r1
theorem w439201 [Fintype κ] (x : Fin e → ℂ) (ω : κ → ℂ) {Q : ℕ} (h : ∀ o, w816339 Q x (ω o)) (J : ℕ) : Module.Finite w340002 (w650980.V ω ^ J : w650980.w599178) ∧
    Module.finrank w340002 (w650980.V ω ^ J : w650980.w599178) ≤ (Q * Fintype.card κ * J + 1) ^ e * Q ^ Fintype.card κ := by
  classical
  obtain ⟨l, s, a0, a1, a2, a3, w560602⟩ := w650980.v896483 ω (fun i => (w650980.w041353 x Q _).1 (h i)) Finset.univ
  rw [Finset.card_univ, ← pow_mul] at a1 w560602
  have h1 : w650980.v657442 l * w650980.V ω * Submodule.span w340002 (s : Set ℂ) ≤ w650980.V x ^ (Q * Fintype.card κ) * Submodule.span w340002 (s : Set ℂ) := by
    rw [← Submodule.le_div_iff_mul_le, w650980.v657442, w650980.V, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, rfl, u, rfl | ⟨i, rfl⟩, rfl⟩ <;> refine w650980.w225901.1 (Submodule.le_div_iff_mul_le.2 ?_)
    · exact mul_le_mul' (w650980.w225901.2 (by simpa using a1)) le_rfl
    · exact w560602 i (Finset.mem_univ _)
  have h2 := w650980.v480059 h1 J
  rw [← pow_mul, mul_pow, ← w650980.w183530] at h2
  generalize Q * Fintype.card κ * J = N at h2
  let m : Finset ℂ := (Fintype.piFinset fun _ : Fin e => Finset.range (N + 1)).image fun ν => ∏ i, x i ^ ν i
  have h3 : w650980.V x ^ N ≤ Submodule.span w340002 (m : Set ℂ) := fun c hc => by
    obtain ⟨p, hp, rfl⟩ := w650980.v850030 x N c hc
    rw [aeval_def, eval₂_eq']
    exact Submodule.sum_mem _ fun μ hμ => Submodule.smul_mem _ (p.coeff μ) (Submodule.subset_span (Finset.mem_coe.2
      (Finset.mem_image_of_mem _ (Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le
        ((monomial_le_degreeOf i hμ).trans ((degreeOf_le_totalDegree _ _).trans hp)))))))
  have h4 : ∀ c ∈ w650980.V ω ^ J, LinearMap.mulLeft w340002 (l ^ J) c ∈ Submodule.span w340002 ((m * s : Finset ℂ) : Set ℂ) := fun c hc => by
    rw [Finset.coe_mul, ← Submodule.span_mul_span]
    refine h2.trans (mul_le_mul' h3 le_rfl) ?_
    simpa using Submodule.mul_mem_mul (Submodule.mul_mem_mul (w650980.w225901.1 le_rfl) hc) (Submodule.subset_span (Finset.mem_coe.2 a3))
  have inj : Function.Injective ((LinearMap.mulLeft w340002 (l ^ J)).restrict h4) := fun a b h =>
    Subtype.ext (mul_left_cancel₀ (pow_ne_zero J a0) (congrArg Subtype.val h))
  exact ⟨Module.Finite.of_injective _ inj, (LinearMap.finrank_le_finrank_of_injective inj).trans ((finrank_span_finset_le_card _).trans
    (Finset.card_mul_le.trans (Nat.mul_le_mul (Finset.card_image_le.trans (by simp)) a2)))⟩
theorem w250676 {wt : σ → ℕ} {p : σ → MvPolynomial κ ℂ} {Q j : ℕ} (h : ∀ o, (p o).totalDegree ≤ Q * wt o) {P : MvPolynomial σ ℂ}
    (hP : IsWeightedHomogeneous wt P j) : (aeval p P).totalDegree ≤ Q * j := by
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun μ hμ => (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add, ← hP (mem_support_iff.1 hμ), Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  exact (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun o _ => (totalDegree_pow _ _).trans
    ((Nat.mul_le_mul_left _ (h o)).trans (le_of_eq (mul_left_comm _ _ _))))
theorem v201174 [Fintype κ] (x : Fin e → ℂ) (ω : κ → ℂ) {Q : ℕ} (h : ∀ o, w816339 Q x (ω o)) {wt : σ → ℕ} {p : σ → MvPolynomial κ ℂ}
    (hp : ∀ o, (p o).totalDegree ≤ Q * wt o) :
    w943908 (w859874 ω) wt (fun v o => eval v (p o)) e (Q ^ Fintype.card κ * (Q * Fintype.card κ * Q + 1) ^ e) := by
  intro j n P hP li
  obtain ⟨_, h1⟩ := w439201 x ω h (Q * j)
  let b := Module.finBasis w340002 (w650980.V ω ^ (Q * j) : w650980.w599178)
  choose R _ hR using fun i => w650980.v850030 ω _ _ (b i).2
  have := Module.Finite.span_of_finite ℂ (Set.finite_range fun i (v : w859874 ω) => aeval v.1 (R i))
  have h2 : n ≤ Module.finrank w340002 (w650980.V ω ^ (Q * j) : w650980.w599178) := by
    refine ((finrank_span_eq_card li).trans (Fintype.card_fin n)).ge.trans ((Submodule.finrank_mono (Submodule.span_le.2 ?_)).trans
      ((finrank_range_le_card fun i (v : w859874 ω) => aeval v.1 (R i)).trans (Fintype.card_fin _).le))
    rintro _ ⟨i, rfl⟩
    have e : (fun v : w859874 ω => eval (fun o => eval v.1 (p o)) (P i)) = ∑ μ ∈ (aeval p (P i)).support,
        (aeval p (P i)).coeff μ • fun v : w859874 ω => ∏ o ∈ μ.support, v.1 o ^ μ o := funext fun v => by
      rw [← w750584, eval_eq, Finset.sum_apply]; rfl
    refine Set.mem_of_eq_of_mem e (Submodule.sum_mem _ fun μ hμ => Submodule.smul_mem _ _ ?_)
    have h3 := w650980.w857491 (w650980.v841465 ω) ((le_totalDegree hμ).trans (w250676 hp (hP i)))
      (w650980.v459462 _ _ _ μ fun o _ => Submodule.pow_mem_pow _ (w650980.w433480 ω o) _)
    have h4 := congrArg Subtype.val (b.sum_repr ⟨_, h3⟩)
    refine (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨fun i => b.repr ⟨_, h3⟩ i, funext fun v => ?_⟩
    have h5 := w163892.1 v.2 (∑ i, b.repr ⟨_, h3⟩ i • R i - ∏ o ∈ μ.support, X o ^ μ o) (by
      simp only [map_sub, map_sum, map_smul, map_prod, map_pow, aeval_X, hR, sub_eq_zero]
      exact (Submodule.coe_sum _ _ _).symm.trans h4)
    simp only [map_sub, map_sum, map_smul, map_prod, map_pow, aeval_X, sub_eq_zero] at h5
    exact (Finset.sum_apply _ _ _).trans h5
  refine h2.trans (h1.trans ?_)
  rw [mul_comm, mul_assoc (Q ^ _), ← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by rw [← mul_assoc]; nlinarith [Nat.zero_le (Q * Fintype.card κ * Q)]) _)
theorem w803227 [Fintype τ] {k J : ℕ} {F : MvPolynomial (Option τ) ℂ} (h : IsWeightedHomogeneous (w788783 k) F J) (m : ℕ) :
    ((optionEquivLeft ℂ τ F).coeff m).IsHomogeneous (J - m * k) := by
  intro μ hμ
  rw [optionEquivLeft_coeff_coeff] at hμ
  have := h hμ
  simp only [Finsupp.weight_eq_sum, Fintype.sum_option, Finsupp.optionElim_apply_none, Finsupp.optionElim_apply_some,
    Option.elim, smul_eq_mul, mul_one, Pi.one_apply] at this ⊢
  omega
theorem v087072 [Fintype κ] {ω : κ → ℂ} {j : Fin e → κ} (hi : AlgebraicIndependent w340002 (ω ∘ j))
    (hz : ∀ o, ∃ P : Polynomial (MvPolynomial (Fin e) ℂ), P.Monic ∧ ∀ v ∈ w859874 ω, P.eval₂ (eval (v ∘ j)) (v o) = 0) (x : Fin e → ℂ) :
    ∃ v ∈ w859874 ω, v ∘ j = x := by
  let π := Ideal.Quotient.mkₐ ℂ (w071643 w340002 ω)
  obtain ⟨χ, hχ⟩ := lo (π.comp (rename j)).toRingHom (fun a => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    induction a using MvPolynomial.induction_on with
    | C r => exact rename_C j r ▸ RingHom.isIntegralElem_map _
    | add a b ha hb => rw [map_add]; exact ha.add _ hb
    | mul_X a o ha =>
      obtain ⟨P, p1, p2⟩ := hz o
      rw [map_mul]
      refine ha.mul _ ⟨P, p1, (Polynomial.hom_eval₂ P (rename j).toRingHom π.toRingHom (X o)).symm.trans
        (Ideal.Quotient.eq_zero_iff_mem.2 (w684590.2 fun v w573381 => ?_))⟩
      rw [Polynomial.hom_eval₂, eval_X]
      refine Eq.trans ?_ (p2 v w573381)
      exact congrArg (fun φ => P.eval₂ φ _) (RingHom.ext fun q => eval_rename _ _ q)) (eval x) fun F hF => by
    rw [w929114 hi F fun v w573381 => (eval_rename _ _ _).symm.trans (w684590.1 (Ideal.Quotient.eq_zero_iff_mem.1 hF) v w573381), map_zero]
  have e : ∀ P, eval (fun o => χ (π (X o))) P = χ (π P) := fun P => DFunLike.congr_fun (ringHom_ext
    (g := χ.comp π.toRingHom) (fun r => by simpa using (hχ (C r)).symm) fun o => eval_X _) P
  exact ⟨fun o => χ (π (X o)), fun P hP => (e P).trans (by rw [show π P = 0 from Ideal.Quotient.eq_zero_iff_mem.2 hP, map_zero]),
    funext fun i => by simpa using hχ (X i)⟩
theorem w345994 [Fintype κ] {ω : κ → ℂ} {j : Fin e → κ} (ho : ∀ x, ∃ v ∈ w859874 ω, v ∘ j = x) {Q : ℕ} (w828684 : 0 < Q)
    (h : ∀ o, w816339 Q (ω ∘ j) (ω o)) {f : MvPolynomial κ ℂ} {k : ℕ} (hf : f.totalDegree ≤ Q * k)
    (h0 : ∀ v ∈ w859874 ω, ∀ n : Fin e → ℕ, (∀ i, n i ≤ (e + 1) * (Q ^ Fintype.card κ * (Q * Fintype.card κ * Q + 1) ^ e * (e + 1) ^ e * k)) →
      (v ∘ j = fun i => (n i : ℂ)) → eval v f = 0) : ∀ v ∈ w859874 ω, eval v f = 0 := by
  classical
  let p : Option (Fin (e + 1)) → MvPolynomial κ ℂ := fun o => o.elim f (Fin.cons 1 fun i => X (j i))
  obtain ⟨F, w085608, f1, -, f2⟩ := v655071 (v201174 _ ω h (wt := w788783 k) (p := p) fun o => by
    rcases o with _ | i
    · exact hf
    · cases i using Fin.cases <;> simp [p, Nat.succ_le_of_lt w828684]) k X fun o => isWeightedHomogeneous_X ℂ _ o
  rw [aeval_X_left_apply, ← w297871, w400578 f1] at f2
  obtain ⟨m, q, w087246, w105579⟩ : ∃ (m : ℕ) (q : _), optionEquivLeft ℂ _ F = (Polynomial.X - Polynomial.C 0) ^ m * q ∧
      ¬Polynomial.X - Polynomial.C 0 ∣ q := ⟨_, Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd _
    ((map_ne_zero_iff _ (optionEquivLeft ℂ _).injective).2 w085608) 0⟩
  rw [map_zero, sub_zero] at w087246 w105579
  have h1 := w803227 f1 m
  rw [w087246, Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self] at h1
  obtain ⟨G, rfl⟩ := (optionEquivLeft ℂ _).surjective q
  rw [← optionEquivLeft_X_none, ← map_pow, ← map_mul, (optionEquivLeft ℂ _).injective.eq_iff] at w087246
  obtain ⟨μ, hμ⟩ := exists_coeff_ne_zero (mt Polynomial.X_dvd_iff.2 w105579)
  obtain ⟨n, n1, w570428⟩ := w623496 (w987878.w308761 ((optionEquivLeft ℂ _ G).coeff 0)) fun e => hμ (by
    rw [← w987878.w614932 h1 (mem_support_iff.2 hμ), e]; rfl)
  obtain ⟨v, v1, v2⟩ := ho fun i => n i
  rcases w480026 (ω := ω) (P := f ^ m) (P' := aeval p G) fun v w573381 => by
      have := f2 v w573381
      rw [w087246, map_mul, map_pow, eval_X] at this
      rw [w750584, map_pow]
      exact this with h2 | h2
  · exact fun v w573381 => eq_zero_of_pow_eq_zero ((map_pow _ _ _).symm.trans (h2 v w573381))
  · refine absurd ((w987878.w909641 (RingHom.id ℂ) _ _).trans ((w651308 G _).trans (Eq.trans ?_ ((w750584 _ _ _).symm.trans (h2 v v1))))) w570428
    refine congrArg (fun x => eval x G) (funext fun o => ?_)
    rcases o with _ | i
    · exact (h0 v v1 n (fun i => (n1 i).trans ((w987878.w092819 h1).trans (Nat.sub_le _ _))) v2).symm
    · cases i using Fin.cases <;> simp [p, ← v2]

theorem w954638 {A : Type} [Fintype κ] {Y : Set A} {B : ℝ} {k : ℕ} {a : A → ℂ} {b : A → κ → ℂ} (h : v441415 Y B k a b) {y : A} (hy : y ∈ Y) :
    Le B k (a y) (b y) := by
  obtain ⟨P, p1, p2, w042049, w182631⟩ := h
  refine ⟨fun O ρ hρ => ?_, fun φ => w182631 φ _ _ ?_⟩
  · have w226452 : ∀ c : ℂ, IsIntegral ℤ c → c ∈ O := fun c hc => by
      obtain ⟨x, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := ℂ)).1 hc.tower_top
      exact x.2
    obtain ⟨q, w087246, -, w105579⟩ := Polynomial.lifts_and_natDegree_eq_and_monic ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap O ℂ)
      (P.map (eval fun i => ρ * b y i))).2 fun m => ⟨⟨eval (fun i => ρ * b y i) (P.coeff m), by
        rw [eval_eq]
        exact sum_mem fun μ _ => mul_mem (w226452 _ ((p2 m).2 μ)) (prod_mem fun i _ => pow_mem (hρ i) _)⟩,
        by rw [Polynomial.coeff_map]; rfl⟩) (p1.map _)
    obtain ⟨x, hx⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := ℂ) (x := ρ ^ k * a y)).1 ⟨q, w105579, by
      rw [← Polynomial.eval_map, w087246, Polynomial.eval_map]
      exact (w933133.w269974 (RingHom.id ℂ) (fun m => (p2 m).1) ρ (a y) (b y)).trans (mul_eq_zero_of_right _ (w042049 y hy))⟩
    exact hx ▸ x.2
  · refine Eq.trans ?_ ((Polynomial.hom_eval₂ _ _ φ.toRingHom _).symm.trans ((congrArg _ (w042049 y hy)).trans (map_zero _)))
    exact congrArg (fun f => P.eval₂ f _) (comp_eval₂Hom (RingHom.id ℂ) (b y) φ.toRingHom).symm
theorem w506658 [Fintype τ] {k : ℕ} {H : MvPolynomial (Option τ) ℂ} (m : (optionEquivLeft ℂ τ H).Monic) {n : ℕ}
    (hn : (optionEquivLeft ℂ τ H).natDegree = n) (n0 : 0 < n) : w463224 k n (weightedHomogeneousComponent (w788783 k) (n * k) H) := by
  classical
  have h1 : (optionEquivLeft ℂ τ (weightedHomogeneousComponent (w788783 k) (n * k) H)).natDegree ≤ n := by
    rw [natDegree_optionEquivLeft] at hn ⊢
    exact degreeOf_le_iff.2 fun μ hμ => degreeOf_le_iff.1 hn.le μ
      (Finset.mem_filter.1 (support_weightedHomogeneousComponent (w := w788783 k) (n * k) H ▸ hμ)).1
  have h2 : (optionEquivLeft ℂ τ (weightedHomogeneousComponent (w788783 k) (n * k) H)).coeff n = 1 := by
    ext μ
    rw [optionEquivLeft_coeff_coeff, coeff_weightedHomogeneousComponent, ← optionEquivLeft_coeff_coeff,
      show (optionEquivLeft ℂ τ H).coeff n = 1 from hn ▸ m.coeff_natDegree, coeff_one]
    by_cases h : 0 = μ
    · subst h; simp [Finsupp.weight_eq_sum, Fintype.sum_option]
    · simp [h]
  exact ⟨n0, weightedHomogeneousComponent_isWeightedHomogeneous _ _,
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero h1 (h2.trans_ne one_ne_zero), Polynomial.monic_of_natDegree_le_of_coeff_eq_one n h1 h2⟩
theorem w152218 {𝔄 : Type} [CommRing 𝔄] [IsDomain 𝔄] [Algebra ℂ 𝔄] [Algebra.FiniteType ℂ 𝔄] [Fintype τ] [Fintype Λ] (s γ : τ → 𝔄)
    (hγ : AlgebraicIndependent ℂ γ) (b : Λ → 𝔄) (hb : ∀ T : Subalgebra ℂ 𝔄, w056596 T → (∀ j, s j ∈ T) → ∀ i, b i ∈ T)
    (hs : ∀ T : Subalgebra ℂ 𝔄, w056596 T → (∀ x, ∀ y ∈ T, y ≠ 0 → y * x ∈ T → x ∈ T) → (∀ i, b i ∈ T) → ∀ x, x ∈ T) (a p h : 𝔄) (p0 : p ≠ 0)
    (H : ∀ N₀, ∃ N ≥ N₀, ∀ R : ℝ, ∃ K ≥ 0, ∀ χ : 𝔄 →ₐ[ℂ] ℂ, χ p ≠ 0 → (∀ i, ‖χ (b i)‖ ≤ R) → ‖χ a‖ ^ N * ‖χ p‖ ≤ K * ‖χ h‖) :
    AlgebraicIndependent ℂ s ∧ ∃ H : MvPolynomial (Option τ) ℂ, (optionEquivLeft ℂ τ H).Monic ∧
      0 < (optionEquivLeft ℂ τ H).natDegree ∧ aeval (fun o : Option τ => o.elim a s) H = 0 := by
  have al : ∀ (P : Type) [CommRing P] [IsDomain P] [Algebra ℂ P] [Algebra P 𝔄] [IsScalarTower ℂ P 𝔄],
      (∀ j, ∃ p, algebraMap P 𝔄 p = s j) → Algebra.IsAlgebraic P 𝔄 := fun P _ _ _ _ _ h => by
    have c : w056596 ((Subalgebra.algebraicClosure P 𝔄).restrictScalars ℂ) := fun x hx => by
      have hx' : IsIntegral (Subalgebra.algebraicClosure P 𝔄) x := hx
      exact hx'.trans_isAlgebraic P
    exact ⟨hs _ c (fun x y hy w253539 hx => IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero w253539) hy hx) (hb _ c fun j => by
      obtain ⟨p, hp⟩ := h j
      exact hp ▸ isAlgebraic_algebraMap p)⟩
  have := al (Algebra.adjoin ℂ (Set.range s)) fun j => ⟨⟨s j, Algebra.subset_adjoin ⟨j, rfl⟩⟩, rfl⟩
  have ind := (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℂ s hγ.cardinalMk_le_trdeg).1
  let _ := (aeval s : MvPolynomial τ ℂ →ₐ[ℂ] 𝔄).toRingHom.toAlgebra
  have : IsScalarTower ℂ (MvPolynomial τ ℂ) 𝔄 := IsScalarTower.of_algebraMap_eq fun r => ((aeval s).commutes r).symm
  have : FaithfulSMul (MvPolynomial τ ℂ) 𝔄 := (faithfulSMul_iff_algebraMap_injective _ _).2 ind
  have := al (MvPolynomial τ ℂ) fun j => ⟨X j, aeval_X s j⟩
  have := Algebra.FiniteType.of_restrictScalars_finiteType ℂ (MvPolynomial τ ℂ) 𝔄
  have hα := w048245 (τ := τ) a p h p0 b (hb ((integralClosure (MvPolynomial τ ℂ) 𝔄).restrictScalars ℂ)
    (fun y hy => isIntegral_trans (R := MvPolynomial τ ℂ) (A := integralClosure (MvPolynomial τ ℂ) 𝔄) y hy)
    fun j => aeval_X (R := ℂ) s j ▸ isIntegral_algebraMap (x := X j)) fun N₀ => by
      obtain ⟨N, n1, w570428⟩ := H N₀
      refine ⟨N, n1, fun R => (w570428 R).imp fun K hK => ⟨hK.1, fun χ hχ => hK.2 ⟨χ, fun r => ?_⟩⟩⟩
      exact (congrArg χ (aeval_C s r).symm).trans (hχ r)
  obtain ⟨H, hH⟩ := (optionEquivLeft ℂ τ).surjective (minpoly (MvPolynomial τ ℂ) a)
  exact ⟨ind, H, hH ▸ minpoly.monic hα, hH ▸ minpoly.natDegree_pos hα, by rw [← opt, hH]; exact minpoly.aeval _ a⟩

end w581521.w632733.V
