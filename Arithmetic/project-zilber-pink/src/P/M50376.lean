import P.M55001
import P.M69084

set_option autoImplicit false
noncomputable section
namespace w581521.W.w004738
open MvPolynomial MeasureTheory
open w810138.F (w340002)

theorem v407508 (δ : Derivation ℚ ℂ ℂ) (c : w340002) : δ c = 0 := by
  have hc : IsIntegral ℚ (c : ℂ) := c.2
  have h := δ.map_aeval (minpoly ℚ (c : ℂ)) c
  rw [minpoly.aeval, map_zero] at h
  exact (smul_eq_zero.1 h.symm).resolve_left ((minpoly.irreducible hc).separable.aeval_derivative_ne_zero (minpoly.aeval _ _))
theorem v560712 {σ : Type} (δ : Derivation ℚ ℂ ℂ) (z : σ → ℂ) (a b : σ) (w : ℂ)
    (h : ∀ o, δ (z o) = aeval z (pderiv a (X o : MvPolynomial σ w340002)) + aeval z (pderiv b (X o : MvPolynomial σ w340002)) * w)
    (F : MvPolynomial σ w340002) : δ (aeval z F) = aeval z (pderiv a F) + aeval z (pderiv b F) * w := by
  induction F using MvPolynomial.induction_on with
  | C r => rw [pderiv_C, pderiv_C, aeval_C, map_zero, zero_mul, add_zero]; exact v407508 δ r
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p o hp =>
    rw [map_mul, Derivation.leibniz, hp, aeval_X, h]
    simp only [pderiv_mul, map_add, map_mul, aeval_X, smul_eq_mul]
    ring
theorem v720774 {σ : Type} (z : ℂ → σ → ℂ) (s : ℂ) (a b : σ) (w : ℂ)
    (h : ∀ o, HasDerivAt (z · o) (eval (z s) (pderiv a (X o)) + eval (z s) (pderiv b (X o)) * w) s) (F : MvPolynomial σ ℂ) :
    HasDerivAt (fun s => eval (z s) F) (eval (z s) (pderiv a F) + eval (z s) (pderiv b F) * w) s := by
  induction F using MvPolynomial.induction_on with
  | C r => simpa using hasDerivAt_const s r
  | add p q hp hq => simp only [map_add]; exact (hp.add hq).congr_deriv (by ring)
  | mul_X p o hp => simp only [pderiv_mul, map_add, map_mul, eval_X]; exact (hp.mul (h o)).congr_deriv (by ring)

variable {e : ℕ}
theorem v777704 {t : Fin e → ℂ} {δ : Fin e → Derivation ℚ ℂ ℂ} (h : Dual t δ) : AlgebraicIndependent w340002 t := by
  refine algebraicIndependent_iff.2 fun p hp => ?_
  induction hn : p.totalDegree using Nat.strong_induction_on generalizing p with
  | _ n ih =>
  have h1 : ∀ μ ∈ p.support, ∀ i, μ i = 0 := fun μ hμ i => by_contra fun hi => by
    have lt : (pderiv i p).totalDegree < n := by
      have n0 : 0 < n := hn ▸ (Nat.pos_of_ne_zero hi).trans_le ((monomial_le_degreeOf i hμ).trans (degreeOf_le_totalDegree _ _))
      refine (Finset.sup_lt_iff n0).2 fun ν hν => ?_
      rw [mem_support_iff, coeff_pderiv] at hν
      have := le_totalDegree (mem_support_iff.2 (left_ne_zero_of_mul hν))
      rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_single_index rfl] at this
      omega
    have h2 := v560712 (δ i) t i i 0 (fun o => by
      rw [h i o]
      by_cases e : o = i
      · simp [e]
      · rw [if_neg (Ne.symm e), pderiv_X_of_ne e]; simp) p
    rw [hp, map_zero, mul_zero, add_zero] at h2
    have h3 := coeff_pderiv (i := i) p (μ - Finsupp.single i 1)
    rw [ih _ lt _ h2.symm rfl, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero hi))] at h3
    exact mul_ne_zero (mem_support_iff.1 hμ) (Nat.cast_add_one_ne_zero _) h3.symm
  rw [totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_eq_zero_iff _ p).2 h1)] at hp ⊢
  rw [aeval_C, map_eq_zero] at hp
  rw [hp, map_zero]

theorem v236714 {R : Type} [CommRing R] [WfDvdMonoid R] (θ : R →+* ℂ) (a : R) : a ≠ 0 → θ a = 0 → ∃ q, Irreducible q ∧ q ∣ a ∧ θ q = 0 := by
  refine WfDvdMonoid.induction_on_irreducible a (fun h => absurd rfl h) (fun u hu _ h => absurd h (hu.map θ).ne_zero)
    fun a i a0 hi ih _ h => ?_
  rw [map_mul] at h
  rcases mul_eq_zero.1 h with h | h
  · exact ⟨i, hi, dvd_mul_right _ _, h⟩
  · obtain ⟨q, w087246, w105579, w358612⟩ := ih a0 h
    exact ⟨q, w087246, w105579.mul_left _, w358612⟩
theorem w923719 {K σ : Type} [CommRing K] [Fintype σ] (F : MvPolynomial (Option σ) K) (a b : ℕ)
    (ha : (optionEquivLeft K σ F).natDegree ≤ a) (hb : ∀ m, ((optionEquivLeft K σ F).coeff m).totalDegree ≤ b) :
    F.totalDegree ≤ a + b := by
  refine Finset.sup_le fun μ hμ => ?_
  have h1 := (monomial_le_degreeOf none hμ).trans (natDegree_optionEquivLeft K F ▸ ha)
  have h2 := (le_totalDegree (mem_support_iff.2 ((optionEquivLeft_coeff_some_coeff_none K σ μ F).symm ▸
    mem_support_iff.1 hμ))).trans (hb (μ none))
  rw [Finsupp.sum_fintype _ _ fun _ => rfl] at h2 ⊢
  rw [Fintype.sum_option]
  exact add_le_add h1 h2
theorem w742166 {K σ : Type} [CommRing K] (f g : Polynomial (MvPolynomial σ K)) (m n b : ℕ) (hf : ∀ i, (f.coeff i).totalDegree ≤ b)
    (hg : ∀ i, (g.coeff i).totalDegree ≤ b) : (f.resultant g m n).totalDegree ≤ (m + n) * b := by
  rw [Polynomial.resultant, Matrix.det_apply]
  refine totalDegree_finsetSum_le fun τ _ => (totalDegree_smul_le _ _).trans ((totalDegree_finsetProd _ _).trans
    ((Finset.sum_le_card_nsmul _ _ b fun j _ => ?_).trans (by simp)))
  cases j using Fin.addCases <;> simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right] <;>
    split_ifs <;> simp [hf, hg]
theorem w739387 {K σ : Type} [Field K] [CharZero K] (p : Polynomial (MvPolynomial σ K)) (n0 : p.natDegree ≠ 0)
    (hp : (p.map (algebraMap _ (FractionRing (MvPolynomial σ K)))).Separable) (b : ℕ) (hb : ∀ i, (p.coeff i).totalDegree ≤ b) :
    ∃ D : MvPolynomial σ K, D ≠ 0 ∧ D.totalDegree ≤ 2 * p.natDegree * b ∧ ∀ (χ : MvPolynomial σ K →+* ℂ) v, χ D ≠ 0 →
      (p.map χ).eval v = 0 → (p.map χ).derivative.eval v ≠ 0 := by
  have inj := IsFractionRing.injective (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))
  refine ⟨p.resultant p.derivative, fun h => Polynomial.resultant_ne_zero _ _ hp ?_, (w742166 _ _ _ _ b hb fun i => ?_).trans
    (Nat.mul_le_mul_right _ (by have := p.natDegree_derivative_le; omega)), fun χ v h h1 h2 => h ?_⟩
  · rw [Polynomial.derivative_map, Polynomial.natDegree_map_eq_of_injective inj, Polynomial.natDegree_map_eq_of_injective inj,
      Polynomial.resultant_map_map, h, map_zero]
  · rw [Polynomial.coeff_derivative, ← Nat.cast_succ, mul_comm, ← nsmul_eq_mul]
    exact (totalDegree_smul_le _ _).trans (hb _)
  · obtain ⟨a, c, -, -, h3⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant p p.derivative le_rfl le_rfl (Or.inl n0)
    rw [Polynomial.derivative_map] at h2
    simpa [h1, h2] using (congrArg (fun q => (q.map χ).eval v) h3).symm

theorem opt {K σ : Type} [CommRing K] (φ : K →+* ℂ) (x : σ → ℂ) (v : ℂ) (F : MvPolynomial (Option σ) K) :
    ((optionEquivLeft K σ F).map (eval₂Hom φ x)).eval v = eval (fun o : Option σ => o.elim v x) (map φ F) := by
  induction F using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, Polynomial.map_add, Polynomial.eval_add, hp, hq]
  | mul_X p o hp => simp only [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp]; cases o <;> simp

theorem v784864 {t : Fin e → ℂ} (ht : AlgebraicIndependent w340002 t) {Q : ℕ} {f : ℂ} (h : w816339 Q t f) (w085608 : f ≠ 0) :
    ∃ (F : MvPolynomial (Option (Fin e)) w340002) (D : MvPolynomial (Fin e) w340002), F.totalDegree ≤ 2 * Q ∧ D ≠ 0 ∧
      D.totalDegree ≤ 12 * Q * Q ∧ aeval (fun o : Option (Fin e) => o.elim f t) F = 0 ∧ ∀ χ : MvPolynomial (Fin e) w340002 →+* ℂ,
        χ D ≠ 0 → χ (optionEquivLeft w340002 _ F).leadingCoeff ≠ 0 ∧ ∀ v, ((optionEquivLeft w340002 _ F).map χ).eval v = 0 → v ≠ 0 ∧
          ((optionEquivLeft w340002 _ F).map χ).derivative.eval v ≠ 0 := by
  obtain ⟨R, w575353, r1, r2, w080042⟩ := h
  obtain ⟨R, rfl⟩ := (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts (f := map (σ := Fin e) w340002.subtype) R).2
    fun m => w933133.lift w340002.toSubring _ (r2 m).2)
  rw [Polynomial.natDegree_map_eq_of_injective (map_injective _ w340002.subtype.injective)] at r1
  have w669257 : R ≠ 0 := fun h => w575353 (by simp [h])
  obtain ⟨p, p1, p2, w042049⟩ := v236714 (Polynomial.eval₂RingHom (eval₂Hom w340002.subtype t) f) R w669257 (by
    rw [Polynomial.eval₂_map] at w080042
    refine Eq.trans ?_ w080042
    exact congrArg (fun φ => R.eval₂ φ f) (RingHom.ext fun q => (eval₂_map w340002.subtype _ (RingHom.id ℂ) q).symm))
  rw [Polynomial.coe_eval₂RingHom] at w042049
  obtain ⟨G, rfl⟩ := (optionEquivLeft w340002 (Fin e)).surjective R
  obtain ⟨F, rfl⟩ := (optionEquivLeft w340002 (Fin e)).surjective p
  have fd : F.totalDegree ≤ 2 * Q := (totalDegree_le_of_dvd_of_isDomain ((map_dvd_iff (optionEquivLeft w340002 (Fin e))).1 p2)
    fun h => w669257 (by rw [h, map_zero])).trans ((w923719 G Q Q r1 fun m => by
      have := (r2 m).1
      rwa [Polynomial.coeff_map, totalDegree, support_map_of_injective _ w340002.subtype.injective] at this).trans (by omega))
  have cd := fun m => (totalDegree_coeff_optionEquivLeft_le w340002 _ F m).trans fd
  have nd := (natDegree_optionEquivLeft w340002 F).le.trans ((degreeOf_le_totalDegree _ _).trans fd)
  have n0 := (Polynomial.natDegree_pos_of_eval₂_root p1.ne_zero _ w042049 (algebraicIndependent_iff.1 ht)).ne'
  obtain ⟨D, e0, e1, e2⟩ := w739387 _ n0 (((p1.isPrimitive n0).irreducible_iff_irreducible_map_fraction_map.1 p1).separable) _ cd
  have c0 : (optionEquivLeft w340002 _ F).coeff 0 ≠ 0 := fun h => w085608 (by
    simpa using Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _
      (Polynomial.irreducible_X.dvd_symm p1 (Polynomial.X_dvd_iff.2 h)) w042049)
  refine ⟨F, _, fd, mul_ne_zero (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.2 p1.ne_zero) c0) e0, ?_, ?_, fun χ h => ?_⟩
  · refine (totalDegree_mul _ _).trans (le_trans (add_le_add ((totalDegree_mul _ _).trans (add_le_add (cd _) (cd _)))
      (e1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ nd)))) ?_)
    nlinarith [Nat.le_mul_self Q]
  · rw [← Polynomial.eval_map, opt, eval_map] at w042049
    exact w042049
  · rw [map_mul, map_mul] at h
    refine ⟨left_ne_zero_of_mul (left_ne_zero_of_mul h), fun v w573381 => ⟨?_, e2 χ v (right_ne_zero_of_mul h) w573381⟩⟩
    rintro rfl
    exact right_ne_zero_of_mul (left_ne_zero_of_mul h) (by simpa [← Polynomial.coeff_zero_eq_eval_zero] using w573381)

theorem w415611 {σ : Type} (g : σ → Polynomial ℂ) (F : MvPolynomial σ ℂ) (s : ℂ) :
    (aeval g F).eval s = eval (fun o => (g o).eval s) F := by
  rw [← Polynomial.coe_aeval_eq_eval, comp_aeval_apply]
  rfl
theorem w312980 (P : Polynomial ℂ) (P0 : P ≠ 0) (A : Set ℂ) (h : ∀ s ∈ A, P.eval s = 0) {n : ℕ} (hn : P.natDegree ≤ n) : A.encard ≤ n := by
  classical
  refine (Set.encard_le_encard (t := (P.roots.toFinset : Set ℂ)) fun s hs => ?_).trans ?_
  · exact Finset.mem_coe.2 (Multiset.mem_toFinset.2 ((Polynomial.mem_roots P0).2 (h s hs)))
  · rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hn)
theorem v756376 (x : Fin e → ℂ) (j : Fin e) (s : ℂ) (i : Fin e) :
    (x + Pi.single j s : Fin e → ℂ) i = x i + (Pi.single j 1 : Fin e → ℂ) i * s := by
  by_cases e : i = j <;> simp [e]

theorem w107538 (F : MvPolynomial (Option (Fin e)) ℂ) (j : Fin e) (x : Fin e → ℂ) (g : ℂ → ℂ) (w113447 : DifferentiableAt ℂ g 0) (w : ℂ)
    (G : Polynomial ℂ) (hG : ∀ v, G.eval v = eval (fun o : Option (Fin e) => o.elim v x) F) (h : G.derivative.eval (g 0) ≠ 0)
    (h0 : ∀ᶠ s in nhds 0, eval (fun o : Option (Fin e) => o.elim (g s) (x + Pi.single j s : Fin e → ℂ)) F = 0)
    (h1 : eval (fun o : Option (Fin e) => o.elim (g 0) x) (pderiv (some j) F) +
      eval (fun o : Option (Fin e) => o.elim (g 0) x) (pderiv none F) * w = 0) : w = deriv g 0 := by
  have a1 := v720774 (fun s (o : Option (Fin e)) => o.elim (g s) (x + Pi.single j s : Fin e → ℂ)) 0 (some j) none (deriv g 0)
    (fun o => by
      cases o with
      | none => simpa using w113447.hasDerivAt
      | some i =>
        simp only [Option.elim_some, v756376]
        refine (((hasDerivAt_id (0 : ℂ)).const_mul _).const_add _).congr_deriv ?_
        by_cases e : i = j
        · simp [e]
        · rw [pderiv_X_of_ne (by simpa using e)]; simp [e]) F
  have a2 := a1.unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq h0)
  simp only [Pi.single_zero, add_zero] at a2
  have a3 := v720774 (fun v (o : Option (Fin e)) => o.elim v x) (g 0) none none 0 (fun o => by
    cases o with
    | none => simpa using hasDerivAt_id' (g 0)
    | some i => simpa using hasDerivAt_const (g 0) (x i)) F
  rw [← a3.unique ((G.hasDerivAt (g 0)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => (hG v).symm)), mul_zero,
    add_zero] at h
  exact mul_left_cancel₀ h (add_left_cancel (h1.trans a2.symm))

theorem w513605 {c : ℝ} (hL : ∀ (g : ℂ → ℂ) (r : ℝ) (n : ℕ), 0 < r → DifferentiableOn ℂ g (Metric.ball 0 r) →
      (∀ s ∈ Metric.ball (0 : ℂ) r, g s ≠ 0) → (∀ v, {s ∈ Metric.ball (0 : ℂ) r | g s = v}.encard ≤ n) →
        r * ‖deriv g 0 / g 0‖ ≤ c * n) (F : MvPolynomial (Option (Fin e)) ℂ) (j : Fin e)
    (x : Fin e → ℂ) (η : ℝ) (w512593 : 0 < η) (v₀ w : ℂ) (G : ℂ → Polynomial ℂ) (n : ℕ)
    (hG : ∀ s v, (G s).eval v = eval (fun o : Option (Fin e) => o.elim v (x + Pi.single j s : Fin e → ℂ)) F)
    (hc : ∀ m, Differentiable ℂ fun s => (G s).coeff m) (h : ∀ s ∈ Metric.ball (0 : ℂ) η, ((G s).natDegree ≤ n ∧
      (G s).coeff n ≠ 0) ∧ ∀ v, (G s).eval v = 0 → v ≠ 0 ∧ (G s).derivative.eval v ≠ 0)
    (h0 : eval (fun o : Option (Fin e) => o.elim v₀ x) F = 0)
    (h1 : eval (fun o : Option (Fin e) => o.elim v₀ x) (pderiv (some j) F) +
      eval (fun o : Option (Fin e) => o.elim v₀ x) (pderiv none F) * w = 0) : η * ‖w / v₀‖ ≤ |c| * F.totalDegree := by
  have w277002 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) η := Metric.mem_ball_self w512593
  have w747348 := Metric.isOpen_ball.mem_nhds w277002
  obtain ⟨g, g1, rfl, w731638, w969539⟩ := w546128.v248312 Metric.isOpen_ball (convex_ball 0 η) n G (fun m => (hc m).differentiableOn)
    (fun s hs => (h s hs).1) (fun s hs v w573381 => ((h s hs).2 v w573381).2) w277002 (v₀ := v₀) (by rw [hG, Pi.single_zero, add_zero, h0])
  rw [w107538 F j x g (g1.differentiableAt w747348) w (G 0) (fun v => by rw [hG, Pi.single_zero, add_zero]) ((h 0 w277002).2 _ (w731638 0 w277002)).2
    (by filter_upwards [w747348] with s hs; exact (hG _ _).symm.trans (w731638 s hs)) h1]
  by_cases w573381 : ∀ v, {s ∈ Metric.ball (0 : ℂ) η | g s = v}.encard ≤ F.totalDegree
  · exact (hL g η _ w512593 g1 (fun s hs => ((h s hs).2 _ (w731638 s hs)).1) w573381).trans (by gcongr; exact le_abs_self c)
  push Not at w573381
  obtain ⟨v, w573381⟩ := w573381
  obtain ⟨P, d, ev⟩ : ∃ P : Polynomial ℂ, P.natDegree ≤ F.totalDegree * 1 ∧ ∀ s, P.eval s = (G s).eval v := by
    refine ⟨_, aeval_natDegree_le F le_rfl (fun o : Option (Fin e) => o.elim (Polynomial.C v) fun i =>
      Polynomial.C ((Pi.single j 1 : Fin e → ℂ) i) * Polynomial.X + Polynomial.C (x i)) fun o => ?_, fun s => ?_⟩
    · cases o
      exacts [by simp, Polynomial.natDegree_linear_le]
    · rw [hG, w415611]
      refine congrArg (fun y => eval y F) (funext fun o => ?_)
      cases o with
      | none => simp
      | some i => simp only [Option.elim_some, v756376]; simp [add_comm]
  have P0 : P = 0 := by_contra fun P0 => absurd w573381 (not_lt.2 (w312980 P P0 {s ∈ Metric.ball (0 : ℂ) η | g s = v}
    (fun s hs => (ev s).trans (hs.2 ▸ w731638 s hs.1)) (by omega)))
  obtain ⟨s, hs⟩ := Set.nonempty_of_encard_ne_zero (ne_zero_of_lt w573381)
  have w531508 := w969539 (fun _ => v) continuousOn_const (fun s _ => by rw [← ev, P0, Polynomial.eval_zero]) s hs.1 hs.2
  rw [(w531508.eventuallyEq_of_mem w747348).deriv_eq, deriv_const, zero_div, norm_zero, mul_zero]
  positivity

theorem w402852 {K : Type} [CommRing K] (σ : K →+* ℂ) (x : Fin e → ℂ) (j : Fin e) (p : MvPolynomial (Fin e) K) :
    Differentiable ℂ fun s : ℂ => eval₂Hom σ (x + Pi.single j s) p := by
  simp only [coe_eval₂Hom, eval₂_eq', v756376]
  fun_prop
theorem w232604 (L Q Z d : ℝ) (e : ℕ) (w020316 : 2 ≤ Z) (q0 : 0 ≤ Q) (d0 : 0 ≤ d) (w277309 : Q ≤ Z) (w954871 : L ≤ Z) (hd : d ≤ 12 * Q * Q) :
    L * (4 ^ e * d * (Z ^ (2 * e + 8))⁻¹ ^ 2) ≤ 1 := by
  have w247127 : 1 ≤ Z ^ (2 * e + 8) := one_le_pow₀ (by linarith)
  have z0 : 0 ≤ Z := by linarith
  rw [← mul_assoc, inv_pow, mul_inv_le_iff₀ (by positivity), one_mul]
  have a1 : 4 ≤ Z ^ 2 := by nlinarith
  have a2 : 12 ≤ Z ^ 5 := le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two w020316 5)
  have a3 : d ≤ Z ^ 5 * Z * Z := hd.trans (by gcongr)
  calc _ ≤ Z * ((Z ^ 2) ^ e * (Z ^ 5 * Z * Z)) := by gcongr
    _ = Z ^ (2 * e + 8) := by ring
    _ ≤ _ := le_self_pow₀ w247127 two_ne_zero
theorem w006725 (c Q Z d x : ℝ) (m : ℕ) (w020316 : 2 ≤ Z) (d0 : 0 ≤ d) (w277309 : Q ≤ Z) (hd : d ≤ 2 * Q) (h : (Z ^ m)⁻¹ * x ≤ c * d) :
    x ≤ Z ^ (⌈c⌉₊ + 2 + m) := by
  have z0 : 0 < Z := by linarith
  rw [inv_mul_le_iff₀ (by positivity)] at h
  rw [pow_add, mul_comm, pow_add _ _ 2]
  have a1 : c ≤ Z ^ ⌈c⌉₊ :=
    (Nat.le_ceil _).trans (le_trans (by exact_mod_cast (Nat.lt_two_pow_self).le) (pow_le_pow_left₀ zero_le_two w020316 _))
  have a2 : d ≤ Z ^ 2 := by nlinarith
  exact h.trans (by gcongr)
theorem v159054 {κ : Type} (φ σ : ℂ ≃+* ℂ) (h : ∀ x ∈ w340002, φ x = σ x) (f : ℂ) (t : κ → ℂ) (G : MvPolynomial (Option κ) w340002) :
    φ (aeval (fun o : Option κ => o.elim f t) G) =
      eval (fun o : Option κ => o.elim (φ f) (φ ∘ t)) (map (σ.toRingHom.comp w340002.subtype) G) := by
  induction G using MvPolynomial.induction_on with
  | C r => rw [aeval_C, map_C, eval_C]; exact h r r.2
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p o hp => simp only [map_mul, hp, aeval_X, map_X, eval_X]; cases o <;> rfl

theorem v447657 (ld : w119352) (tb : w395854) : w445754 := by
  classical
  obtain ⟨c, hc⟩ := ld
  refine fun e => ⟨⌈|c|⌉₊ + 2 + (2 * e + 8), fun t δ Q L f j hd hf σ => ?_⟩
  by_cases w085608 : f = 0
  · exact ⟨∅, by simp, fun φ _ _ _ => by rw [w085608, div_zero, map_zero, norm_zero]; positivity⟩
  obtain ⟨F, D, f1, e0, e1, f2, w207706⟩ := v784864 (v777704 hd) hf w085608
  have tr := fun φ h => v159054 φ σ h f t
  generalize σ.toRingHom.comp w340002.subtype = σ' at tr
  have q0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have w702372 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  generalize w512847 : (Q + L + 2 : ℝ) = Z
  have w020316 : 2 ≤ Z := by linarith
  have w277309 : Q ≤ Z := by linarith
  have e2 : (map σ' D).totalDegree ≤ 12 * Q * Q := (Finset.sup_mono (support_map_subset _ _)).trans e1
  have w694113 : (map σ' F).totalDegree ≤ 2 * Q := (Finset.sup_mono (support_map_subset _ _)).trans f1
  refine ⟨_, le_trans (mul_le_mul' le_rfl (tb e (map σ' D) j (Z ^ (2 * e + 8))⁻¹
    ((map_ne_zero_iff _ (map_injective _ σ'.injective)).2 e0))) ?_, fun φ p1 p2 w042049 => ?_⟩
  · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul w702372, ENNReal.ofReal_le_one]
    exact w232604 _ _ _ _ e w020316 q0 (Nat.cast_nonneg _) w277309 (by linarith) (by exact_mod_cast e2)
  have h1 := congrArg φ (v560712 (δ j) (fun o : Option (Fin e) => o.elim f t) (some j) none (δ j f) (fun o => by
    cases o with
    | none => simp
    | some i =>
      rw [Option.elim_some, hd j i]
      by_cases e : i = j
      · simp [e]
      · rw [if_neg (Ne.symm e), pderiv_X_of_ne (by simpa using e)]; simp) F)
  rw [f2, map_zero, map_zero, map_add, map_mul, tr φ p1, tr φ p1, ← pderiv_map, ← pderiv_map] at h1
  have h0 := (tr φ p1 F).symm
  rw [f2, map_zero] at h0
  generalize φ ∘ t = x at p2 w042049 h0 h1
  have hG := fun (s v : ℂ) => opt σ' (x + Pi.single j s) v F
  generalize optionEquivLeft w340002 (Fin e) F = q at hG w207706
  have hc' : ∀ m, Differentiable ℂ fun s : ℂ => (q.map (eval₂Hom σ' (x + Pi.single j s))).coeff m := fun m => by
    simp only [Polynomial.coeff_map]
    exact w402852 σ' x j (q.coeff m)
  have h3 : ∀ s ∈ Metric.ball (0 : ℂ) (Z ^ (2 * e + 8))⁻¹, eval₂Hom σ' (x + Pi.single j s) D ≠ 0 := fun s hs h =>
    w042049 ⟨p2, s, (mem_ball_zero_iff.1 hs).le, (eval_map σ' _ D).trans h⟩
  have h4 : ∀ χ : MvPolynomial (Fin e) w340002 →+* ℂ, χ D ≠ 0 → ((q.map χ).natDegree ≤ q.natDegree ∧ (q.map χ).coeff q.natDegree ≠ 0) ∧
      ∀ v, (q.map χ).eval v = 0 → v ≠ 0 ∧ (q.map χ).derivative.eval v ≠ 0 := fun χ h =>
    ⟨⟨Polynomial.natDegree_map_le, by rw [Polynomial.coeff_map]; exact (w207706 χ h).1⟩, (w207706 χ h).2⟩
  have h2 := w513605 hc (map σ' F) j x (Z ^ (2 * e + 8))⁻¹ (inv_pos.2 (pow_pos (two_pos.trans_le w020316) _)) (φ f) (φ (δ j f))
    _ q.natDegree hG hc' (fun s hs => h4 _ (h3 s hs)) h0 h1.symm
  rw [map_div₀]
  exact w006725 _ _ _ _ _ _ w020316 (Nat.cast_nonneg _) w277309 (by exact_mod_cast w694113) h2

end w581521.W.w004738
