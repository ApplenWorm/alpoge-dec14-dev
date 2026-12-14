import P.M03678

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w873567.A
open MvPolynomial IntermediateField
attribute [local instance] MvPolynomial.algebraMvPolynomial

variable {σ R : Type} [CommRing R] [Algebra ℂ R] {V : ℕ → Submodule ℂ R} {x : σ → R} {δ : σ → Derivation ℂ R R}
  {𝔇 : MvPolynomial σ ℂ} {d k m : ℕ} {r : R} {φ : Fin m → R} {κ : Fin m → ℕ}
theorem v790030 {c : ℂ} (h : c ∈ v005914) : ∃ H : ℝ, 0 ≤ H ∧ ∀ τ : ℂ ≃+* ℂ, ‖τ c‖ ≤ H := by
  obtain ⟨p, p0, e⟩ := w629325.1 h
  obtain ⟨H, b⟩ := ((p.rootSet_finite ℂ).image norm).bddAbove
  have k : ∀ τ : ℂ ≃+* ℂ, ‖τ c‖ ≤ H := fun τ => b ⟨_, Polynomial.mem_rootSet.2 ⟨p0,
    (Polynomial.aeval_algHom_apply τ.toRingHom.toRatAlgHom c p).trans (by rw [e, map_zero])⟩, rfl⟩
  exact ⟨H, (norm_nonneg _).trans (k 1), k⟩
theorem w518032 (h : w892023 x φ κ v005914 k r) : ∃ H : ℝ, 0 ≤ H ∧ ∀ (τ : ℂ ≃+* ℂ) (χ : R →+* ℂ), (∀ c, χ (algebraMap ℂ R c) = τ c) →
    ∀ b, (∀ g ∈ w083519 x φ κ k, ‖χ g‖ ≤ b) → ‖χ r‖ ≤ H * b := by
  induction h using AddSubmonoid.closure_induction with
  | mem u hu =>
    obtain ⟨c, hc, g, hg, rfl⟩ := hu
    obtain ⟨H, H0, e⟩ := v790030 hc
    exact ⟨H, H0, fun τ χ a b t => by
      rw [Algebra.smul_def, map_mul, a, norm_mul]; exact mul_le_mul (e τ) (t g hg) (norm_nonneg _) H0⟩
  | zero => exact ⟨0, le_rfl, fun _ _ _ _ _ => by simp⟩
  | add u v _ _ hu w573381 =>
    obtain ⟨⟨H, H0, e⟩, H', H1, e'⟩ := And.intro hu w573381
    exact ⟨H + H', add_nonneg H0 H1, fun τ χ a b t => by
      rw [map_add, add_mul]; exact norm_add_le_of_le (e τ χ a b t) (e' τ χ a b t)⟩
theorem w507150 [Fintype σ] (χ : R →+* ℂ) (μ : σ →₀ ℕ) : ‖χ (aeval x (monomial μ (1 : ℂ)))‖ ≤ ‖χ ∘ x‖ ^ μ.degree := by
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, ← one_mul (1 : ℂ), ← monomial_mul, map_mul, map_mul, norm_mul, pow_add]
    exact mul_le_mul ha hb (norm_nonneg _) (by positivity)
  | single i n =>
    rw [← X_pow_eq_monomial, map_pow, aeval_X, Finsupp.degree_single, map_pow, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (χ ∘ x) i) n
theorem w761155 {K K' : Subring ℂ} (le : K ≤ K') (h : w779882 x K r) : w779882 x K' r := h.elim fun p e =>
  ⟨p.map (MvPolynomial.map (Subring.inclusion le)), e.1.map _, by
    rw [Polynomial.eval₂_map, ← e.2]; congr 1; exact ringHom_ext (fun a => by simp [w399938]) fun i => by simp [w399938]⟩
variable (h : w283858 V x δ 𝔇 d)
include h
theorem v804236 (G : ℕ → AddSubmonoid R) (le : ∀ n, ∀ u ∈ G n, u ∈ V n) (a : r ∈ ⨆ n, G n) (b : r ∈ V k) : r ∈ G k := by
  obtain ⟨v, v1, v2⟩ : ∃ v : ℕ →₀ R, (∀ n, v n ∈ G n) ∧ v.sum (fun _ u => u) = r := by
    clear b
    induction a using AddSubmonoid.iSup_induction' with
    | mem n u hu => exact ⟨.single n u, fun j => by
        rw [Finsupp.single_apply]; split_ifs with e; exacts [e ▸ hu, zero_mem _], by simp⟩
    | zero => exact ⟨0, fun _ => zero_mem _, rfl⟩
    | add u w _ _ hu hw =>
      obtain ⟨⟨v, v1, rfl⟩, v', v2, rfl⟩ := And.intro hu hw
      exact ⟨v + v', fun n => add_mem (v1 n) (v2 n), Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl⟩
  have := h.ind (insert k v.support) (fun n => v n - if n = k then r else 0)
    (fun n => sub_mem (le _ _ (v1 n)) (by split_ifs with e; exacts [e ▸ b, zero_mem _])) (by
      rw [Finset.sum_sub_distrib, ← v.sum_of_support_subset (Finset.subset_insert k _) (fun _ u => u) fun _ _ => rfl, v2]
      simp) k (Finset.mem_insert_self _ _)
  rw [if_pos rfl, sub_eq_zero] at this
  exact this ▸ v1 k
theorem w240168 (p : ∀ a, φ a ∈ V (κ a)) {g : R} (e : g ∈ w083519 x φ κ k) : g ∈ V k := by
  obtain ⟨a, μ, rfl, rfl⟩ := e
  exact h.w779923.2.2 _ _ _ (w583846 h μ) _ (p a)
theorem w187413 (K : Subring ℂ) (p : ∀ a, φ a ∈ V (κ a)) (b : r ∈ V k) (P : Fin m → MvPolynomial σ K)
    (e : ∑ a, w399938 x K (P a) * φ a = r) : w892023 x φ κ K k r := by
  refine v804236 h (fun n => AddSubmonoid.closure {u | ∃ c ∈ (K : Set ℂ), ∃ g ∈ w083519 x φ κ n, u = c • g}) (fun n u hu =>
    (AddSubmonoid.closure_le (S := (V n).toAddSubmonoid)).2 ?_ hu) (e ▸ sum_mem fun a _ => ?_) b
  · rintro _ ⟨c, -, g, hg, rfl⟩
    exact (V n).smul_mem c (w240168 h p hg)
  rw [(P a).as_sum, map_sum, Finset.sum_mul]
  refine sum_mem fun μ _ => AddSubmonoid.mem_iSup_of_mem (μ.degree + κ a) (AddSubmonoid.subset_closure
    ⟨_, ((P a).coeff μ).2, _, ⟨a, μ, rfl, rfl⟩, ?_⟩)
  rw [w489316, map_monomial, ← smul_mul_assoc, ← map_smul, smul_monomial, smul_eq_mul, mul_one]; rfl
theorem w334639 (b : r ∈ V k) (n : ℕ) : r ^ n ∈ V (n * k) := by
  induction n with
  | zero => simpa using h.w779923.1
  | succ n ih => rw [pow_succ, add_mul, one_mul]; exact h.w779923.2.2 _ _ _ ih _ b
theorem w259253 [Fintype σ] (b : r ∈ V k) (i : w779882 x v005914 r) : ∃ C, w574571 x C k r := by
  obtain ⟨P, p1, p2⟩ := i
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, p1.coeff_natDegree, map_one, one_mul, Finset.sum_range] at p2
  obtain ⟨H, H0, e⟩ := w518032 (w187413 h v005914 (φ := fun i : Fin P.natDegree => r ^ i.1) (fun i => w334639 h b i) (w334639 h b _)
    (fun i => -P.coeff i) (by simp only [map_neg, neg_mul, Finset.sum_neg_distrib]; exact neg_eq_of_add_eq_zero_right p2))
  refine ⟨H, fun τ χ a => le_of_not_gt fun c => ?_⟩
  have w873201 : 0 ≤ ‖χ ∘ x‖ ^ k := by positivity
  replace c := (mul_le_mul_of_nonneg_right (Real.add_one_le_exp H) w873201).trans_lt c
  have t0 : 0 < ‖χ r‖ := (by positivity : 0 ≤ (H + 1) * ‖χ ∘ x‖ ^ k).trans_lt c
  have := e τ χ a (‖χ ∘ x‖ ^ k * ‖χ r‖ ^ P.natDegree / ‖χ r‖) (by
    rintro _ ⟨i, μ, e, rfl⟩
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt i.2
    rw [map_mul, norm_mul, map_pow, norm_pow, le_div_iff₀ t0]
    replace e : μ.degree + i * k = (i + j + 1) * k := e.trans (congrArg (· * k) hj)
    generalize i.1 = l at e hj ⊢
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (w507150 χ μ) (by positivity)) t0.le).trans ?_
    rw [show μ.degree = k * (j + 1) by linarith, hj, pow_mul]
    have := pow_le_pow_left₀ w873201 (show ‖χ ∘ x‖ ^ k ≤ ‖χ r‖ by nlinarith) j
    calc _ = ‖χ ∘ x‖ ^ k * ‖χ r‖ ^ (l + 1) * (‖χ ∘ x‖ ^ k) ^ j := by ring
      _ ≤ ‖χ ∘ x‖ ^ k * ‖χ r‖ ^ (l + 1) * ‖χ r‖ ^ j := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring)
  rw [map_pow, norm_pow, ← mul_div_assoc, le_div_iff₀ t0, ← mul_assoc, mul_comm] at this
  nlinarith [le_of_mul_le_mul_right this (pow_pos t0 _)]
theorem w086054 (K : Subring ℂ) (le : w048350 ≤ K) : ∃ p, MvPolynomial.map K.subtype p = 𝔇 := mem_range_map_iff_coeffs_subset.2 fun c hc => by
  obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 hc
  exact ⟨⟨_, le (h.w396367.2.2 α)⟩, rfl⟩
theorem w837441 [Finite σ] (i : σ) (a : w779882 x v005914 r) : w779882 x v005914 (δ i r) := w370779 h v005914 fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e e₀ => by
  rw [w779882, ← e₀] at a ⊢
  obtain ⟨p, hp⟩ := w086054 h v005914 w563635
  obtain ⟨Q, q0, w087246, w105579, w358612⟩ := v182749 (w131579 v005914 w699998) a
  have ad : ∀ u ∈ Algebra.adjoin (MvPolynomial σ v005914) {r}, IsAlgebraic (MvPolynomial σ v005914) u := fun u hu =>
    (IsIntegral.of_mem_of_fg _ (IsIntegral.fg_adjoin_singleton a) u hu).isAlgebraic
  have ch : ∀ P : Polynomial (MvPolynomial σ v005914), δ i (Polynomial.aeval r P) - Polynomial.aeval r P.derivative * δ i r ∈
      Algebra.adjoin (MvPolynomial σ v005914) {r} := fun P => by
    induction P using Polynomial.induction_on' with
    | add p q hp hq => convert add_mem hp hq using 1; simp only [map_add]; ring
    | monomial n c =>
      convert Polynomial.aeval_mem_adjoin_singleton _ r (p := Polynomial.monomial n (p * pderiv i c)) using 1
      simp only [Polynomial.derivative_monomial, Polynomial.aeval_monomial, e₀, w489316, Derivation.leibniz, Derivation.leibniz_pow,
        w544988 h, map_mul, map_natCast, hp, pderiv_map, smul_eq_mul, nsmul_eq_mul]
      ring
  have n0 : Q.natDegree ≠ 0 := w087246.trans_ne (minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral r)).ne'
  have n : Polynomial.aeval r Q.derivative ≠ 0 := fun z => (Polynomial.natDegree_derivative_lt n0).not_ge (w087246.trans_le
    ((Polynomial.natDegree_le_natDegree (minpoly.IsIntegrallyClosed.degree_le_of_ne_zero ((Polynomial.map_ne_zero_iff
      (FaithfulSMul.algebraMap_injective _ (MvPolynomial σ ℂ))).2 (mt Polynomial.natDegree_eq_zero_of_derivative_eq_zero n0))
      ((Polynomial.aeval_map_algebraMap _ r _).trans z))).trans Polynomial.natDegree_map_le))
  refine w436037 (w131579 v005914 w699998) (fun _ _ => v467982 (κ := w810138.F.w340002)) (Algebra.IsIntegral.isIntegral _) (IsAlgebraic.of_mul
    (mem_nonZeroDivisors_of_ne_zero n) (ad _ (Polynomial.aeval_mem_adjoin_singleton _ r)) (ad _ ?_))
  simpa [w358612] using ch Q
omit h in
theorem w672214 (a : w779882 x v005914 r) : ∃ n : ℕ, 0 < n ∧ w779882 x w048350 ((n : ℂ) • r) := by
  have j : ∀ p : MvPolynomial σ v005914, ∃ n : ℕ, 0 < n ∧ (n : R) * w399938 x v005914 p ∈ (w399938 x w048350).range := fun p => by
    induction p using MvPolynomial.induction_on with
    | C c =>
      obtain ⟨y, w253539, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (w629325.1 c.2)).exists_integral_multiple
      exact ⟨y.natAbs ^ 2, pow_pos (Int.natAbs_pos.2 w253539) 2, C ⟨_, i.smul y⟩, by
        rw [← Int.cast_natCast, Nat.cast_pow, Int.natAbs_sq, w399938, w399938, eval₂Hom_C, eval₂Hom_C]
        change algebraMap ℂ R (y • y • c.1) = _ * algebraMap ℂ R c.1
        simp [pow_two, mul_assoc]⟩
    | add p q hp hq =>
      obtain ⟨⟨n, n0, a⟩, n', n1, b⟩ := And.intro hp hq
      refine ⟨n * n', mul_pos n0 n1, ?_⟩
      convert add_mem (mul_mem (_root_.natCast_mem _ n') a) (mul_mem (_root_.natCast_mem _ n) b) using 1
      rw [map_add, Nat.cast_mul]; ring
    | mul_X p i hp => exact hp.imp fun n a => ⟨a.1, by rw [map_mul, ← mul_assoc]; exact mul_mem a.2 ⟨X i, by simp [w399938]⟩⟩
  choose n n0 q hq using j
  obtain ⟨P, p1, p2⟩ := a
  obtain ⟨N, w314287, w269440⟩ : ∃ N, 0 < N ∧ ∀ i < P.natDegree, n (P.coeff i) ∣ N :=
    ⟨_, Finset.prod_pos fun _ _ => n0 _, fun i hi => Finset.dvd_prod_of_mem (fun i => n (P.coeff i)) (Finset.mem_range.2 hi)⟩
  obtain ⟨Q, w087246, -, w105579⟩ := Polynomial.lifts_and_natDegree_eq_and_monic ((Polynomial.lifts_iff_coeff_lifts (f := w399938 x w048350) _).2
    fun i => by
      rw [Polynomial.coeff_map, Polynomial.coeff_scaleRoots]
      obtain l | rfl | l := lt_trichotomy i P.natDegree
      · obtain ⟨c, hc⟩ := dvd_pow (w269440 i l) (Nat.sub_ne_zero_of_lt l)
        exact ⟨q (P.coeff i) * c, by rw [← Nat.cast_pow, hc]; simp only [map_mul, map_natCast, hq, Nat.cast_mul]; ring⟩
      · exact ⟨1, by simp [p1.coeff_natDegree]⟩
      · exact ⟨0, by simp [Polynomial.coeff_eq_zero_of_natDegree_lt l]⟩)
    (((Polynomial.monic_scaleRoots_iff (N : MvPolynomial σ v005914)).2 p1).map (w399938 x v005914))
  refine ⟨N, w314287, Q, w105579, ?_⟩
  rw [Polynomial.eval₂_eq_eval_map, w087246, Polynomial.eval_map, Algebra.smul_def, map_natCast, ← map_natCast (w399938 x v005914)]
  exact Polynomial.scaleRoots_eval₂_eq_zero _ p2

omit h in
theorem fin : w383877 := fun e => ⟨0, fun R _ _ V x δ 𝔇 d h ν rk => ⟨fun i _ => w837441 h i,
  w370779 h v005914 fun Ω F F₀ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e₁ e₀ => by
  haveI : IsNoetherianRing v005914 := inferInstanceAs (IsNoetherianRing w810138.F.w340002)
  haveI : UniqueFactorizationMonoid v005914 := inferInstanceAs (UniqueFactorizationMonoid w810138.F.w340002)
  have := w318652 (w131579 (σ := Fin (e + 1)) v005914 w699998) R Ω F F₀ fun b => by
    simpa only [Polynomial.aeval_def, e₁] using w095269 (T := ⊤) rk (b := b) trivial
  obtain ⟨s, s1, s2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset {r | (∃ k, r ∈ V k) ∧ w779882 x w048350 r}).1
    (isNoetherian_submodule.1 this _ (Submodule.span_le.2 fun r a => show RingHom.IsIntegralElem _ r from e₀ ▸ w761155 w563635 a.2))
  choose κ hκ using fun a : Fin s.card => (s1 (s.equivFin.symm a).2).1
  refine ⟨_, _, κ, fun a => ⟨hκ a, (s1 (s.equivFin.symm a).2).2⟩, fun k r b i => ?_⟩
  obtain ⟨n, n0, z⟩ := w672214 i
  have u := Submodule.smul_mem _ (MvPolynomial.C ⟨(n : ℂ)⁻¹, w810138.F.w340002.inv_mem (_root_.natCast_mem _ n)⟩)
    (s2.le (Submodule.subset_span ⟨⟨k, (V k).smul_mem _ b⟩, z⟩))
  rw [Algebra.smul_def, e₀, w489316, map_C, aeval_C, ← Algebra.smul_def, show (s : Set R) = Set.range fun a : Fin s.card =>
    (s.equivFin.symm a).1 from ((s.equivFin.symm.surjective.range_comp _).trans Subtype.range_coe).symm] at u
  obtain ⟨P, p⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 u
  exact w187413 h v005914 hκ b P ((by simp only [Algebra.smul_def, e₀] : _ = _).trans
    (p.trans (inv_smul_smul₀ (Nat.cast_ne_zero.2 n0.ne') r)))⟩⟩

end w581521.w873567.A
