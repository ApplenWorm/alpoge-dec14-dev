import Mathlib

set_option autoImplicit false
noncomputable section
namespace w341306.w618655.v634011
open MvPolynomial
variable {σ L : Type} [Fintype σ] [Field L]

def ex {m : ℕ} (u : σ → Fin (m + 1)) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => u i

theorem w712045 {m : ℕ} : Function.Injective (ex : (σ → Fin (m + 1)) → _) := fun _ _ h =>
  funext fun i => Fin.ext (DFunLike.congr_fun h i)

theorem w471959 {m : ℕ} {α : σ →₀ ℕ} (h : ∀ i, α i ≤ m) :
    monomial α (1 : L) ∈ Set.range fun u : σ → Fin (m + 1) => monomial (ex u) (1 : L) :=
  ⟨fun i => ⟨α i, Nat.lt_succ_of_le (h i)⟩, congrArg (monomial · (1 : L)) (Finsupp.ext fun _ => rfl)⟩

omit [Fintype σ] in
theorem v049065 (W : Submodule L (MvPolynomial σ L)) (f : MvPolynomial σ L) (h : ∀ α ∈ f.support, monomial α (1 : L) ∈ W) : f ∈ W := by
  rw [f.as_sum]
  refine W.sum_mem fun α hα => ?_
  have := W.smul_mem (f.coeff α) (h α hα)
  rwa [smul_monomial, smul_eq_mul, mul_one] at this

theorem v111333 {e k : ℕ} (he : 0 < e) (P : σ → MvPolynomial σ L) (hP : ∀ j, (P j).IsHomogeneous e) {f : MvPolynomial σ L}
    (hf : f.IsHomogeneous (k + 1)) (h : f ∈ Ideal.span (Set.range P)) :
    ∃ G : σ → MvPolynomial σ L, (∀ j, (G j).totalDegree ≤ k) ∧ f = ∑ j, G j * P j := by
  obtain ⟨G, hG⟩ := Ideal.mem_span_range_iff_exists_fun.1 h
  refine ⟨fun j => ∑ m ∈ Finset.range ((G j).totalDegree + 1), if k + 1 = m + e then homogeneousComponent m (G j) else 0,
    fun j => totalDegree_finsetSum_le fun m _ => ?_, ?_⟩
  · split_ifs with c
    · exact (homogeneousComponent_isHomogeneous m _).totalDegree_le.trans (by omega)
    · simp
  · have := homogeneousComponent_of_mem (m := k + 1) (n := k + 1) hf
    rw [ite_eq_left rfl] at this
    rw [← this, ← hG, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [← sum_homogeneousComponent (G j), Finset.sum_mul, map_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous m _).mul (hP j)), ite_mul, zero_mul]

theorem fin {k : ℕ} (P : σ → MvPolynomial σ L) (G : σ → σ → MvPolynomial σ L) (hG : ∀ i j, (G i j).totalDegree ≤ k)
    (h : ∀ i, X i ^ (k + 1) = ∑ j, G i j * P j) : Module.Finite (Algebra.adjoin L (Set.range P)) (MvPolynomial σ L) := by
  classical
  let W := Submodule.span (Algebra.adjoin L (Set.range P)) (Set.range fun u : σ → Fin (k + 1) => monomial (ex u) (1 : L))
  have : ∀ (d : ℕ) (f : MvPolynomial σ L), f.totalDegree < d → f ∈ W := by
    intro d
    induction d with
    | zero => exact fun _ a => absurd a (Nat.not_lt_zero _)
    | succ d ih =>
      intro f hf
      refine v049065 (W.restrictScalars L) f fun α hα => ?_
      by_cases c : ∀ i, α i ≤ k
      · exact Submodule.subset_span (w471959 c)
      obtain ⟨i, hi⟩ := not_forall.1 c
      obtain ⟨β, rfl⟩ := le_iff_exists_add'.1 (Finsupp.single_le_iff.2 (Nat.succ_le_of_lt (not_le.1 hi)))
      have d1 := le_totalDegree hα
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at d1
      rw [monomial_add_single, h, Finset.mul_sum]
      refine W.sum_mem fun j _ => ?_
      have := W.smul_mem ⟨P j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ (ih (monomial β 1 * G i j) ((totalDegree_mul _ _).trans_lt (by
        have := hG i j
        rw [totalDegree_monomial _ one_ne_zero]
        omega)))
      rw [← mul_assoc, mul_comm]
      exact this
  exact ⟨Submodule.fg_def.2 ⟨_, Set.finite_range _, top_unique fun f _ => this _ f (Nat.lt_succ_self _)⟩⟩

theorem w514506 {A R : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CommRing R] [IsDomain R] [Algebra A R]
    [Module.IsTorsionFree A R] {x : R} (hx : IsIntegral A x) {D : ℕ} (h : D ≤ (minpoly A x).natDegree) :
    LinearIndependent A fun a : Fin D => x ^ (a : ℕ) := by
  refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
  have e : ∑ a, Polynomial.C (g a) * Polynomial.X ^ (a : ℕ) = 0 := by
    refine Polynomial.eq_zero_of_dvd_of_degree_lt (minpoly.isIntegrallyClosed_dvd hx (by simpa [Algebra.smul_def] using hg))
      ((Polynomial.degree_sum_fin_lt g).trans_le ?_)
    rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero hx)]
    exact Nat.cast_le.2 h
  simpa [Polynomial.coeff_X_pow, Fin.val_inj] using congrArg (Polynomial.coeff · i) e

theorem v509967 {S : Type} [CommRing S] [Algebra L S] {x : S} {k D : ℕ} (hk : x ^ k = 0) {q : Polynomial L} (q0 : q ≠ 0)
    (hq : Polynomial.aeval x q = 0) (hD : q.natDegree ≤ D) : x ^ D = 0 := by
  obtain ⟨j, -, hj⟩ := (dvd_prime_pow Polynomial.prime_X k).1 (minpoly.dvd L x (p := Polynomial.X ^ k) (by simpa using hk))
  have := Polynomial.natDegree_le_of_dvd (hj.symm.dvd.trans (minpoly.dvd L x hq)) q0
  rw [Polynomial.natDegree_X_pow] at this
  simpa using Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero (hj.dvd.trans (pow_dvd_pow _ (this.trans hD))) (minpoly.aeval L x)

theorem v957260 {e : ℕ} (P : σ → MvPolynomial σ L) (hP : ∀ j, (P j).totalDegree ≤ e)
    [Module.Finite (Algebra.adjoin L (Set.range P)) (MvPolynomial σ L)] (i : σ) :
    (minpoly (Algebra.adjoin L (Set.range P)) (X i : MvPolynomial σ L)).natDegree ≤ (Fintype.card σ * e + 1) ^ Fintype.card σ := by
  classical
  have w465623 := (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite L P (by simp)).1
  have : IsIntegrallyClosed (Algebra.adjoin L (Set.range P)) := .of_equiv w465623.aevalEquiv.toRingEquiv
  generalize hD : (Fintype.card σ * e + 1) ^ Fintype.card σ = D
  by_contra c
  have h1 := w514506 (Algebra.IsIntegral.isIntegral (X i : MvPolynomial σ L)) (Nat.succ_le_of_lt (not_le.1 c))
  have h2 := ((basisMonomials σ L).linearIndependent.comp _ (w712045 (m := D))).map' w465623.aevalEquiv.toLinearMap
    w465623.aevalEquiv.toLinearEquiv.ker
  have h3 := linearIndependent_le_span_aux' _ (linearIndependent_smul h2 h1)
    (Set.range fun u : σ → Fin (D * (Fintype.card σ * e + 1) + 1) => monomial (ex u) (1 : L)) (by
      rintro _ ⟨⟨u, a⟩, rfl⟩
      refine v049065 _ _ fun α hα => Submodule.subset_span (w471959 fun l =>
        (monomial_le_degreeOf l hα).trans ((degreeOf_le_totalDegree _ l).trans ?_))
      show (aeval P (monomial (ex u) (1 : L)) * X i ^ (a : ℕ)).totalDegree ≤ _
      rw [aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _, mul_add, mul_one]
      refine (totalDegree_mul _ _).trans (Nat.add_le_add ((totalDegree_finsetProd _ _).trans
        ((Finset.sum_le_card_nsmul _ _ (D * e) fun j _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul (u j).is_le (hP j))).trans
          (le_of_eq ?_))) ((totalDegree_X_pow _ _).trans_le a.is_le))
      rw [Finset.card_univ, smul_eq_mul]
      ring)
  have h4 := h3.trans (Fintype.card_range_le _)
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at h4
  have h5 : (D * (Fintype.card σ * e + 1) + 1) ^ Fintype.card σ ≤ (D + 1) ^ Fintype.card σ * D := by
    nth_rw 3 [← hD]
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by nlinarith [Nat.zero_le (Fintype.card σ * e)]) _
  exact Nat.not_succ_le_self D (Nat.le_of_mul_le_mul_left (h4.trans h5) (by positivity))

theorem w388209 {e : ℕ} (he : 0 < e) (P : σ → MvPolynomial σ L) (hP : ∀ j, (P j).IsHomogeneous e)
    (h : ∀ i, ∃ k : ℕ, X i ^ k ∈ Ideal.span (Set.range P)) (i : σ) :
    X i ^ (Fintype.card σ * e + 1) ^ Fintype.card σ ∈ Ideal.span (Set.range P) := by
  choose k hk using h
  choose G g1 g2 using fun i => v111333 (k := ∑ i, k i) he P hP (isHomogeneous_X_pow i _) (Ideal.pow_mem_of_pow_mem _ (hk i)
    ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_succ _)))
  have := fin P G g1 g2
  let π := Ideal.Quotient.mkₐ L (Ideal.span (Set.range P))
  let ρ := π.toRingHom.comp (algebraMap (Algebra.adjoin L (Set.range P)) (MvPolynomial σ L))
  have le : Algebra.adjoin L (Set.range P) ≤ Subalgebra.comap π ⊥ := Algebra.adjoin_le fun p hp => by
    have : π p = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span hp)
    show π p ∈ (⊥ : Subalgebra L _)
    rw [this]
    exact zero_mem _
  obtain ⟨q, w087246, w105579, w358612⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := algebraMap L _) ((Polynomial.lifts_iff_coeff_lifts _).2 fun m => by
    rw [Polynomial.coeff_map]
    exact Algebra.mem_bot.1 (le (Subtype.prop _))) ((minpoly.monic (Algebra.IsIntegral.isIntegral (X i : MvPolynomial σ L))).map ρ)
  refine Ideal.Quotient.eq_zero_iff_mem.1 ((map_pow π _ _).trans (v509967 (k := k i)
    ((map_pow π _ _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 (hk i))) w358612.ne_zero ?_
    (w105579.trans_le (Polynomial.natDegree_map_le.trans (v957260 P (fun j => (hP j).totalDegree_le) i)))))
  rw [← Polynomial.eval_map_algebraMap, w087246, Polynomial.eval_map]
  exact (Polynomial.hom_eval₂ _ _ π.toRingHom _).symm.trans ((congrArg π (minpoly.aeval _ _)).trans (map_zero π))

end w341306.w618655.v634011
