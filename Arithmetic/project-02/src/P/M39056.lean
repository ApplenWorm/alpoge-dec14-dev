import Mathlib.Tactic
import P.M83666
import P.M05755
import P.M73002

namespace w403962.v227629

open NumberField
section
variable {F : w982096} [NumberField F] {l : ℕ} [Fact l.Prime]

theorem w992048 {m m' : ℕ} {g : RingAut w456366} (h : w027720 m' g)
    (hm : m ≤ m') :
    w027720 m g :=
  have ⟨p, hp, e, h1, h2⟩ := h
  ⟨p, hp, e, hm.trans_lt h1, h2⟩

end

end w403962.v227629

namespace w403962.v227629

variable {l : ℕ} [hl : Fact l.Prime] (τ : ℤ√2 →+* PadicAlgCl l)
variable {τ}
variable {k : w982096}

theorem w777839 (M : w982096) [NumberField M] :
    ∃ S : Finset w456366, ∀ g : RingAut w456366, (∀ a ∈ S, g a = a) → g ∈ w558530 M := by
  classical
  let b := Module.finBasis ℚ M
  refine ⟨Finset.univ.image fun i => (b i : w456366), fun g hg z hz => ?_⟩
  have e : z = ∑ i, (b.repr ⟨z, hz⟩ i : w456366) * (b i : w456366) := by
    have := congrArg (algebraMap M w456366) (b.sum_repr ⟨z, hz⟩)
    rw [map_sum] at this
    refine this.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [Rat.smul_def, map_mul, map_ratCast]; rfl
  rw [e, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_ratCast, hg _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))]

end w403962.v227629

namespace w403962.v227629.w877358

open NumberField Module IntermediateField Polynomial
variable {p : ℕ} [hp : Fact p.Prime]

def w320368 (p : ℕ) [Fact p.Prime] : Set (PadicAlgCl p) := {ζ | ∃ N, ¬ p ∣ N ∧ ζ ^ N = 1}

theorem w546382 {ζ : PadicAlgCl p} {N : ℕ} (hN : ¬ p ∣ N) (h : ζ ^ N = 1) :
    ‖ζ‖ = 1 := by
  have h0 : N ≠ 0 := by rintro rfl; simp at hN
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) h0).1 (by rw [← norm_pow, h, norm_one])

theorem w034869 {ζ ξ : PadicAlgCl p} {N : ℕ} (hN : ¬ p ∣ N) (h : ζ ^ N = 1)
    (h' : ξ ^ N = 1)
    (w713276 : ζ ≠ ξ) : 1 ≤ ‖ζ - ξ‖ := by
  by_contra h1
  have h2 := w546382 hN h'
  have h0 : ξ ≠ 0 := by rintro rfl; simp at h2
  have h3 : (ζ / ξ) ^ N = 1 := by rw [div_pow, h, h', div_one]
  have h4 : ‖ζ / ξ - 1‖ < 1 := by rwa [div_sub_one h0, norm_div, h2, div_one, ← not_le]
  have h5 : ζ / ξ - 1 ≠ 0 := fun h => w713276 ((div_eq_one_iff_eq h0).1 (sub_eq_zero.1 h))
  generalize ζ / ξ = η at *
  have w911673 : ∀ i : ℕ, ‖η ^ i - 1‖ < 1 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show η ^ (i + 1) - 1 = η * (η ^ i - 1) + (η - 1) by ring]
      exact w666758 (by rwa [norm_mul, w546382 hN h3, one_mul]) h4
  have h7 : ∑ i ∈ Finset.range N, η ^ i = 0 := by
    have := geom_sum_mul η N
    rw [h3, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right h5
  have w376869 := w969967 (Finset.range N) one_pos fun i _ => w911673 i
  rw [Finset.sum_sub_distrib, h7] at w376869
  exact hN (v106995.w013709.1 (by simpa using w376869))

theorem w876166 {x : PadicAlgCl p} {N : ℕ} (hN : N ≠ 0)
    (h : ‖x ^ N - 1‖ < 1) :
    ∃ ζ, ζ ^ N = 1 ∧ ‖x - ζ‖ < 1 := by
  by_contra h1
  have hm : (X ^ N - C 1 : (PadicAlgCl p)[X]).Monic := monic_X_pow_sub_C 1 hN
  have h2 := (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic hm x
  simp only [eval_sub, eval_pow, eval_X, eval_C] at h2
  rw [h2] at h
  refine absurd h (not_lt.2 (Multiset.prod_induction (fun y : PadicAlgCl p => 1 ≤ ‖y‖) _
    (fun a b ha hb => ?_) (by simp) fun a ha => ?_))
  · rw [norm_mul]; exact one_le_mul_of_one_le_of_one_le ha hb
  · obtain ⟨ζ, h3, rfl⟩ := Multiset.mem_map.1 ha
    have h4 := (mem_roots hm.ne_zero).1 h3
    simp only [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at h4
    exact not_lt.1 fun h5 => h1 ⟨ζ, h4, h5⟩

theorem w710802 (E : IntermediateField ℚ_[p] (PadicAlgCl p))
    {x : PadicAlgCl p}
    (hx : x ∈ adjoin E (w320368 p)) : ∃ a : E, ‖x‖ = ‖(a : PadicAlgCl p)‖ := by
  obtain ⟨T, hT, hx⟩ := exists_finset_of_mem_adjoin hx
  have : Algebra.IsAlgebraic E (PadicAlgCl p) := Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) _
  have : FiniteDimensional E (adjoin E (T : Set (PadicAlgCl p))) :=
    finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  generalize hL : adjoin E (T : Set (PadicAlgCl p)) = L at *
  have w855606 := algHom_ext_of_eq_adjoin E (K := PadicAlgCl p) hL.symm
  have hsub : (T : Set (PadicAlgCl p)) ⊆ L := hL ▸ subset_adjoin E _
  have iso : ∀ (σ : L →ₐ[E] PadicAlgCl p) (y : L), ‖σ y‖ = ‖(y : PadicAlgCl p)‖ := by
    intro σ y
    have h1 := minpoly.algHom_eq (σ.restrictScalars ℚ_[p]) σ.injective y
    have h2 := minpoly.algHom_eq (L.val.restrictScalars ℚ_[p]) L.val.injective y
    exact congrArg spectralValue (h1.trans h2.symm)
  let M : Submonoid L :=
    { carrier := {y | ∃ N, ¬ p ∣ N ∧ y ^ N = 1}
      one_mem' := ⟨1, hp.out.not_dvd_one, one_pow _⟩
      mul_mem' := by
        rintro a b ⟨N, h1, h2⟩ ⟨N', h3, h4⟩
        refine ⟨N * N', fun h => (hp.out.dvd_mul.1 h).elim h1 h3, ?_⟩
        rw [mul_pow, pow_mul, h2, mul_comm N, pow_mul, h4, one_pow, one_pow, one_mul] }
  have hM : ∀ (σ : L →ₐ[E] PadicAlgCl p) (y : M), ‖σ y‖ = 1 := by
    rintro σ ⟨y, N, h1, h2⟩
    exact w546382 h1 (by rw [← map_pow, h2, map_one])
  by_contra h
  have := w708912 (fun σ : L →ₐ[E] PadicAlgCl p =>
    (σ : L →* PadicAlgCl p).comp M.subtype)
    le_rfl (fun σ y => (hM σ y).le) (fun σ τ w713276 => ?_) _ Finset.univ (fun σ => σ ⟨x, hx⟩) ‖x‖ rfl
    (fun y => ?_) L.val (Finset.mem_univ _)
  · simp at this
  · by_contra h1
    refine w713276 (w855606 fun t ht => ?_)
    obtain ⟨N, h2, h3⟩ := hT ht
    have h4 : (⟨t, hsub ht⟩ : L) ^ N = 1 := Subtype.ext h3
    by_contra h5
    refine h1 ⟨⟨⟨t, hsub ht⟩, N, h2, h4⟩, ?_⟩
    rw [one_mul]
    have w911673 : ∀ σ : L →ₐ[E] PadicAlgCl p, σ ⟨t, hsub ht⟩ ^ N = 1 := fun σ =>
      (map_pow σ _ N).symm.trans ((congrArg σ h4).trans (map_one σ))
    exact w034869 h2 (w911673 σ) (w911673 τ) h5
  · change ‖∑ σ : L →ₐ[E] PadicAlgCl p, σ ⟨x, hx⟩ * σ y‖ < _
    refine lt_of_le_of_ne (w333476 _ (norm_nonneg _) fun σ _ => ?_) fun h1 => h ?_
    · rw [norm_mul, hM, mul_one, iso]
    · refine ⟨Algebra.trace E L (⟨x, hx⟩ * y), ?_⟩
      rw [← h1]
      congr 1
      simp only [← map_mul]
      exact (trace_eq_sum_embeddings (PadicAlgCl p)).symm

theorem w897730 {k : Type} [Field k] [CharZero k] (ι : k →+* PadicAlgCl p)
    {a : PadicAlgCl p}
    (ha : a ∈ adjoin ℚ_[p] (Set.range ι)) : ∃ w, ‖a‖ = ‖ι w‖ := by
  have h1 : ∀ q : ℚ_[p], algebraMap ℚ_[p] (PadicAlgCl p) q ∈ ι.fieldRange.topologicalClosure := by
    intro q
    refine (Padic.denseRange_ratCast p).induction_on q
      (isClosed_closure.preimage (continuous_algebraMap _ _)) fun r => ?_
    exact ι.fieldRange.le_topologicalClosure ⟨r, by simp⟩
  have h2 : a ∈ closure (Set.range ι) :=
    (adjoin_le_iff (T := ι.fieldRange.topologicalClosure.toIntermediateField h1)).2
      ι.fieldRange.le_topologicalClosure ha
  rcases eq_or_ne a 0 with rfl | h0
  · exact ⟨0, by simp⟩
  obtain ⟨_, ⟨w, rfl⟩, hw⟩ := Metric.mem_closure_iff.1 h2 _ (norm_pos_iff.2 h0)
  exact ⟨w, (w731530 (by rwa [dist_eq_norm] at hw)).symm⟩

theorem w995603 : w011342 := by
  intro k _ p hp e z hz
  have : IsAlgClosure ℚ w456366 := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ w456366 := IsAlgClosure.isGalois ℚ w456366
  let ι : k →+* PadicAlgCl p := e.comp (algebraMap k w456366)
  let E := adjoin ℚ_[p] (Set.range ι)
  have : Algebra.IsAlgebraic E (PadicAlgCl p) := Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) _
  have : IsAlgClosure E (PadicAlgCl p) := ⟨inferInstance, inferInstance⟩
  have : IsGalois E (PadicAlgCl p) := IsAlgClosure.isGalois _ _
  suffices h : e z ∈ adjoin E (w320368 p) by
    obtain ⟨a, ha⟩ := w710802 E h
    obtain ⟨w, hw⟩ := w897730 ι a.2
    exact ⟨w, ha.trans hw⟩
  rw [← InfiniteGalois.fixedField_fixingSubgroup (adjoin E (w320368 p)),
    mem_fixedField_iff]
  intro γ hγ
  rw [IntermediateField.mem_fixingSubgroup_iff] at hγ
  have iso : ∀ x, ‖γ x‖ = ‖x‖ := fun x =>
    (spectralNorm_eq_of_equiv (γ.restrictScalars ℚ_[p]) x).symm
  let _ : Algebra w456366 (PadicAlgCl p) := e.toAlgebra
  have : IsScalarTower ℚ w456366 (PadicAlgCl p) :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let φ : w456366 →ₐ[ℚ] PadicAlgCl p := ((γ : PadicAlgCl p →+* PadicAlgCl p).comp e).toRatAlgHom
  have h3 : ∀ x, e (φ.restrictNormal' w456366 x) = γ (e x) :=
    fun x => φ.restrictNormal_commutes w456366 x
  let g : w558530 k := ⟨(φ.restrictNormal' w456366).toRingEquiv, fun w hw => e.injective
    ((h3 w).trans (γ.commutes ⟨e w, subset_adjoin _ _ ⟨⟨w, hw⟩, rfl⟩⟩))⟩
  have h4 : ∀ x, e (g.1 x) = γ (e x) := h3
  rw [← h4, hz g fun x hx => ?_]
  rw [pow_one, map_sub, h4]
  rcases hx.eq_or_lt with h5 | h5
  · have : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
    have : NumberField ℚ⟮x⟯ := ⟨⟩
    obtain ⟨N, w911673, h7, -, w376869⟩ :=
      w193063 (e.comp (algebraMap ℚ⟮x⟯ w456366))
    obtain ⟨ζ, w004267, w754179⟩ :=
      w876166 w911673 (w376869 ⟨x, mem_adjoin_simple_self ℚ x⟩ h5)
    replace w754179 : ‖e x - ζ‖ < 1 := w754179
    have w206190 := w190484 ((iso _).trans_lt w754179) w754179
    rwa [map_sub, hγ ζ (subset_adjoin _ _ ⟨N, h7, w004267⟩), sub_sub_sub_cancel_right] at w206190
  · exact w190484 ((iso _).trans_lt h5) h5

end w403962.v227629.w877358

namespace w403962.v227629

open MvPolynomial
variable {J : Type} [Fintype J] {ι : J → Type} [∀ j, Fintype (ι j)]

theorem w636180 {σ : Type} (k : w982096)
    (f : MvPolynomial σ w456366) :
    ∃ T : Finset (MvPolynomial σ w456366), (∀ m ∈ T, ∀ d, m.coeff d ∈ k) ∧
      f ∈ Ideal.span (T : Set (MvPolynomial σ w456366)) ∧
      ∀ x : σ → w456366, (∀ g : w558530 k, eval (fun i => g.1 (x i)) f = 0) → ∀ m ∈ T,
        eval x m = 0 := by
  classical
  obtain ⟨b, h1, -, h2, h3⟩ := exists_linearIndepOn_id_extension
    (linearIndepOn_empty (FixedPoints.subfield (w558530 k) w456366) id)
      (Set.empty_subset (f.coeffs : Set w456366))
  lift b to Finset w456366 using f.coeffs.finite_toSet.subset h1
  have h4 : ∀ d, ∃ c : w456366 → FixedPoints.subfield (w558530 k) w456366, ∑ a ∈ b,
    c a • a = f.coeff d :=
    fun d => by
      by_cases h : f.coeff d = 0
      · exact ⟨0, by simp [h]⟩
      · obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.1 (h2 (coeff_mem_coeffs d h))
        exact ⟨c, hc⟩
  choose c hc using h4
  let F : w456366 → MvPolynomial σ w456366 :=
    fun a => ∑ d ∈ f.support, monomial d (c d a : w456366)
  have h5 : f = ∑ a ∈ b, C a * F a := by
    simp only [F, Finset.mul_sum, C_mul_monomial]
    rw [Finset.sum_comm]
    refine f.as_sum.trans (Finset.sum_congr rfl fun d _ => ?_)
    rw [← map_sum, ← hc]
    exact congrArg _ (Finset.sum_congr rfl fun a _ => mul_comm _ _)
  refine ⟨b.image F, ?_, h5 ▸ Ideal.sum_mem _ fun a ha => Ideal.mul_mem_left _ _
    (Ideal.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem F ha))), fun x hx => ?_⟩
  · simp only [Finset.forall_mem_image, F, coeff_sum, coeff_monomial]
    refine fun a _ d => sum_mem fun d' _ => ?_
    split_ifs
    · exact w309649 k (c d' a).2
    · exact zero_mem _
  · rw [Finset.forall_mem_image]
    refine linearIndepOn_finset_iff.1 (FixedPoints.linearIndependent_smul_of_linearIndependent
      (w558530 k) w456366 h3) (fun a => eval x (F a)) (funext fun g => ?_)
    have w911673 := congrArg g.1 (hx g⁻¹)
    rw [h5, map_zero, map_sum, map_sum] at w911673
    rw [Finset.sum_apply]
    refine (Finset.sum_congr rfl fun a _ => ?_).trans w911673
    have h7 : ∀ d, g.1 (c d a) = c d a := fun d => (c d a).2 g
    have w376869 : ∀ y, g.1 (g⁻¹.1 y) = y := fun y => g.1.apply_symm_apply y
    simp only [F, map_mul, eval_C, map_sum, eval_monomial, Finsupp.prod, map_prod, map_pow, h7, w376869]
    exact mul_comm _ _

end w403962.v227629
