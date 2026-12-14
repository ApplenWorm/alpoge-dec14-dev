module
public import P.M81500
public import P.M09964
import P.M82382

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace w439130.w250134

namespace Frame

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {η : Frame F K}
  {l : HeightOneSpectrum (𝓞 F)}

variable (η l) in
structure w549286 (W : ValuationSubring K) (y : K) (G : F[X][Y]) : Prop where
  w284285 : w309741 η.T y G
  w509576 : ∀ c : F, l.valuation F c ≤ 1 → algebraMap F K c ∈ W
  w560129 : η.T ∈ W
  w472990 : y ∈ W
  w150617 : ∀ A : F[X][Y], A.natDegree < η.v838020 → aevalAeval η.T y A ∈ W →
    ∀ j, w085742 l (A.coeff j)
  w368504 : (aevalAeval η.T y (derivative G))⁻¹ ∈ W

variable {W : ValuationSubring K} {y : K} {G : F[X][Y]}

private theorem w549286.w009237 (h : η.w549286 l W y G) : η.w962523 l ≤ W.toSubring := by
  refine Subring.closure_le.2 ?_
  rintro _ (⟨c, hc, rfl⟩ | rfl)
  · exact h.w509576 c hc
  · exact h.w560129

theorem w549286.w855179 (h : η.w549286 l W y G) {u : K} (hu : u ∈ η.v942309 l) : u ∈ W := by
  obtain ⟨p, hm, hp⟩ := w584839.1 hu
  have hW : IsIntegral W u :=
    ⟨p.map (Subring.inclusion h.w009237), hm.map _, by rw [eval₂_map]; exact hp⟩
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.1 hW
  exact hw ▸ w.2

private theorem v559863 (x : F) :
    l.valuation F x ≤ 1 ↔ NumberField.HeightOneSpectrum.adicAbv F l x ≤ 1 := by
  rw [NumberField.HeightOneSpectrum.adicAbv_def, NNReal.coe_le_one,
    WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal l)]

private theorem w607457 (Q : F[X]) :
    w085742 l Q ↔ Q.gaussNorm (NumberField.HeightOneSpectrum.adicAbv F l) 1 ≤ 1 := by
  refine ⟨fun h => ?_, fun h i => (v559863 _).2 ?_⟩
  · obtain ⟨i, hi⟩ := Q.exists_eq_gaussNorm (NumberField.HeightOneSpectrum.adicAbv F l) 1
    rw [hi, one_pow, mul_one]
    exact (v559863 _).1 (h i)
  · simpa using (Q.le_gaussNorm (NumberField.HeightOneSpectrum.adicAbv F l) zero_le_one i).trans h

private theorem w424088 {D q : F[X]} (hD : w085742 l D) {i : ℕ} (hi : D.coeff i = 1)
    (e : ℕ) (h : w085742 l (D ^ e * q)) : w085742 l q := by
  have hna := NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv F l
  have h1 : D.gaussNorm (NumberField.HeightOneSpectrum.adicAbv F l) 1 = 1 :=
    le_antisymm ((w607457 D).1 hD) (by simpa [hi] using D.le_gaussNorm (NumberField.HeightOneSpectrum.adicAbv F l) zero_le_one i)
  have key : ∀ e, (D ^ e * q).gaussNorm (NumberField.HeightOneSpectrum.adicAbv F l) 1 =
      q.gaussNorm (NumberField.HeightOneSpectrum.adicAbv F l) 1 := by
    intro e
    induction e with
    | zero => simp
    | succ e ih => rw [pow_succ', mul_assoc, gaussNorm_mul hna one_pos, h1, one_mul, ih]
  rw [w607457] at h ⊢
  rwa [key] at h

private theorem w263316 {L ι : Type} [Field L] [Fintype ι] [DecidableEq ι] (M : Matrix ι ι L)
    (c : L) (j : ℕ) : (c • M).charpoly.coeff j = c ^ (Fintype.card ι - j) * M.charpoly.coeff j := by
  rcases le_or_gt j (Fintype.card ι) with hj | hj
  · have w501435 : (c • M).charpoly.reverse = M.charpoly.reverse.comp (C c * X) := by
      rw [Matrix.reverse_charpoly, Matrix.reverse_charpoly, Matrix.charpolyRev, Matrix.charpolyRev,
        ← coe_compRingHom_apply, RingHom.map_det]
      congr 1
      refine Matrix.ext fun a b => ?_
      by_cases hab : a = b <;> simp [hab, sub_comp, mul_comp, C_mul] <;> ring
    have := congrArg (coeff · (Fintype.card ι - j)) w501435
    simp only [coeff_reverse, comp_C_mul_X_coeff, Matrix.charpoly_natDegree_eq_dim,
      revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hj] at this
    rw [this, mul_comm]
  · rw [coeff_eq_zero_of_natDegree_lt, coeff_eq_zero_of_natDegree_lt, mul_zero] <;>
      rwa [Matrix.charpoly_natDegree_eq_dim]

private theorem w210453 {D : F[X]} {u : K} (hu : η.v024771 u) (w573381 : η.v024771 (aeval η.T D * u))
    (j : ℕ) : (η.v167555 (aeval η.T D * u)).coeff j = D ^ (η.v838020 - j) * (η.v167555 u).coeff j := by
  have hinj : Function.Injective (aeval (AdjoinSimple.gen F η.T) : F[X] →ₐ[F] F⟮η.T⟯) := by
    refine Function.Injective.of_comp (f := algebraMap F⟮η.T⟯ K) ?_
    convert transcendental_iff_injective.1 η.transcendental using 1
    ext p
    exact (aeval_algebraMap_apply K _ p).symm.trans (by rw [AdjoinSimple.algebraMap_gen])
  have e : ∀ {w : K}, η.v024771 w → ∀ j, aeval (AdjoinSimple.gen F η.T) ((η.v167555 w).coeff j) =
      (Algebra.lmul F⟮η.T⟯ K w).charpoly.coeff j := fun hw j => by
    rw [← hw.w895572, coeff_map]
    rfl
  have w575570 : aeval η.T D * u = aeval (AdjoinSimple.gen F η.T) D • u := by
    rw [Algebra.smul_def, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  let b := Module.finBasis F⟮η.T⟯ K
  apply hinj
  rw [e w573381, w575570, map_smul, ← LinearMap.charpoly_toMatrix _ b, map_smul, w263316, Fintype.card_fin,
    LinearMap.charpoly_toMatrix, map_mul, map_pow, e hu]
  rfl

omit [NumberField F] in
private theorem w601936 (hp : w309741 η.T y G) (u : K) :
    ∃ D : F[X], aeval η.T D ≠ 0 ∧ ∃ A : F[X][Y], aeval η.T D * u = aevalAeval η.T y A := by
  obtain ⟨pb, hgen, -⟩ := hp.w722859
  have hu : u ∈ Algebra.adjoin F⟮η.T⟯ {y} := by rw [← hgen, pb.adjoin_gen_eq_top]; trivial
  induction hu using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff.1 hx]
    exact ⟨1, by simp, Y, by simp⟩
  | algebraMap r =>
    obtain ⟨a, b, hr⟩ := (mem_adjoin_simple_iff _ _).1 r.2
    by_cases hb : aeval η.T b = 0
    · exact ⟨1, by simp, 0, by simp [IntermediateField.algebraMap_apply, hr, hb]⟩
    · exact ⟨b, hb, C a, by rw [aevalAeval_C, IntermediateField.algebraMap_apply, hr, mul_div_cancel₀ _ hb]⟩
  | add x x' _ _ hx hx' =>
    obtain ⟨D, hD, A, hA⟩ := hx
    obtain ⟨D', hD', A', hA'⟩ := hx'
    refine ⟨D * D', by rw [map_mul]; exact mul_ne_zero hD hD', C D' * A + C D * A', ?_⟩
    simp only [map_add, map_mul, aevalAeval_C]
    rw [← hA, ← hA']
    ring
  | mul x x' _ _ hx hx' =>
    obtain ⟨D, hD, A, hA⟩ := hx
    obtain ⟨D', hD', A', hA'⟩ := hx'
    refine ⟨D * D', by rw [map_mul]; exact mul_ne_zero hD hD', A * A', ?_⟩
    rw [map_mul, map_mul, ← hA, ← hA']
    ring

private theorem w478821 (hp : w309741 η.T y G) (u : K) :
    ∃ D : F[X], w085742 l D ∧ (∃ i, D.coeff i = 1) ∧
      ∃ A : F[X][Y], A.natDegree < η.v838020 ∧ aeval η.T D * u = aevalAeval η.T y A := by
  obtain ⟨D, hD, A, hA⟩ := w601936 hp u
  have hD0 : D ≠ 0 := by rintro rfl; simp at hD
  obtain ⟨i, hi, hmax⟩ := D.support.exists_max_image (fun i => l.valuation F (D.coeff i))
    (nonempty_support_iff.2 hD0)
  have hci : D.coeff i ≠ 0 := mem_support_iff.1 hi
  have w245098 : ∀ B : F[X][Y], aevalAeval η.T y (B %ₘ G) = aevalAeval η.T y B := fun B => by
    conv_rhs => rw [← modByMonic_add_div B G]
    rw [map_add, map_mul, hp.aeval_eq_zero, zero_mul, add_zero]
  refine ⟨C (D.coeff i)⁻¹ * D, fun j => ?_, ⟨i, by simp [hci]⟩, (C (C (D.coeff i)⁻¹) * A) %ₘ G, ?_, ?_⟩
  · rw [coeff_C_mul, map_mul, map_inv₀, mul_comm, ← div_eq_mul_inv,
      div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hci))]
    by_cases hj : j ∈ D.support
    · exact hmax j hj
    · rw [notMem_support_iff.1 hj, map_zero]
      exact zero_le
  · have w417284 : G ≠ 1 := fun h1 => by simpa [h1] using hp.v708298
    exact (natDegree_modByMonic_lt _ hp.monic w417284).trans_eq hp.natDegree_eq
  · rw [w245098, map_mul, map_mul, aevalAeval_C, aeval_C, mul_assoc, hA]

private theorem w900506 (hy : y ∈ η.v942309 l) {A : F[X][Y]}
    (hA : ∀ j, w085742 l (A.coeff j)) : aevalAeval η.T y A ∈ η.v942309 l := by
  rw [A.as_sum_range_C_mul_X_pow, map_sum]
  refine Subring.sum_mem _ fun j _ => ?_
  rw [map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
  exact Subring.mul_mem _ (w708562 (hA j)) (Subring.pow_mem _ hy _)

private theorem w549286.w345977 (h : η.w549286 l W y G) : y ∈ η.v942309 l := by
  have hG := h.w284285.monic
  refine w228344.2 ⟨G, hG, fun j => ?_, h.w284285.aeval_eq_zero⟩
  rcases eq_or_ne j G.natDegree with rfl | hj
  · intro i
    rw [hG.coeff_natDegree, coeff_one]
    split_ifs <;> simp
  · have w107972 : aevalAeval η.T y G.eraseLead = -(y ^ G.natDegree) := by
      have e := congrArg (aevalAeval η.T y) G.eraseLead_add_monomial_natDegree_leadingCoeff
      rw [map_add, h.w284285.aeval_eq_zero, hG.leadingCoeff, ← C_mul_X_pow_eq_monomial, map_mul, map_pow,
        aevalAeval_C, aevalAeval_Y, map_one, one_mul] at e
      linear_combination e
    have w795580 : G.eraseLead.natDegree < η.v838020 := by
      refine lt_of_lt_of_eq ?_ h.w284285.natDegree_eq
      rcases G.eraseLead_natDegree_lt_or_eraseLead_eq_zero with hlt | h0
      · exact hlt
      · rw [h0, natDegree_zero]
        exact h.w284285.v708298
    have := h.w150617 _ w795580 (by rw [w107972]; exact neg_mem (pow_mem h.w472990 _)) j
    rwa [eraseLead_coeff_of_ne _ hj] at this

theorem w549286.w584839 (h : η.w549286 l W y G) {u : K} (hu : η.v024771 u) (hW : u ∈ W) :
    u ∈ η.v942309 l := by
  obtain ⟨D, hD, ⟨i, hi⟩, A, w526915, hA⟩ := w478821 (l := l) h.w284285 u
  have w102958 : aeval η.T D ∈ W := h.w855179 (w708562 hD)
  have w539986 := h.w150617 A w526915 (by rw [← hA]; exact mul_mem w102958 hW)
  have w573381 : aeval η.T D * u ∈ η.v942309 l := hA ▸ w900506 h.w345977 w539986
  refine w228344.2 ⟨η.v167555 u, w802296 u, fun j => ?_, hu.w140837⟩
  have := w896921 w573381 j
  rw [w210453 hu (w205679 w573381)] at this
  exact w424088 hD hi _ this

theorem w549286.w898148 (h : η.w549286 l W y G) : y ∈ η.v942309 l :=
  h.w584839 (v063466.2 ⟨G, h.w284285.monic, h.w284285.aeval_eq_zero⟩) h.w472990

end Frame

end w439130.w250134
