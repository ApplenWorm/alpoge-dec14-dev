import P.M36082

noncomputable section

open MvPolynomial NumberField Module Height

namespace w439130.w733592.w973880

private lemma w092829 {A : Type*} [CommRing A] [Nontrivial A] {n : ℕ}
    {g : Polynomial ℤ} (hg : g.Monic) (w795580 : g.natDegree = n) {y : A}
    (hy : Polynomial.aeval y g = 0) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · rw [h, Polynomial.Monic.natDegree_eq_zero hg] at w795580
    simp [w795580] at hy
  · exact h

private lemma w230622 {n : ℕ} {g : Polynomial ℤ} {B : ℝ} (hg : g.Monic)
    (w795580 : g.natDegree = n) (hB0 : 0 ≤ B) (hB : ∀ i < n, |(g.coeff i : ℝ)| ≤ B) {z : ℂ}
    (hz : Polynomial.aeval z g = 0) : ‖z‖ ≤ 1 + n * B := by
  by_contra h
  rw [not_le] at h
  have w143865 : (0 : ℝ) ≤ n * B := mul_nonneg (Nat.cast_nonneg n) hB0
  have h1 : 1 < ‖z‖ := by linarith
  have hlead : g.coeff n = 1 := by rw [← w795580]; exact hg.coeff_natDegree
  have hsum : (∑ i ∈ Finset.range n, (g.coeff i : ℂ) * z ^ i) + z ^ n = 0 := by
    rw [← hz, Polynomial.aeval_eq_sum_range, w795580, Finset.sum_range_succ, hlead]
    simp [zsmul_eq_mul]
  rcases n with _ | n
  · simp at hsum
  have hle : ‖z‖ ^ (n + 1) ≤ (n + 1 : ℕ) * B * ‖z‖ ^ n := by
    have heq : z ^ (n + 1) = -∑ i ∈ Finset.range (n + 1), (g.coeff i : ℂ) * z ^ i := by
      linear_combination hsum
    calc ‖z‖ ^ (n + 1) = ‖∑ i ∈ Finset.range (n + 1), (g.coeff i : ℂ) * z ^ i‖ := by
          rw [← norm_pow, heq, norm_neg]
      _ ≤ ∑ i ∈ Finset.range (n + 1), ‖(g.coeff i : ℂ) * z ^ i‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.range (n + 1), B * ‖z‖ ^ n := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [norm_mul, norm_pow, Complex.norm_intCast]
          have hi' : i < n + 1 := Finset.mem_range.1 hi
          exact mul_le_mul (hB i hi') (pow_le_pow_right₀ h1.le (by omega)) (by positivity) hB0
      _ = (n + 1 : ℕ) * B * ‖z‖ ^ n := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hpos : 0 < ‖z‖ ^ n := by positivity
  have : ‖z‖ ≤ (n + 1 : ℕ) * B := by
    rw [pow_succ] at hle
    exact le_of_mul_le_mul_right (by linarith) hpos
  linarith

private lemma w820139 {E : Type*} [Field E] [CharZero E] {n : ℕ} {g : Polynomial ℤ}
    (hg : g.Monic) (w795580 : g.natDegree = n) {y : E} (hy : Polynomial.aeval y g = 0) (e : ℕ) :
    y ^ e ∈ Submodule.span ℚ (Set.range fun i : Fin n => y ^ (i : ℕ)) := by
  set G := g.map (algebraMap ℤ ℚ) with hG
  have w723505 : G.Monic := hg.map _
  have w779249 : G.natDegree = n := by rw [hG, hg.natDegree_map, w795580]
  have w312585 : Polynomial.aeval y G = 0 := by rw [hG, Polynomial.aeval_map_algebraMap, hy]
  have w417284 : G ≠ 1 := by
    intro h
    rw [h, map_one] at w312585
    exact one_ne_zero w312585
  have hlt : (Polynomial.X ^ e %ₘ G).natDegree < n :=
    w779249 ▸ Polynomial.natDegree_modByMonic_lt _ w723505 w417284
  have w107972 : y ^ e = Polynomial.aeval y (Polynomial.X ^ e %ₘ G) := by
    rw [Polynomial.aeval_modByMonic_eq_self_of_root w312585]; simp
  rw [w107972, Polynomial.aeval_eq_sum_range' hlt]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨⟨i, Finset.mem_range.1 hi⟩, rfl⟩

private def w128738 {E : Type*} [Field E] {m n : ℕ} (x : Fin m → E)
    (α : Fin m → Fin n) : E :=
  ∏ k, x k ^ (α k : ℕ)

private lemma w351833 {E : Type*} [Field E] [CharZero E] {n m : ℕ}
    {g : Polynomial ℤ} {x : Fin m → E} (hg : g.Monic) (w795580 : g.natDegree = n)
    (hx : ∀ k, Polynomial.aeval (x k) g = 0) (hgen : Algebra.adjoin ℚ (Set.range x) = ⊤) :
    Submodule.span ℚ (Set.range (w128738 (n := n) x)) = ⊤ := by
  classical
  let S := Submodule.span ℚ (Set.range (w128738 (n := n) x))
  have hmul : ∀ k, ∀ s ∈ S, x k * s ∈ S := by
    intro k
    have key : ∀ α : Fin m → Fin n, x k * w128738 x α ∈ S := by
      intro α
      let R := ∏ j ∈ Finset.univ.erase k, x j ^ (α j : ℕ)
      have hα : w128738 x α = x k ^ (α k : ℕ) * R :=
        (Finset.mul_prod_erase _ _ (Finset.mem_univ k)).symm
      have w500772 : ∀ i : Fin n, x k ^ (i : ℕ) * R ∈ S := by
        intro i
        have h : w128738 x (Function.update α k i) = x k ^ (i : ℕ) * R := by
          rw [w128738, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
            Function.update_self]
          congr 1
          refine Finset.prod_congr rfl fun j hj => ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [← h]
        exact Submodule.subset_span ⟨_, rfl⟩
      have w477261 : Submodule.span ℚ (Set.range fun i : Fin n => x k ^ (i : ℕ)) ≤
          S.comap (LinearMap.mulRight ℚ R) := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact w500772 i
      have h := w477261 (w820139 hg w795580 (hx k) ((α k : ℕ) + 1))
      rw [hα, ← mul_assoc, ← pow_succ']
      exact h
    have hS : S ≤ S.comap (LinearMap.mulLeft ℚ (x k)) :=
      Submodule.span_le.2 (by rintro _ ⟨α, rfl⟩; exact key α)
    exact fun s hs => hS hs
  have w313712 : (1 : E) ∈ S := by
    refine Submodule.subset_span ⟨fun k => ⟨0, w092829 hg w795580 (hx k)⟩, ?_⟩
    simp [w128738]
  have w005232 : (Submonoid.closure (Set.range x) : Set E) ⊆ S := by
    intro z hz
    induction hz using Submonoid.closure_induction_left with
    | one => exact w313712
    | mul_left a ha b hb ih =>
      obtain ⟨k, rfl⟩ := ha
      exact hmul k _ ih
  have h : Subalgebra.toSubmodule (Algebra.adjoin ℚ (Set.range x)) ≤ S := by
    rw [Algebra.adjoin_eq_span]
    exact Submodule.span_le.2 w005232
  rw [hgen, Algebra.top_toSubmodule] at h
  exact eq_top_iff.2 h

private lemma w362292 {E : Type*} [Field E] [NumberField E] {n m : ℕ}
    {g : Polynomial ℤ} {x : Fin m → E} {B : ℝ} (hg : g.Monic) (w795580 : g.natDegree = n)
    (hx : ∀ k, Polynomial.aeval (x k) g = 0) (hB0 : 0 ≤ B) (hB : ∀ i < n, |(g.coeff i : ℝ)| ≤ B)
    (σ : E →ₐ[ℚ] ℂ) (α : Fin m → Fin n) :
    ‖σ (w128738 x α)‖ ≤ (1 + n * B) ^ (n * m) := by
  have h1 : (1 : ℝ) ≤ 1 + n * B := by
    have : (0 : ℝ) ≤ n * B := mul_nonneg (Nat.cast_nonneg n) hB0
    linarith
  have w432456 : ∀ k, ‖σ (x k)‖ ≤ 1 + n * B := fun k =>
    w230622 hg w795580 hB0 hB (by
      simpa [hx k] using Polynomial.aeval_algHom_apply (σ.restrictScalars ℤ) (x k) g)
  calc ‖σ (w128738 x α)‖ = ∏ k, ‖σ (x k)‖ ^ (α k : ℕ) := by
        simp [w128738, map_prod, norm_prod, norm_pow]
    _ ≤ ∏ _k : Fin m, (1 + n * B) ^ n := by
        refine Finset.prod_le_prod₀ (fun k _ => by positivity) fun k _ => ?_
        exact (pow_le_pow_left₀ (norm_nonneg _) (w432456 k) _).trans
          (pow_le_pow_right₀ h1 (α k).isLt.le)
    _ = (1 + n * B) ^ (n * m) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]

private lemma w646512 {E : Type*} [Field E] [NumberField E]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Basis κ ℚ E) (hb : ∀ i, IsIntegral ℤ (b i)) :
    |(discr E : ℚ)| ≤ |Algebra.discr ℚ b| := by
  classical
  let e := (integralBasis E).reindex ((integralBasis E).indexEquiv b)
  have he : Algebra.discr ℚ e = discr E := by
    rw [coe_discr, Basis.coe_reindex, Algebra.discr_reindex]
  have hd : Algebra.discr ℚ b = (e.toMatrix b).det ^ 2 * discr E := by
    rw [← he, ← Algebra.discr_of_matrix_vecMul]
    congr 1
    exact (e.toMatrix_map_vecMul b).symm
  have hint : ∀ i j, IsIntegral ℤ (e.toMatrix b i j) := by
    intro i j
    rw [Basis.toMatrix_apply, Basis.repr_reindex_apply]
    let y : 𝓞 E := ⟨b j, (mem_integralClosure_iff ℤ E).2 (hb j)⟩
    have hy : algebraMap (𝓞 E) E y = b j := rfl
    have key := integralBasis_repr_apply (K := E) y (((integralBasis E).indexEquiv b).symm i)
    rw [hy] at key
    rw [key]
    exact isIntegral_algebraMap
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.1 (IsIntegral.det hint)
  have w713276 : Algebra.discr ℚ b ≠ 0 := Algebra.discr_not_zero_of_basis ℚ b
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [hd, ← hr] at w713276
    simp at w713276
  have hr1 : (1 : ℚ) ≤ (r : ℚ) ^ 2 := by
    have : (1 : ℤ) ≤ r ^ 2 := by
      have := Int.one_le_abs hr0
      nlinarith [abs_mul_abs_self r, sq_abs r]
    exact_mod_cast this
  rw [hd, ← hr, abs_mul, algebraMap_int_eq, eq_intCast,
    abs_of_nonneg (by positivity : (0 : ℚ) ≤ (r : ℚ) ^ 2)]
  exact le_mul_of_one_le_left (abs_nonneg _) hr1

theorem w096616 {E : Type} [Field E] [NumberField E] {n m : ℕ} {g : Polynomial ℤ}
    {x : Fin m → E} {B : ℝ} (hg : g.Monic) (w795580 : g.natDegree = n)
    (hx : ∀ k, Polynomial.aeval (x k) g = 0) (hgen : Algebra.adjoin ℚ (Set.range x) = ⊤)
    (hB0 : 0 ≤ B) (hB : ∀ i < n, |(g.coeff i : ℝ)| ≤ B) :
    finrank ℚ E ≤ n ^ m ∧
      Real.log |(discr E : ℝ)| ≤
        2 * (n ^ m : ℝ) * (Real.log (n ^ m : ℝ) + n * m * Real.log (1 + n * B)) := by
  classical
  have w477261 := w351833 hg w795580 hx hgen
  have hrank : finrank ℚ E ≤ n ^ m := by
    have h := finrank_range_le_card (R := ℚ) (w128738 (n := n) x)
    rw [Set.finrank, w477261, finrank_top] at h
    simpa using h
  refine ⟨hrank, ?_⟩
  obtain ⟨t, ht, w082701, hli⟩ :=
    exists_linearIndependent ℚ (Set.range (w128738 (n := n) x))
  have htop : ⊤ ≤ Submodule.span ℚ (Set.range ((↑) : t → E)) := by
    rw [Subtype.range_coe, w082701, w477261]
  let b := Basis.mk hli htop
  have : Finite t := (Set.finite_range _).subset ht
  let _ : Fintype t := Fintype.ofFinite t
  have w598188 : ∀ i, ∃ α, w128738 x α = b i := fun i => by
    obtain ⟨α, hα⟩ := ht i.2
    exact ⟨α, by rw [hα, Basis.mk_apply]⟩
  have w314189 : ∀ k, IsIntegral ℤ (x k) := fun k =>
    ⟨g, hg, by rw [← Polynomial.aeval_def]; exact hx k⟩
  have w741401 : ∀ i, IsIntegral ℤ (b i) := by
    intro i
    obtain ⟨α, hα⟩ := w598188 i
    rw [← hα, w128738]
    exact IsIntegral.prod _ fun k _ => (w314189 k).pow _
  set d := Fintype.card t with hd
  have w177687 : finrank ℚ E = d := finrank_eq_card_basis b
  let e : t ≃ (E →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq (by rw [AlgHom.card, w177687])
  have hdisc := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ b e
  set c : ℝ := (1 + n * B) ^ (n * m) with hc
  have h1 : (1 : ℝ) ≤ 1 + n * B := by
    have : (0 : ℝ) ≤ n * B := mul_nonneg (Nat.cast_nonneg n) hB0
    linarith
  have hc0 : 0 < c := pow_pos (by linarith) _
  let abv : AbsoluteValue ℂ ℝ := IsAbsoluteValue.toAbsoluteValue (norm : ℂ → ℝ)
  have hentry : ∀ i j, abv (Algebra.embeddingsMatrixReindex ℚ ℂ b e i j) ≤ c := by
    intro i j
    obtain ⟨α, hα⟩ := w598188 i
    simp only [abv, IsAbsoluteValue.toAbsoluteValue_apply, Algebra.embeddingsMatrixReindex,
      Algebra.embeddingsMatrix, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
      Equiv.refl_apply, Equiv.symm_symm, Matrix.of_apply, ← hα]
    exact w362292 hg w795580 hx hB0 hB _ α
  have w557112 := Matrix.det_le hentry
  simp only [abv, IsAbsoluteValue.toAbsoluteValue_apply, nsmul_eq_mul] at w557112
  rw [← hd] at w557112
  have h2 : ((|Algebra.discr ℚ b| : ℚ) : ℝ) =
      ‖(Algebra.embeddingsMatrixReindex ℚ ℂ b e).det‖ ^ 2 := by
    rw [← norm_pow, ← hdisc]
    simp
  have hD : |(discr E : ℝ)| ≤ ((d.factorial : ℝ) * c ^ d) ^ 2 := by
    have h := (Rat.cast_le (K := ℝ)).2 (w646512 b w741401)
    rw [h2] at h
    refine le_trans (by simpa using h) ?_
    exact pow_le_pow_left₀ (norm_nonneg _) w557112 2
  have hpos : 0 < |(discr E : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero E))
  have w463900 := Real.log_le_log hpos hD
  set L := Real.log (1 + n * B) with hL
  have w262360 : 0 ≤ L := Real.log_nonneg h1
  have w846386 : Real.log (((d.factorial : ℝ) * c ^ d) ^ 2) =
      2 * (Real.log (d.factorial : ℝ) + d * (n * m * L)) := by
    rw [Real.log_pow, Real.log_mul (Nat.cast_pos.2 (Nat.factorial_pos _)).ne' (pow_pos hc0 _).ne',
      Real.log_pow, hc, Real.log_pow]
    push_cast
    ring
  have w110546 : 1 ≤ d := w177687 ▸ Module.finrank_pos
  have w829904 : (1 : ℝ) ≤ d := by exact_mod_cast w110546
  have w490760 : (d : ℝ) ≤ (n : ℝ) ^ m := by
    have : d ≤ n ^ m := w177687 ▸ hrank
    exact_mod_cast this
  have hfac : Real.log (d.factorial : ℝ) ≤ d * Real.log d := by
    rw [← Real.log_pow]
    refine Real.log_le_log (Nat.cast_pos.2 (Nat.factorial_pos _)) ?_
    exact_mod_cast Nat.factorial_le_pow d
  have w223204 : (d : ℝ) * Real.log d ≤ (n : ℝ) ^ m * Real.log ((n : ℝ) ^ m) :=
    mul_le_mul w490760 (Real.log_le_log (by linarith) w490760) (Real.log_nonneg w829904) (by linarith)
  have hdm : (d : ℝ) * (n * m * L) ≤ (n : ℝ) ^ m * (n * m * L) :=
    mul_le_mul_of_nonneg_right w490760 (by positivity)
  rw [w846386] at w463900
  linarith

end w439130.w733592.w973880
