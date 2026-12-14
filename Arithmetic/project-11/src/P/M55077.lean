import P.M92319
section

noncomputable section
namespace w403962.w560503
open w439130 w439130.v447140.v804606
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

omit [NumberField K] in
private theorem w836580 (w : InfinitePlace K) (x : Fin n → K) : 0 ≤ w467041 w x :=
  Real.iSup_nonneg fun i => apply_nonneg w (x i)

private theorem w132141 (v : FinitePlace K) (x : Fin n → K) : 0 ≤ w369295 v x :=
  Real.iSup_nonneg fun i => apply_nonneg v (x i)

omit [NumberField K] in
private theorem w571129 (w : InfinitePlace K) (x : Fin n → K) (i : Fin n) :
    w (x i) ≤ w467041 w x :=
  le_ciSup (Finite.bddAbove_range fun i => w (x i)) i

private theorem w602516 (v : FinitePlace K) (x : Fin n → K) (i : Fin n) : v (x i) ≤ w369295 v x :=
  le_ciSup (Finite.bddAbove_range fun i => v (x i)) i

omit [NumberField K] in
private theorem w199414 (w : InfinitePlace K) (x : Fin n → K) (μ : K) :
    w467041 w (μ • x) = w μ * w467041 w x := by
  unfold w467041
  rw [Real.mul_iSup_of_nonneg (apply_nonneg w μ)]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]

private theorem w031093 (v : FinitePlace K) (x : Fin n → K) (μ : K) :
    w369295 v (μ • x) = v μ * w369295 v x := by
  unfold w369295
  rw [Real.mul_iSup_of_nonneg (apply_nonneg v μ)]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]

omit [NumberField K] in
private theorem w673785 (w : InfinitePlace K) {x : Fin n → K} (hx : x ≠ 0) :
    0 < w467041 w x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (InfinitePlace.pos_iff.mpr hi) (w571129 w x i)

private theorem w795287 (v : FinitePlace K) {x : Fin n → K} (hx : x ≠ 0) : 0 < w369295 v x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (FinitePlace.pos_iff.mpr hi) (w602516 v x i)

private theorem w674196 {x : Fin n → K} (hx : x ≠ 0) :
    (fun v : FinitePlace K => w369295 v x).HasFiniteMulSupport := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hS : (⋃ i ∈ {i : Fin n | x i ≠ 0},
      Function.mulSupport fun v : FinitePlace K => v (x i)).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun i hi => FinitePlace.hasFiniteMulSupport hi
  refine hS.subset ?_
  intro v w573381
  by_contra h
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Function.mem_mulSupport, not_exists,
    not_not] at h
  apply w573381
  refine le_antisymm (Real.iSup_le (fun i => ?_) zero_le_one) ((h i₀ hi₀).symm.le.trans
    (w602516 v x i₀))
  by_cases hi : x i = 0
  · simp [hi]
  · exact (h i hi).le

private theorem w547570 {x : Fin n → K} (hx : x ≠ 0) : 0 < w126728 x := by
  unfold w126728
  refine mul_pos (Finset.prod_pos fun w _ => pow_pos (w673785 w hx) _) ?_
  exact finprod_induction (fun t : ℝ => 0 < t) zero_lt_one (fun _ _ => mul_pos)
    fun v => w795287 v hx

private theorem w557070 {x : Fin n → K} {μ : K} (hμ : μ ≠ 0) (hx : x ≠ 0) :
    w126728 (μ • x) = w126728 x := by
  have hI : ∀ w : InfinitePlace K, w467041 w (μ • x) = w μ * w467041 w x :=
    fun w => w199414 w x μ
  have hF : ∀ v : FinitePlace K, w369295 v (μ • x) = v μ * w369295 v x := fun v => w031093 v x μ
  unfold w126728
  simp_rw [hI, hF, mul_pow, Finset.prod_mul_distrib]
  rw [finprod_mul_distrib (FinitePlace.hasFiniteMulSupport hμ) (w674196 hx)]
  have hP := prod_abs_eq_one hμ
  calc _ = ((∏ w : InfinitePlace K, w μ ^ w.mult) * ∏ᶠ v : FinitePlace K, v μ) *
        ((∏ w : InfinitePlace K, w467041 w x ^ w.mult) * ∏ᶠ v : FinitePlace K, w369295 v x) := by
          ring
    _ = _ := by rw [hP, one_mul]

private theorem w750244 (x : Fin n → K) {μ : K} (hμ : μ ≠ 0) : v818239 (μ • x) = v818239 x := by
  by_cases hx : x = 0
  · rw [hx, smul_zero]
  · unfold v818239
    rw [w557070 hμ hx]

private theorem w511433 (x : Fin n → K) (i₀ : Fin n) (h1 : x i₀ = 1) : 1 ≤ w126728 x := by
  unfold w126728
  have hI : ∀ w : InfinitePlace K, 1 ≤ w467041 w x := fun w => by
    simpa [h1] using w571129 w x i₀
  have hF : ∀ v : FinitePlace K, 1 ≤ w369295 v x := fun v => by
    simpa [h1] using w602516 v x i₀
  exact one_le_mul_of_one_le_of_one_le
    (Finset.one_le_prod₀ fun w _ => one_le_pow₀ (hI w)) (one_le_finprod hF)

private theorem w297631 {x : Fin n → K} (hx : x ≠ 0) : 0 ≤ v818239 x := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  rw [← w750244 x (inv_ne_zero hi₀)]
  unfold v818239
  refine div_nonneg (Real.log_nonneg (w511433 _ i₀ ?_)) (Nat.cast_nonneg _)
  exact inv_mul_cancel₀ hi₀

private theorem w206139 {m : ℕ} (x : Fin n → K) (e : Fin m ↪ Fin n)
    (hy : (fun i => x (e i)) ≠ 0) : v818239 (fun i => x (e i)) ≤ v818239 x := by
  have hx : x ≠ 0 := by
    rintro rfl
    exact hy rfl
  have hI : ∀ w : InfinitePlace K, w467041 w (fun i => x (e i)) ≤ w467041 w x := fun w =>
    Real.iSup_le (fun i => w571129 w x (e i)) (w836580 w x)
  have hF : ∀ v : FinitePlace K, w369295 v (fun i => x (e i)) ≤ w369295 v x := fun v =>
    Real.iSup_le (fun i => w602516 v x (e i)) (w132141 v x)
  have hR : w126728 (fun i => x (e i)) ≤ w126728 x := by
    unfold w126728
    refine mul_le_mul (Finset.prod_le_prod₀ (fun w _ => pow_nonneg (w836580 w _) _)
      fun w _ => pow_le_pow_left₀ (w836580 w _) (hI w) _) ?_
      (finprod_nonneg fun v => w132141 v _)
      (Finset.prod_nonneg fun w _ => pow_nonneg (w836580 w x) _)
    exact finprod_le_finprod₀ (w674196 hy) (fun v => w132141 v _)
      (w674196 hx) hF
  unfold v818239
  exact div_le_div_of_nonneg_right (Real.log_le_log (w547570 hy) hR) (Nat.cast_nonneg _)

private theorem w828349 {x : Fin n → K} {h : ℝ} (hx : x ≠ 0)
    (hint : ∀ j, IsIntegral ℤ (x j)) (hh : ∀ j, house (x j) ≤ Real.exp h) :
    v818239 x ≤ h := by
  have hI : ∀ w : InfinitePlace K, w467041 w x ≤ Real.exp h := fun w =>
    Real.iSup_le (fun i => ((InfinitePlace.norm_embedding_eq w (x i)).symm.le.trans
      (norm_embedding_le_house (x i) w.embedding)).trans (hh i)) (Real.exp_pos h).le
  have hF : ∀ v : FinitePlace K, w369295 v x ≤ 1 := fun v => by
    refine Real.iSup_le (fun i => ?_) zero_le_one
    let a : 𝓞 K := ⟨x i, hint i⟩
    have ha : v (a : K) ≤ 1 := by
      rw [← FinitePlace.norm_embedding_eq]
      exact FinitePlace.norm_le_one K v.maximalIdeal a
    exact ha
  have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hR : w126728 x ≤ Real.exp ((Module.finrank ℚ K : ℝ) * h) := by
    unfold w126728
    have h1 : ∏ᶠ v : FinitePlace K, w369295 v x ≤ 1 :=
      (finprod_induction (fun t : ℝ => 0 ≤ t ∧ t ≤ 1) ⟨zero_le_one, le_rfl⟩
        (fun _ _ ha hb => ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_left hb.1 ha.2).trans hb.2⟩)
        fun v => ⟨w132141 v x, hF v⟩).2
    have h2 : ∏ w : InfinitePlace K, w467041 w x ^ w.mult ≤
        ∏ w : InfinitePlace K, Real.exp h ^ w.mult :=
      Finset.prod_le_prod₀ (fun w _ => pow_nonneg (w836580 w x) _)
        fun w _ => pow_le_pow_left₀ (w836580 w x) (hI w) _
    have h3 : ∏ w : InfinitePlace K, Real.exp h ^ w.mult =
        Real.exp ((Module.finrank ℚ K : ℝ) * h) := by
      rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, Real.exp_nat_mul]
    calc _ ≤ (∏ w : InfinitePlace K, Real.exp h ^ w.mult) * 1 :=
          mul_le_mul h2 h1 (finprod_nonneg fun v => w132141 v x)
            (Finset.prod_nonneg fun w _ => pow_nonneg (Real.exp_pos h).le _)
      _ = _ := by rw [mul_one, h3]
  unfold v818239
  rw [div_le_iff₀ hd]
  have := (Real.log_le_iff_le_exp (w547570 hx)).mpr hR
  linarith

private theorem w285437 : 0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (discr_ne_zero (K := K))
  rw [← Int.cast_abs]
  exact_mod_cast h

private theorem w959816 (T : Finset (FinitePlace K)) : 1 ≤ w285502 T := by
  unfold w285502
  refine Finset.prod_induction _ (fun t : ℝ => 1 ≤ t)
    (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl ?_
  intro v _
  have h : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact v.maximalIdeal.ne_bot
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr h

private theorem w351125 (l : Fin n → K) : 0 ≤ w819823 l := by
  unfold w819823
  refine w297631 fun h => ?_
  have h0 := congr_fun h 0
  simp at h0

private theorem w529907 {R : ℕ} {L : Fin R → Fin n → K} {T : Finset (FinitePlace K)}
    {w254510 : InfinitePlace K → Fin n → Fin R} {w461042 : FinitePlace K → Fin n → Fin R}
    (hF : v249888 L T w254510 w461042) (b : InfinitePlace K → Fin n → ℝ) {z : Fin n → K} (hz : z ≠ 0) :
    0 < w121485 (w911996.w539137 L T w254510 w461042) b z := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hu : IsUnit (Matrix.of fun i j => L (w254510 w i) j) :=
    Matrix.linearIndependent_rows_iff_isUnit.mp (hF.1 w)
  have hM : (Matrix.of fun i j => L (w254510 w i) j) *ᵥ z ≠ 0 := fun h =>
    hz (Matrix.mulVec_injective_iff_isUnit.mpr hu (h.trans (Matrix.mulVec_zero _).symm))
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hM
  have hpos : 0 < Real.exp (-b w i) * w (((Matrix.of fun i j => L (w254510 w i) j) *ᵥ z) i) :=
    mul_pos (Real.exp_pos _) (InfinitePlace.pos_iff.mpr hi)
  unfold w121485
  refine lt_of_lt_of_le hpos ?_
  refine le_ciSup_of_le (Finite.bddAbove_range _) w ?_
  exact le_ciSup (Finite.bddAbove_range fun i =>
    Real.exp (-b w i) * w (((w911996.w539137 L T w254510 w461042).inf w *ᵥ z) i)) i

theorem w164605 : w684879 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K _ _ n x μ hμ
    exact w750244 x hμ
  · intro K _ _ n R L T w254510 w461042 x μ hμ
    have hI : ∀ (w : InfinitePlace K) (i : Fin n),
        w (L (w254510 w i) ⬝ᵥ (μ • x)) / w467041 w (μ • x) = w (L (w254510 w i) ⬝ᵥ x) / w467041 w x := by
      intro w i
      rw [w199414, dotProduct_smul, smul_eq_mul, map_mul]
      exact mul_div_mul_left _ _ (InfinitePlace.pos_iff.mpr hμ).ne'
    have hF : ∀ (v : FinitePlace K) (i : Fin n),
        v (L (w461042 v i) ⬝ᵥ (μ • x)) / w369295 v (μ • x) = v (L (w461042 v i) ⬝ᵥ x) / w369295 v x := by
      intro v i
      rw [w031093, dotProduct_smul, smul_eq_mul, map_mul]
      exact mul_div_mul_left _ _ (FinitePlace.pos_iff.mpr hμ).ne'
    unfold lhs
    simp_rw [hI, hF]
  · intro K _ _ n x hx
    exact ⟨w547570 hx, w297631 hx⟩
  · intro K _ _ m n x e hy
    exact w206139 x e hy
  · intro K _ _ n x h hx hint hh
    exact w828349 hx hint hh
  · intro K _ _ n R L r hr
    refine ⟨?_, le_ciSup (Finite.bddAbove_range fun r => w819823 (L r)) r⟩
    have hc : (fun i => (Fin.cons 1 (L r) : Fin (n + 1) → K) (Fin.succEmb n i)) = L r := by
      funext i
      simp
    have := w206139 (Fin.cons 1 (L r) : Fin (n + 1) → K) (Fin.succEmb n)
      (by rw [hc]; exact hr)
    rw [hc] at this
    exact this
  · intro K _ _ n R L T
    have h1 : 0 ≤ Real.log |(discr K : ℝ)| := w285437
    have h2 : 0 ≤ Real.log (w285502 T) := Real.log_nonneg (w959816 T)
    have h3 : 0 ≤ w224273 L := Real.iSup_nonneg fun r => w351125 (L r)
    refine ⟨h1, h2, h3, ?_⟩
    unfold v674267
    linarith
  · intro K _ _ n R L T w254510 w461042 hF a b x lam hS
    obtain ⟨hli, w264725⟩ := hS
    refine ⟨fun k => ?_, fun k k' hk => ?_⟩
    · rw [(w264725 k).2.1]
      exact w529907 hF b (hli.ne_zero k)
    · rw [(w264725 k').2.1]
      refine (w264725 k).2.2 (x k') (w264725 k').1 ?_
      exact hli.notMem_span_image (s := {j : Fin n | j.val < k.val}) (Nat.not_lt.mpr hk)

end w403962.w560503
