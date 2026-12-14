module
public import P.M85490

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField Matrix Filter Topology

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem w889351 (A : w911996 K n) (b : InfinitePlace K → Fin n → ℝ) (z : Fin n → K)
    (w : InfinitePlace K) (i : Fin n) :
    Real.exp (-b w i) * w ((A.inf w *ᵥ z) i) ≤ w121485 A b z :=
  le_trans (le_ciSup (f := fun i => Real.exp (-b w i) * w ((A.inf w *ᵥ z) i))
      (Set.finite_range _).bddAbove i)
    (le_ciSup (f := fun w => ⨆ i, Real.exp (-b w i) * w ((A.inf w *ᵥ z) i))
      (Set.finite_range _).bddAbove w)

theorem w741891 (A : w911996 K n) (a : FinitePlace K → Fin n → ℕ) :
    ∃ c : K, c ≠ 0 ∧ ∀ j, Pi.single j c ∈ w502884 A a := by
  classical
  set N : ℕ := ∏ u ∈ A.T, Ideal.absNorm u.maximalIdeal.asIdeal
  have w595136 : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u _ =>
    fun h => u.maximalIdeal.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have w606045 : ∀ v ∈ A.T, v (N : K) < 1 := by
    intro v w573381
    have hmem : (N : 𝓞 K) ∈ v.maximalIdeal.asIdeal := by
      obtain ⟨c, hc⟩ : Ideal.absNorm v.maximalIdeal.asIdeal ∣ N := Finset.dvd_prod_of_mem _ w573381
      rw [hc, Nat.cast_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
    have h := (FinitePlace.norm_lt_one_iff_mem (K := K) (v := v.maximalIdeal) (N : 𝓞 K)).2 hmem
    rwa [FinitePlace.norm_embedding_eq, map_natCast] at h
  have hP : ∀ v : FinitePlace K, 0 < w131120 v := fun v => by
    unfold w131120
    exact_mod_cast Nat.pos_of_ne_zero fun h => v.maximalIdeal.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have w000881 : ∀ᶠ e in atTop, ∀ v ∈ A.T, ∀ i j,
      v (A.fin v i j) * v (N : K) ^ e < w131120 v ^ (-(a v i : ℤ)) := by
    rw [eventually_all_finset]
    intro v w573381
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    have ht : Tendsto (fun e : ℕ => v (A.fin v i j) * v (N : K) ^ e) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (apply_nonneg v _) (w606045 v w573381)).const_mul
        (v (A.fin v i j))
    exact ht.eventually (gt_mem_nhds (zpow_pos (hP v) _))
  obtain ⟨e, he⟩ := w000881.exists
  refine ⟨((N ^ e : ℕ) : K), Nat.cast_ne_zero.mpr (pow_ne_zero _ w595136), fun j => ⟨?_, ?_⟩⟩
  · intro i
    rw [Pi.single_apply]
    split_ifs
    · exact isIntegral_natCast _
    · exact isIntegral_zero
  · intro v w573381 i
    have h1 : (A.fin v *ᵥ Pi.single j ((N ^ e : ℕ) : K)) i = A.fin v i j * (N : K) ^ e := by
      simp [Matrix.mulVec, dotProduct_single]
    rw [h1, map_mul, map_pow]
    exact (he v w573381 i j).le

theorem w259653 (A : w911996 K n) (a : FinitePlace K → Fin n → ℕ)
    {W : Submodule K (Fin n → K)} (hW : W ≠ ⊤) : ∃ z ∈ w502884 A a, z ∉ W := by
  classical
  obtain ⟨c, hc, w005232⟩ := w741891 A a
  have hj : ∃ j : Fin n, (Pi.single j (1 : K) : Fin n → K) ∉ W := by
    by_contra h
    push Not at h
    apply hW
    rw [eq_top_iff, ← (Pi.basisFun K (Fin n)).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    simpa using h j
  obtain ⟨j, hj⟩ := hj
  refine ⟨Pi.single j c, w005232 j, fun h => hj ?_⟩
  have h' : c • (Pi.single j (1 : K) : Fin n → K) ∈ W := by
    rwa [← Pi.single_smul, smul_eq_mul, mul_one]
  exact (Submodule.smul_mem_iff W hc).mp h'

theorem w711040 (A : w911996 K n) (hA : ∀ w, IsUnit (A.inf w))
    (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ) (B : ℝ) :
    {z | z ∈ w502884 A a ∧ w121485 A b z ≤ B}.Finite := by
  set B' := max B 0
  have hB0 : 0 ≤ B' := le_max_right _ _
  set c : InfinitePlace K → Fin n → ℝ := fun w j =>
    ∑ i, w ((A.inf w)⁻¹ j i) * (Real.exp (b w i) * B')
  have hc0 : ∀ w j, 0 ≤ c w j := fun w j =>
    Finset.sum_nonneg fun i _ => mul_nonneg (apply_nonneg w _) (mul_nonneg (Real.exp_pos _).le hB0)
  set D : ℝ := ∑ w, ∑ j, c w j
  have w721131 : ∀ z, w121485 A b z ≤ B → ∀ w j, w (z j) ≤ c w j := by
    intro z hz w j
    have hM : IsUnit (A.inf w).det := (Matrix.isUnit_iff_isUnit_det _).mp (hA w)
    have hz' : z = (A.inf w)⁻¹ *ᵥ (A.inf w *ᵥ z) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM, Matrix.one_mulVec]
    have hi : ∀ i, w ((A.inf w *ᵥ z) i) ≤ Real.exp (b w i) * B' := by
      intro i
      have h1 := w889351 A b z w i
      have h2 : w ((A.inf w *ᵥ z) i) =
          Real.exp (b w i) * (Real.exp (-b w i) * w ((A.inf w *ᵥ z) i)) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      rw [h2]
      exact mul_le_mul_of_nonneg_left (h1.trans (hz.trans (le_max_left _ _))) (Real.exp_pos _).le
    have w004750 : z j = ∑ i, (A.inf w)⁻¹ j i * (A.inf w *ᵥ z) i := by
      conv_lhs => rw [hz']
      rfl
    calc w (z j) = ‖w.embedding (∑ i, (A.inf w)⁻¹ j i * (A.inf w *ᵥ z) i)‖ := by
          rw [InfinitePlace.norm_embedding_eq, ← w004750]
      _ ≤ ∑ i, ‖w.embedding ((A.inf w)⁻¹ j i * (A.inf w *ᵥ z) i)‖ := by
          rw [map_sum]
          exact norm_sum_le _ _
      _ = ∑ i, w ((A.inf w)⁻¹ j i) * w ((A.inf w *ᵥ z) i) := by
          simp only [map_mul, norm_mul, InfinitePlace.norm_embedding_eq]
      _ ≤ c w j := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hi i) (apply_nonneg w _)
  refine (Set.Finite.pi (t := fun _ : Fin n =>
      {x : K | IsIntegral ℤ x ∧ ∀ φ : K →+* ℂ, ‖φ x‖ ≤ D})
      fun _ => Embeddings.finite_of_norm_le K ℂ D).subset ?_
  rintro z ⟨w147078, w552476⟩
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_ofPred_eq, forall_const]
  intro j
  refine ⟨w147078.1 j, fun φ => ?_⟩
  rw [← InfinitePlace.apply]
  calc (InfinitePlace.mk φ) (z j) ≤ c (InfinitePlace.mk φ) j := w721131 z w552476 _ j
    _ ≤ ∑ j', c (InfinitePlace.mk φ) j' :=
        Finset.single_le_sum (fun j' _ => hc0 _ j') (Finset.mem_univ j)
    _ ≤ D := Finset.single_le_sum (f := fun w => ∑ j', c w j')
        (fun w _ => Finset.sum_nonneg fun j' _ => hc0 w j') (Finset.mem_univ _)

theorem w038239 (A : w911996 K n) (hA : ∀ w, IsUnit (A.inf w))
    (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
    {W : Submodule K (Fin n → K)} (hW : W ≠ ⊤) :
    ∃ y ∈ w502884 A a, y ∉ W ∧ ∀ z ∈ w502884 A a, z ∉ W → w121485 A b y ≤ w121485 A b z := by
  obtain ⟨z₀, hz₀, w725627⟩ := w259653 A a hW
  have hfin : {z | (z ∈ w502884 A a ∧ z ∉ W) ∧ w121485 A b z ≤ w121485 A b z₀}.Finite :=
    (w711040 A hA a b (w121485 A b z₀)).subset fun z hz => ⟨hz.1.1, hz.2⟩
  obtain ⟨y, ⟨⟨hy, w072924⟩, w496919⟩, w159613⟩ :=
    Set.exists_min_image _ (w121485 A b) hfin ⟨z₀, ⟨hz₀, w725627⟩, le_rfl⟩
  refine ⟨y, hy, w072924, fun z hz w925840 => ?_⟩
  by_cases h : w121485 A b z ≤ w121485 A b z₀
  · exact w159613 z ⟨⟨hz, w925840⟩, h⟩
  · exact w496919.trans (not_le.mp h).le

def w006383 (g : Submodule K (Fin n → K) → Fin n → K) : ℕ → Submodule K (Fin n → K)
  | 0 => ⊥
  | k + 1 => w006383 g k ⊔ K ∙ g (w006383 g k)

omit [NumberField K] in
theorem w311873 (g : Submodule K (Fin n → K) → Fin n → K)
    (hg : ∀ U : Submodule K (Fin n → K), U ≠ ⊤ → g U ∉ U) :
    ∀ k ≤ n, Module.finrank K (w006383 g k) = k
  | 0, _ => finrank_bot K _
  | k + 1, hk => by
    have ih := w311873 g hg k (by omega)
    have w713276 : w006383 g k ≠ ⊤ := by
      intro h
      rw [h, finrank_top, Module.finrank_fin_fun] at ih
      omega
    have hy := hg _ w713276
    have hy0 : g (w006383 g k) ≠ 0 := fun h => hy (h ▸ Submodule.zero_mem _)
    have hinf : w006383 g k ⊓ K ∙ g (w006383 g k) = ⊥ :=
      disjoint_iff.mp ((Submodule.disjoint_span_singleton' hy0).mpr hy)
    have h := Submodule.finrank_sup_add_finrank_inf_eq (w006383 g k) (K ∙ g (w006383 g k))
    rw [hinf, finrank_bot, add_zero, ih, finrank_span_singleton hy0] at h
    exact h

omit [NumberField K] in
theorem w809931 (g : Submodule K (Fin n → K) → Fin n → K) :
    ∀ k ≤ n, v347674 (fun i : Fin n => g (w006383 g i.val)) k = w006383 g k
  | 0, _ => by simp [v347674, w006383]
  | k + 1, hk => by
    have ih := w809931 g k (by omega)
    have hs : {j : Fin n | j.val < k + 1} = insert ⟨k, hk⟩ {j : Fin n | j.val < k} := by
      ext j
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Fin.ext_iff]
      omega
    unfold v347674 at ih ⊢
    rw [hs, Set.image_insert_eq, Submodule.span_insert, ih, sup_comm]
    rfl

theorem w756813 : w355882 := by
  intro n R K _ _ L T w254510 w461042 hF a b
  set A := w911996.w539137 L T w254510 w461042
  have hA : ∀ w, IsUnit (A.inf w) := fun w =>
    Matrix.linearIndependent_rows_iff_isUnit.mp (hF.1 w)
  have hex : ∀ U : Submodule K (Fin n → K), U ≠ ⊤ → ∃ y ∈ w502884 A a, y ∉ U ∧
      ∀ z ∈ w502884 A a, z ∉ U → w121485 A b y ≤ w121485 A b z :=
    fun U hU => w038239 A hA a b hU
  choose! g hgl hgU w747750 using hex
  set x : Fin n → Fin n → K := fun i => g (w006383 g i.val)
  have hrank := w311873 g hgU
  have w431676 := w809931 g
  have w713276 : ∀ k < n, w006383 g k ≠ ⊤ := by
    intro k hk h
    have := hrank k hk.le
    rw [h, finrank_top, Module.finrank_fin_fun] at this
    omega
  refine ⟨x, fun k => w121485 A b (x k), ?_, fun k => ?_⟩
  · apply linearIndependent_of_top_le_span_of_card_eq_finrank
    · have htop : w006383 g n = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [hrank n le_rfl, Module.finrank_fin_fun])
      have hr : Set.range x = x '' {j : Fin n | j.val < n} := by
        rw [← Set.image_univ]
        congr 1
        ext j
        simp
      rw [hr, ← htop, ← w431676 n le_rfl]
      rfl
    · simp
  · have hk := w713276 k.val k.isLt
    refine ⟨hgl _ hk, rfl, fun z hz hzf => ?_⟩
    rw [w431676 k.val k.isLt.le] at hzf
    exact w747750 _ hk z hz hzf

end w439130.v447140.v804606
