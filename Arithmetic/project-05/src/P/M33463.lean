module
public import P.M69344
public import P.M13294
public import P.M26817
public import P.M85490

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Matrix Finset
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

private def w677182 : index K → InfinitePlace K
  | Sum.inl w => w.1
  | Sum.inr w => w.1.1

private def w264446 : index K → ℂ →ₗ[ℝ] ℝ
  | Sum.inl _ => Complex.reLm
  | Sum.inr w => if w.2 = 0 then Complex.reLm else Complex.imLm

private def w891233 (w : InfinitePlace K) (k : Fin n) : (index K × Fin n → ℝ) →ₗ[ℝ] ℂ :=
  if hw : w.IsReal then
    (Complex.ofRealCLM : ℝ →ₗ[ℝ] ℂ) ∘ₗ LinearMap.proj (Sum.inl ⟨w, hw⟩, k)
  else
    (Complex.ofRealCLM : ℝ →ₗ[ℝ] ℂ) ∘ₗ
        LinearMap.proj (Sum.inr (⟨w, not_isReal_iff_isComplex.1 hw⟩, 0), k) +
      LinearMap.mulRight ℝ Complex.I ∘ₗ (Complex.ofRealCLM : ℝ →ₗ[ℝ] ℂ) ∘ₗ
        LinearMap.proj (Sum.inr (⟨w, not_isReal_iff_isComplex.1 hw⟩, 1), k)

private theorem w421975 (w : InfinitePlace K) (k : Fin n) (z : Fin n → K) :
    w891233 w k (w729542 K n z) = w.embedding (z k) := by
  unfold w891233
  split_ifs with hw
  · simp [w134705, mixedEmbedding_apply_isReal, embedding_of_isReal_apply]
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.proj_apply, w134705,
      stdBasis_apply_isComplex_fst, stdBasis_apply_isComplex_snd, mixedEmbedding_apply_isComplex,
      LinearMap.mulRight_apply, ContinuousLinearMap.coe_coe, Complex.ofRealCLM_apply]
    exact Complex.re_add_im _

private def w430568 (A : w911996 K n) : (index K × Fin n → ℝ) →ₗ[ℝ] (index K × Fin n → ℝ) :=
  LinearMap.pi fun p => w264446 p.1 ∘ₗ ∑ k,
    LinearMap.mulLeft ℝ ((w677182 p.1).embedding (A.inf (w677182 p.1) p.2 k)) ∘ₗ
      w891233 (w677182 p.1) k

private theorem w964991 (A : w911996 K n) (y : index K × Fin n → ℝ) (p : index K × Fin n) :
    w430568 A y p = w264446 p.1 (∑ k, (w677182 p.1).embedding (A.inf (w677182 p.1) p.2 k) *
      w891233 (w677182 p.1) k y) := by
  simp [w430568, LinearMap.sum_apply]

private theorem w288950 (A : w911996 K n) (z : Fin n → K) (p : index K × Fin n) :
    w430568 A (w729542 K n z) p =
      w264446 p.1 ((w677182 p.1).embedding ((A.inf (w677182 p.1) *ᵥ z) p.2)) := by
  rw [w964991]
  congr 1
  simp only [w421975, Matrix.mulVec, dotProduct, map_sum, map_mul]

private theorem w324919 (A : w911996 K n) (hA : ∀ w, (A.inf w).det ≠ 0) :
    Function.Injective (w430568 A) := by
  refine (injective_iff_map_eq_zero (w430568 A)).2 fun y hy => ?_
  have hζ : ∀ w : InfinitePlace K, ∀ k, w891233 w k y = 0 := by
    intro w
    set c : Matrix (Fin n) (Fin n) ℂ := (A.inf w).map w.embedding with hc
    have w633315 : c.det ≠ 0 := by
      rw [hc, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact (map_ne_zero _).2 (hA w)
    have hcz : c *ᵥ (fun k => w891233 w k y) = 0 := by
      funext j
      by_cases hw : w.IsReal
      · have h1 := congrFun hy (Sum.inl ⟨w, hw⟩, j)
        rw [w964991] at h1
        apply Complex.ext
        · simpa [c, Matrix.mulVec, dotProduct, w677182, w264446] using h1
        · simp only [c, Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.im_sum,
            Pi.zero_apply, Complex.zero_im]
          refine Finset.sum_eq_zero fun k _ => ?_
          rw [w891233, dif_pos hw]
          simp only [LinearMap.comp_apply, LinearMap.proj_apply, ContinuousLinearMap.coe_coe,
            Complex.ofRealCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            mul_zero, zero_add, add_zero]
          rw [← embedding_of_isReal_apply hw, Complex.ofReal_im, zero_mul]
      · have hc' := not_isReal_iff_isComplex.1 hw
        have h0 := congrFun hy (Sum.inr (⟨w, hc'⟩, 0), j)
        have h1 := congrFun hy (Sum.inr (⟨w, hc'⟩, 1), j)
        rw [w964991] at h0 h1
        apply Complex.ext
        · simpa [c, Matrix.mulVec, dotProduct, w677182, w264446] using h0
        · simpa [c, Matrix.mulVec, dotProduct, w677182, w264446] using h1
    have h := Matrix.eq_zero_of_mulVec_eq_zero w633315 hcz
    exact fun k => congrFun h k
  funext ⟨τ, k⟩
  rcases τ with w | ⟨w, i⟩
  · have h := hζ w.1 k
    rw [w891233, dif_pos w.2] at h
    simpa using h
  · have h := hζ w.1 k
    rw [w891233, dif_neg (not_isReal_iff_isComplex.2 w.2)] at h
    have w795422 := congrArg Complex.re h
    have w588651 := congrArg Complex.im h
    simp at w795422 w588651
    fin_cases i <;> simp_all

private theorem w441705 (A : w911996 K n) {h₁ : ℝ}
    (hh : ∀ w i j, house (A.inf w i j) ≤ Real.exp h₁) (p q : index K × Fin n) :
    |LinearMap.toMatrix' (w430568 A) p q| ≤ 2 * n * Real.exp h₁ := by
  rw [LinearMap.toMatrix'_apply, w964991]
  set e : index K × Fin n → ℝ := Pi.single q 1 with he
  have w998640 : ∀ (τ : index K) (c : ℂ), |w264446 τ c| ≤ ‖c‖ := by
    intro τ c
    rcases τ with w | ⟨w, i⟩
    · exact Complex.abs_re_le_norm c
    · simp only [w264446]
      split_ifs
      · exact Complex.abs_re_le_norm c
      · exact Complex.abs_im_le_norm c
  have hy : ∀ r, |e r| ≤ 1 := by
    intro r
    rw [he, Pi.single_apply]
    split_ifs <;> simp
  have hζ : ∀ (w : InfinitePlace K) (k : Fin n), ‖w891233 w k e‖ ≤ 2 := by
    intro w k
    unfold w891233
    split_ifs with hw
    · simp only [LinearMap.comp_apply, LinearMap.proj_apply, ContinuousLinearMap.coe_coe,
        Complex.ofRealCLM_apply, Complex.norm_real, Real.norm_eq_abs]
      linarith [hy (Sum.inl ⟨w, hw⟩, k)]
    · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.proj_apply,
        LinearMap.mulRight_apply, ContinuousLinearMap.coe_coe, Complex.ofRealCLM_apply]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      linarith [hy (Sum.inr (⟨w, not_isReal_iff_isComplex.1 hw⟩, 0), k),
        hy (Sum.inr (⟨w, not_isReal_iff_isComplex.1 hw⟩, 1), k)]
  refine (w998640 _ _).trans ((norm_sum_le _ _).trans ?_)
  calc ∑ k, ‖(w677182 p.1).embedding (A.inf (w677182 p.1) p.2 k) * w891233 (w677182 p.1) k e‖
      ≤ ∑ _k : Fin n, Real.exp h₁ * 2 := sum_le_sum fun k _ => by
        rw [norm_mul]
        exact mul_le_mul ((norm_embedding_le_house _ _).trans (hh _ _ _)) (hζ _ _)
          (norm_nonneg _) (Real.exp_pos _).le
    _ = 2 * n * Real.exp h₁ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private theorem w610058 (A : w911996 K n) (hA : ∀ w, (A.inf w).det ≠ 0) :
    (LinearMap.toMatrix' (w430568 A)).det ≠ 0 := by
  have hinj : Function.Injective (LinearMap.toMatrix' (w430568 A)).mulVec := by
    intro y y' h
    apply w324919 A hA
    simpa [LinearMap.toMatrix'_mulVec] using h
  exact ((isUnit_iff_isUnit_det _).mp (mulVec_injective_iff_isUnit.mp hinj)).ne_zero

private theorem w266007 (A : w911996 K n) {h₁ : ℝ}
    (hh : ∀ w i j, house (A.inf w i j) ≤ Real.exp h₁) :
    |(LinearMap.toMatrix' (w430568 A)).det| ≤
      (Fintype.card (index K × Fin n)).factorial *
        (2 * n * Real.exp h₁) ^ Fintype.card (index K × Fin n) := by
  have h := det_le (A := LinearMap.toMatrix' (w430568 A)) (abv := AbsoluteValue.abs)
    (fun p q => w441705 A hh p q)
  simpa [nsmul_eq_mul] using h

private theorem w656785 (f : InfinitePlace K → ℝ) :
    ∑ τ : index K, f (w677182 τ) = ∑ w : InfinitePlace K, (w.mult : ℝ) * f w := by
  rw [InfinitePlace.sum_eq_sum_add_sum (fun w => (w.mult : ℝ) * f w)]
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, w677182, mult_isReal,
    mult_isComplex, two_mul]

private theorem w115753 : Fintype.card (index K) = Module.finrank ℚ K := by
  rw [← Module.finrank_eq_card_basis (mixedEmbedding.stdBasis K),
    NumberField.mixedEmbedding.finrank (K := K)]

private def w293657 (A : w911996 K n) (b : InfinitePlace K → Fin n → ℝ) (w : InfinitePlace K) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => (Real.exp (-b w i) : ℂ) * w.embedding (A.inf w i j)

private theorem w242172 (A : w911996 K n) (b : InfinitePlace K → Fin n → ℝ)
    (w : InfinitePlace K) (z : Fin n → K) (j : Fin n) :
    ‖(w293657 A b w *ᵥ fun l => w.embedding (z l)) j‖ =
      Real.exp (-b w j) * w ((A.inf w *ᵥ z) j) := by
  have h : (w293657 A b w *ᵥ fun l => w.embedding (z l)) j =
      (Real.exp (-b w j) : ℂ) * w.embedding ((A.inf w *ᵥ z) j) := by
    simp only [w293657, Matrix.mulVec, dotProduct, Matrix.of_apply, map_sum, map_mul,
      Finset.mul_sum, mul_assoc]
  rw [h, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    InfinitePlace.norm_embedding_eq]

private def w465720 (hP : w914830) (A : w911996 K n) (b : InfinitePlace K → Fin n → ℝ)
    (x : Fin n → Fin n → K) (w : InfinitePlace K) : Equiv.Perm (Fin n) :=
  Classical.choose (hP n (w293657 A b w) fun i j => w.embedding (x i j))

private theorem w843176 (hP : w914830) (A : w911996 K n) (a : FinitePlace K → Fin n → ℕ)
    (b : InfinitePlace K → Fin n → ℝ) (x : Fin n → Fin n → K) (lam : Fin n → ℝ)
    (hS : w226327 A a b x lam) (z : Fin n → K) (hz : z ∈ w502884 A a) (w333658 : z ≠ 0)
    (w046396 : ∀ w i, Real.exp (-b w (w465720 hP A b x w i)) *
      w ((A.inf w *ᵥ z) (w465720 hP A b x w i)) < lam i / (n * 2 ^ n)) : False := by
  obtain ⟨hli, hk⟩ := hS
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by
    subst h
    exact w333658 (funext fun i => i.elim0)
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let w279451 : Module.Basis (Fin n) K (Fin n → K) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hbx : ⇑w279451 = x := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  set t := w279451.repr z with ht
  have w846707 : t ≠ 0 := fun h => w333658 (by
    have := w279451.sum_repr z
    rw [← ht, h] at this
    simpa using this.symm)
  have hsupp : t.support.Nonempty := Finsupp.support_nonempty_iff.2 w846707
  set m := t.support.max' hsupp with hm
  have htm : t m ≠ 0 := Finsupp.mem_support_iff.1 (t.support.max'_mem hsupp)
  have w007697 : ∀ i, m < i → t i = 0 := fun i hi => by
    by_contra h
    exact absurd (t.support.le_max' i (Finsupp.mem_support_iff.2 h)) (not_le.2 hi)
  have w431676 : ∀ (y : Fin n → K) (k : ℕ),
      y ∈ v347674 x k ↔ ↑(w279451.repr y).support ⊆ {j : Fin n | j.val < k} := by
    intro y k
    rw [v347674, ← hbx, Module.Basis.mem_span_image]
  have w403654 : z ∉ v347674 x m.val := by
    rw [w431676]
    intro h
    have h' : m.val < m.val := h (Finsupp.mem_support_iff.2 htm)
    exact lt_irrefl _ h'
  have hmono : ∀ i j : Fin n, i ≤ j → lam i ≤ lam j := by
    intro i j hij
    have hxj : x j ∉ v347674 x i.val := by
      rw [w431676, ← hbx, w279451.repr_self, Finsupp.support_single_ne_zero _ one_ne_zero]
      simpa using not_lt.2 hij
    calc lam i ≤ w121485 A b (x j) := (hk i).2.2 (x j) (hk j).1 hxj
      _ = lam j := ((hk j).2.1).symm
  have w740422 : 0 ≤ lam m := by rw [(hk m).2.1]; exact w383582 _ _ _
  have hc : (0 : ℝ) < n * 2 ^ n := by positivity
  have hc1 : (1 : ℝ) ≤ n * 2 ^ n :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn) (one_le_pow₀ (by norm_num))
  set r := lam m / (n * 2 ^ n) with hr
  have hnr : (n : ℝ) * 2 ^ n * r = lam m := by rw [hr]; field_simp
  have w147078 : ∀ l, z l = ∑ i, t i * x i l := by
    intro l
    have := congrFun (w279451.sum_repr z) l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hbx] at this
    rw [← ht] at this
    exact this.symm
  have w264725 : ∀ w j, Real.exp (-b w j) * w ((A.inf w *ᵥ z) j) < lam m := by
    intro w j
    set π := w465720 hP A b x w with hπ
    have hspec := Classical.choose_spec (hP n (w293657 A b w) fun i j => w.embedding (x i j))
    set U := w293657 A b w *ᵥ fun l => w.embedding (z l) with hU
    have hsum : (∑ i, w.embedding (t i) • fun l => w.embedding (x i l)) =
        fun l => w.embedding (z l) := by
      funext l
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w147078, map_sum, map_mul]
    have hP' := hspec (m.val + 1) (fun i => w.embedding (t i)) (fun i hi => by
      rw [w007697 i (Fin.lt_iff_val_lt_val.2 (by omega)), map_zero])
    rw [hsum] at hP'
    have hUle : ∀ i : Fin n, i ≤ m → ‖U (π i)‖ < r := by
      intro i hi
      rw [hU, w242172]
      calc _ < lam i / (n * 2 ^ n) := w046396 w i
        _ ≤ r := div_le_div_of_nonneg_right (hmono i m hi) hc.le
    have w105017 : (∑ i : Fin n, if i.val < m.val + 1 then ‖U (π i)‖ else 0) < n * r := by
      calc (∑ i : Fin n, if i.val < m.val + 1 then ‖U (π i)‖ else 0) < ∑ _i : Fin n, r := by
            apply Finset.sum_lt_sum
            · intro i _
              split_ifs with h
              · exact (hUle i (Fin.le_iff_val_le_val.2 (by omega))).le
              · exact (lt_of_le_of_lt (norm_nonneg _) (hUle m le_rfl)).le
            · exact ⟨m, mem_univ _, by rw [if_pos (by omega)]; exact hUle m le_rfl⟩
        _ = n * r := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hlt : ∀ j' : Fin n, ‖U (π j')‖ < lam m := by
      intro j'
      have w840965 := j'.isLt
      by_cases hj : m.val + 1 ≤ j'.val
      · calc ‖U (π j')‖ ≤ 2 ^ (j'.val - (m.val + 1)) *
              ∑ i : Fin n, (if i.val < m.val + 1 then ‖U (π i)‖ else 0) := hP' j' hj
          _ ≤ 2 ^ n * ∑ i : Fin n, (if i.val < m.val + 1 then ‖U (π i)‖ else 0) := by
              refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
                (sum_nonneg fun i _ => by split_ifs <;> simp)
          _ < 2 ^ n * (n * r) := mul_lt_mul_of_pos_left w105017 (by positivity)
          _ = lam m := by rw [← hnr]; ring
      · push_neg at hj
        calc ‖U (π j')‖ < r := hUle j' (Fin.le_iff_val_le_val.2 (by omega))
          _ ≤ lam m := by rw [hr]; exact div_le_self w740422 hc1
    have h := hlt (π.symm j)
    rwa [Equiv.apply_symm_apply, hU, w242172] at h
  have w872332 : w121485 A b z < lam m := by
    unfold w121485
    obtain ⟨w₀, hw₀⟩ := exists_eq_ciSup_of_finite (f := fun w : InfinitePlace K =>
      ⨆ i : Fin n, Real.exp (-b w i) * w ((A.inf w *ᵥ z) i))
    rw [← hw₀]
    obtain ⟨j₀, w095346⟩ := exists_eq_ciSup_of_finite (f := fun i : Fin n =>
      Real.exp (-b w₀ i) * w₀ ((A.inf w₀ *ᵥ z) i))
    rw [← w095346]
    exact w264725 w₀ j₀
  exact absurd ((hk m).2.2 z hz w403654) (not_le.2 w872332)

private def w339180 (A : w911996 K n) (b : InfinitePlace K → Fin n → ℝ) :
    Matrix (index K × Fin n) (index K × Fin n) ℝ :=
  diagonal (fun p => Real.exp (-b (w677182 p.1) p.2)) * LinearMap.toMatrix' (w430568 A)

private theorem w125065 (A : w911996 K n) (b : InfinitePlace K → Fin n → ℝ)
    (y : index K × Fin n → ℝ) (p : index K × Fin n) :
    (w339180 A b *ᵥ y) p = Real.exp (-b (w677182 p.1) p.2) * w430568 A y p := by
  rw [w339180, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, LinearMap.toMatrix'_mulVec]

private theorem w676015 (A : w911996 K n) (b : InfinitePlace K → Fin n → ℝ) :
    |(w339180 A b).det| = Real.exp (-∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ j, b w j) *
      |(LinearMap.toMatrix' (w430568 A)).det| := by
  rw [w339180, det_mul, det_diagonal, abs_mul, ← Real.exp_sum,
    abs_of_pos (Real.exp_pos _), Fintype.sum_prod_type]
  congr 2
  rw [← w656785 (fun w => ∑ j, b w j)]
  simp only [sum_neg_distrib]

private theorem w997380 (A : w911996 K n) (b : InfinitePlace K → Fin n → ℝ) (z : Fin n → K)
    (ρ : index K × Fin n → ℝ) (w046396 : ∀ p, |(w339180 A b *ᵥ w729542 K n z) p| < ρ p)
    (w : InfinitePlace K) (j : Fin n) (c : ℝ) (hc : ∀ τ, w677182 τ = w → ρ (τ, j) ≤ c) :
    Real.exp (-b w j) * w ((A.inf w *ᵥ z) j) < 2 * c := by
  set s := w.embedding ((A.inf w *ᵥ z) j) with hs
  have hwn : w ((A.inf w *ᵥ z) j) = ‖s‖ := (InfinitePlace.norm_embedding_eq w _).symm
  have he := Real.exp_pos (-b w j)
  rw [hwn]
  by_cases hw : w.IsReal
  · have h := w046396 (Sum.inl ⟨w, hw⟩, j)
    rw [w125065, w288950] at h
    have hsre : ‖s‖ = |s.re| := by
      rw [hs, ← embedding_of_isReal_apply hw, Complex.norm_real, Real.norm_eq_abs,
        Complex.ofReal_re]
    have w770969 := hc (Sum.inl ⟨w, hw⟩) rfl
    simp only [w677182, w264446, Complex.reLm_coe] at h
    rw [abs_mul, abs_of_pos he, ← hs] at h
    rw [hsre]
    have h0 : 0 ≤ Real.exp (-b w j) * |s.re| := mul_nonneg he.le (abs_nonneg _)
    linarith
  · have hcx := not_isReal_iff_isComplex.1 hw
    have h0 := w046396 (Sum.inr (⟨w, hcx⟩, 0), j)
    have h1 := w046396 (Sum.inr (⟨w, hcx⟩, 1), j)
    rw [w125065, w288950] at h0 h1
    simp only [w677182, w264446, Complex.reLm_coe, Complex.imLm_coe] at h0 h1
    simp only [Fin.isValue, if_true, one_ne_zero, if_false, Complex.reLm_coe,
      Complex.imLm_coe] at h0 h1
    rw [abs_mul, abs_of_pos he, ← hs] at h0 h1
    have w401770 := hc (Sum.inr (⟨w, hcx⟩, 0)) rfl
    have w653026 := hc (Sum.inr (⟨w, hcx⟩, 1)) rfl
    have hn := Complex.norm_le_abs_re_add_abs_im s
    have := mul_le_mul_of_nonneg_left hn he.le
    linarith

theorem w401406 (A : w911996 K n) (a : FinitePlace K → Fin n → ℕ)
    (b : InfinitePlace K → Fin n → ℝ) (x : Fin n → Fin n → K) (lam : Fin n → ℝ)
    (hS : w226327 A a b x lam) (hA : ∀ w, (A.inf w).det ≠ 0) (i : Fin n) : 0 < lam i := by
  obtain ⟨hli, hk⟩ := hS
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hx0 : x i ≠ 0 := hli.ne_zero i
  have w006910 : A.inf w *ᵥ x i ≠ 0 := fun h => hx0 (Matrix.eq_zero_of_mulVec_eq_zero (hA w) h)
  obtain ⟨j, hj⟩ := Function.ne_iff.1 w006910
  have hpos : 0 < w ((A.inf w *ᵥ x i) j) := InfinitePlace.pos_iff.2 (by simpa using hj)
  rw [(hk i).2.1]
  exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) hpos) (w889351 A b (x i) w j)

theorem w180238 (hP : w914830) (A : w911996 K n) (a : FinitePlace K → Fin n → ℕ)
    (b : InfinitePlace K → Fin n → ℝ) (x : Fin n → Fin n → K) (lam : Fin n → ℝ)
    (hS : w226327 A a b x lam) (hA : ∀ w, (A.inf w).det ≠ 0)
    (hT : ∀ v ∈ A.T, ∀ i j, IsIntegral ℤ (A.fin v i j)) {h₁ : ℝ}
    (hh : ∀ w i j, house (A.inf w i j) ≤ Real.exp h₁) (hn : 0 < n) :
    (∏ i, lam i / (2 * n * 2 ^ n)) ^ Module.finrank ℚ K ≤
      Real.exp (-∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ j, b w j) *
        (((Module.finrank ℚ K * n).factorial : ℝ) *
          (2 * n * Real.exp h₁) ^ (Module.finrank ℚ K * n)) *
        ((∏ v ∈ A.T, ∏ i, w131120 v ^ a v i) * Real.sqrt |(discr K : ℝ)| ^ n) := by
  obtain ⟨L, hd, hz, w332425, w454076⟩ := w483965 A a hT
  have w605702 := w401406 A a b x lam hS hA
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  set π := w465720 hP A b x with hπ
  set c0 : ℝ := 2 * n * 2 ^ n with hc0
  have w360354 : 0 < c0 := by positivity
  set ρ : index K × Fin n → ℝ := fun p => lam ((π (w677182 p.1)).symm p.2) / c0 with hρ
  have w083854 : ∀ p, 0 < ρ p := fun p => div_pos (w605702 _) w360354
  have hG : (w339180 A b).det ≠ 0 := by
    rw [w339180, det_mul, det_diagonal]
    exact mul_ne_zero (prod_ne_zero_iff.2 fun p _ => (Real.exp_pos _).ne')
      (w610058 A hA)
  have w137697 := w497395 L (w339180 A b) hG ρ w083854 (fun y hy w046396 => by
    obtain ⟨z, w702467, rfl⟩ := w332425 y hy
    by_contra hy0
    have w333658 : z ≠ 0 := fun h => hy0 (by rw [h, map_zero])
    refine w843176 hP A a b x lam hS z w702467 w333658 fun w i => ?_
    have h := w997380 A b z ρ w046396 w (π w i) (lam i / c0) (fun τ hτ => by
      simp only [hρ, hτ, Equiv.symm_apply_apply, le_refl])
    calc _ < 2 * (lam i / c0) := h
      _ = lam i / (n * 2 ^ n) := by rw [hc0]; field_simp)
  have hL : ∏ p, ρ p = (∏ i, lam i / c0) ^ Module.finrank ℚ K := by
    rw [Fintype.prod_prod_type]
    have h1 : ∀ τ : index K, ∏ j, ρ (τ, j) = ∏ i, lam i / c0 := fun τ =>
      Equiv.prod_comp (π (w677182 τ)).symm (fun i => lam i / c0)
    rw [prod_congr rfl fun τ _ => h1 τ, prod_const, card_univ, w115753]
  have w557112 := w266007 A hh
  rw [Fintype.card_prod, w115753, Fintype.card_fin] at w557112
  rw [hL, w676015] at w137697
  refine w137697.trans (mul_le_mul (mul_le_mul_of_nonneg_left w557112 (Real.exp_pos _).le) w454076
    (ZLattice.covolume_pos L _).le (by positivity))

end w439130.v447140.v804606
