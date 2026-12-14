module
public import P.M88948
public import P.M98119
public import P.M61191
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Order.Antidiag.Finsupp

@[expose] public section

noncomputable section
namespace w387988.w430892.w577383
open NumberField Height Module MvPolynomial

private lemma w218459 {K ι : Type} [Field K] [AdmissibleAbsValues K] [Finite ι]
    (x : ι → K) (hx : x ^ 3 = x) : logHeight x = 0 := by
  have h := mulHeight_pow x 3
  rw [hx] at h
  have h1 := one_le_mulHeight x
  have : mulHeight x = 1 := by nlinarith [mul_le_mul h1 h1 zero_le_one (by linarith)]
  simp [logHeight_eq_log_mulHeight, this]

private lemma w886522 {K : Type} [Field K] [AdmissibleAbsValues K] {s : ℕ} {β : Type} [Fintype β]
    (r : Fin s → β → K) (hr : ∀ i, r i ≠ 0) (c₀ c₁ : Fin s → β) :
    logHeight ![(Matrix.of fun i k => r i (c₀ k)).det, (Matrix.of fun i k => r i (c₁ k)).det] ≤
      totalWeight K * Real.log (s.factorial * 2) + ∑ i, logHeight (r i) := by
  classical
  let cs : Fin 2 → Fin s → β := ![c₀, c₁]
  let T : (Fin s → β) → K := fun I => ∏ i, r i (I i)
  let x : Equiv.Perm (Fin s) × Fin 2 → K := fun p => T (cs p.2 ∘ p.1)
  let A : Fin 2 × (Equiv.Perm (Fin s) × Fin 2) → K :=
    fun q => if q.1 = q.2.2 then ((Equiv.Perm.sign q.2.1 : ℤ) : K) else 0
  have w557112 : ∀ j, (Matrix.of fun i k => r i (cs j k)).det = ∑ p, A (j, p) * x p := by
    intro j
    rw [← Matrix.det_transpose, Matrix.det_apply', Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [A, x, T, ite_mul]
  have w619250 : ![(Matrix.of fun i k => r i (c₀ k)).det, (Matrix.of fun i k => r i (c₁ k)).det] =
      fun j => ∑ p, A (j, p) * x p := by
    funext j
    fin_cases j
    · simpa [cs] using w557112 0
    · simpa [cs] using w557112 1
  have hA : logHeight A = 0 := by
    refine w218459 A (funext fun q => ?_)
    simp only [Pi.pow_apply, A]
    split_ifs
    · rcases Int.units_eq_one_or (Equiv.Perm.sign q.2.1) with h | h <;> simp [h] <;> norm_num
    · simp
  have hx : logHeight x ≤ ∑ i, logHeight (r i) := by
    have h1 : logHeight x ≤ logHeight T := logHeight_comp_le (fun p : Equiv.Perm (Fin s) × Fin 2 => cs p.2 ∘ p.1) T
    have h2 : logHeight T = ∑ i, logHeight (r i) := logHeight_fun_prod_eq (ι := fun _ => β) hr
    linarith
  have hcard : Nat.card (Equiv.Perm (Fin s) × Fin 2) = s.factorial * 2 := by
    simp [Nat.card_eq_fintype_card, Fintype.card_perm]
  rw [w619250]
  have := logHeight_linearMap_apply_le A x
  rw [hcard, hA] at this
  push_cast at this
  linarith

private lemma w745875 {s : ℕ} (hs : 1 ≤ s) : Real.log (s.factorial * 2) ≤ s ^ 2 := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have h1 : (s.factorial : ℝ) * 2 ≤ 2 * (s : ℝ) ^ s := by
    have := Nat.factorial_le_pow s
    have : (s.factorial : ℝ) ≤ (s : ℝ) ^ s := by exact_mod_cast this
    linarith
  have w203211 : Real.log 2 ≤ 1 := by have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num); linarith
  have w931515 : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos (by linarith)
  calc Real.log (s.factorial * 2) ≤ Real.log (2 * (s : ℝ) ^ s) :=
        Real.log_le_log (by positivity) h1
    _ = Real.log 2 + s * Real.log s := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    _ ≤ 1 + s * (s - 1) := by gcongr
    _ ≤ s ^ 2 := by nlinarith

private lemma w616471 {L β : Type} [Field L] [Fintype β] {s : ℕ} (r : Fin s → β → L)
    (hr : LinearIndependent L r) :
    ∃ c : Fin s → β, Function.Injective c ∧ (Matrix.of fun i k => r i (c k)).det ≠ 0 := by
  classical
  let A : Matrix (Fin s) β L := Matrix.of r
  have hrank : A.rank = s := by
    rw [Matrix.rank_eq_finrank_span_row]
    exact (finrank_span_eq_card hr).trans (Fintype.card_fin s)
  have htop : Submodule.span L (Set.range A.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_cols, hrank, Module.finrank_fin_fun]
  obtain ⟨κ, a, ha, w217862, hli⟩ := exists_linearIndependent' L A.col
  rw [htop] at w217862
  let bs : Basis κ L (Fin s → L) := Basis.mk hli (by rw [w217862])
  let e : κ ≃ Fin s := bs.indexEquiv (Pi.basisFun L (Fin s))
  refine ⟨a ∘ e.symm, ha.comp e.symm.injective, ?_⟩
  have hcol : LinearIndependent L (Matrix.of fun i k => r i ((a ∘ e.symm) k)).col := by
    have hc : (Matrix.of fun i k => r i ((a ∘ e.symm) k)).col = (A.col ∘ a) ∘ e.symm := by
      ext k i
      rfl
    rw [hc]
    exact hli.comp e.symm e.symm.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 hcol)).ne_zero

private lemma w073951 {ι : Type} [Fintype ι] [DecidableEq ι] (d : ℕ) :
    (Finset.finsuppAntidiag (Finset.univ : Finset ι) d).card ≤ (d + 1) ^ Fintype.card ι := by
  classical
  have hle : ∀ α ∈ Finset.finsuppAntidiag (Finset.univ : Finset ι) d, ∀ i, α i < d + 1 := by
    intro α hα i
    have h : ∑ j, α j = d := (Finset.mem_finsuppAntidiag.1 hα).1
    have := Finset.single_le_sum (fun j _ => Nat.zero_le (α j)) (Finset.mem_univ i)
    omega
  calc (Finset.finsuppAntidiag (Finset.univ : Finset ι) d).card
      ≤ (Finset.univ : Finset (ι → Fin (d + 1))).card := by
        refine Finset.card_le_card_of_injOn
          (fun α => if h : ∀ i, α i < d + 1 then fun i => ⟨α i, h i⟩ else fun _ => 0)
          (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
        intro α hα α' hα' h
        simp only [dif_pos (hle α hα), dif_pos (hle α' hα')] at h
        ext i
        exact congrArg Fin.val (congrFun h i)
    _ = (d + 1) ^ Fintype.card ι := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

private lemma w578906 {ι κ : Type} [Fintype κ] [DecidableEq ι] [DecidableEq κ] {F : Type} [Field F] [NumberField F] {s : ℕ}
    (g : Fin s → κ × (ι →₀ ℕ)) (hg : Function.Injective g) (x : κ → MvPolynomial ι F) (μ : ι →₀ ℕ) :
    ∑ i, logHeight₁ (if (g i).2 ≤ μ then (x (g i).1).coeff (μ - (g i).2) else 0) ≤
      ∑ k, w913095 (x k) := by
  let T := Finset.univ.filter fun i => (g i).2 ≤ μ
  let φ : Fin s → κ × (ι →₀ ℕ) := fun i => ((g i).1, μ - (g i).2)
  let H : κ × (ι →₀ ℕ) → ℝ := fun p => logHeight₁ ((x p.1).coeff p.2)
  let U : Finset (ι →₀ ℕ) := Finset.univ.biUnion fun k => (x k).support
  have hφ : Set.InjOn φ T := by
    intro i hi j hj h
    have hi' := (Finset.mem_filter.1 hi).2
    have hj' := (Finset.mem_filter.1 hj).2
    simp only [φ, Prod.mk.injEq] at h
    exact hg (Prod.ext h.1 ((tsub_right_inj hi' hj').1 h.2))
  have h1 : ∑ i, logHeight₁ (if (g i).2 ≤ μ then (x (g i).1).coeff (μ - (g i).2) else 0) =
      ∑ i ∈ T, H (φ i) := by
    have hz : ∀ i ∈ (Finset.univ : Finset (Fin s)), i ∉ T →
        logHeight₁ (if (g i).2 ≤ μ then (x (g i).1).coeff (μ - (g i).2) else 0) = 0 := by
      intro i _ hi
      have hn : ¬ (g i).2 ≤ μ := fun h => hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      rw [if_neg hn, logHeight₁_zero]
    rw [← Finset.sum_subset (Finset.subset_univ T) hz]
    exact Finset.sum_congr rfl fun i hi => by rw [if_pos (Finset.mem_filter.1 hi).2]
  have h2 : ∑ i ∈ T, H (φ i) = ∑ p ∈ T.image φ, H p := (Finset.sum_image hφ).symm
  have h3 : ∑ p ∈ T.image φ, H p ≤ ∑ p ∈ (Finset.univ : Finset κ) ×ˢ U, H p := by
    classical
    have hH : ∀ p, 0 ≤ H p := fun p => zero_le_logHeight₁ _
    calc ∑ p ∈ T.image φ, H p
        = ∑ p ∈ (T.image φ).filter (fun p => (x p.1).coeff p.2 ≠ 0), H p := by
          refine (Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp => ?_).symm
          have : (x p.1).coeff p.2 = 0 := by
            by_contra w713276
            exact hp (Finset.mem_filter.2 ⟨by assumption, w713276⟩)
          simp only [H, this, logHeight₁_zero]
      _ ≤ ∑ p ∈ (Finset.univ : Finset κ) ×ˢ U, H p := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => hH p
          have hp' := (Finset.mem_filter.1 hp).2
          exact Finset.mem_product.2 ⟨Finset.mem_univ _,
            Finset.mem_biUnion.2 ⟨p.1, Finset.mem_univ _, mem_support_iff.2 hp'⟩⟩
  have h4 : ∑ p ∈ (Finset.univ : Finset κ) ×ˢ U, H p = ∑ k, w913095 (x k) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine (Finset.sum_subset (fun α hα => Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, hα⟩) ?_).symm
    intro α _ hα
    simp only [H, notMem_support_iff.1 hα, logHeight₁_zero]
  rw [h1, h2, ← h4]
  exact h3

open Matrix in
theorem w073417 {F ι κ : Type} [Field F] [NumberField F] [Fintype ι] [Fintype κ]
    (f : κ → MvPolynomial ι F) {m N : ℕ} (hf : ∀ k, (f k).IsHomogeneous m) (hmN : m ≤ N) (b : ι)
    (hmem : X b ^ N ∈ Ideal.span (Set.range f)) :
    ∃ a : κ → MvPolynomial ι F, ∑ k, a k * f k = X b ^ N ∧ ∀ k, (a k).IsHomogeneous (N - m) ∧
      w913095 (a k) ≤ ((Fintype.card κ * (N + 1) ^ Fintype.card ι + 1) ^ 3 : ℕ) *
        (∑ j, w913095 (f j) + finrank ℚ F) := by
  classical
  set S : ℝ := ∑ j, w913095 (f j) with w677583
  set w506766 : ℝ := (finrank ℚ F : ℝ) with w418463
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  have w121203 : 0 ≤ w506766 := Nat.cast_nonneg _
  let w224615 : Finset (ι →₀ ℕ) := Finset.finsuppAntidiag Finset.univ (N - m)
  let w379601 : Finset (ι →₀ ℕ) := Finset.finsuppAntidiag Finset.univ N
  have w244713 : ∀ ν : ι →₀ ℕ, ν.degree = N - m → ν ∈ w224615 := fun ν h =>
    Finset.mem_finsuppAntidiag.2 ⟨(Finsupp.degree_eq_sum ν).symm.trans h, Finset.subset_univ _⟩
  have w646551 : ∀ ν : ι →₀ ℕ, ν.degree = N → ν ∈ w379601 := fun ν h =>
    Finset.mem_finsuppAntidiag.2 ⟨(Finsupp.degree_eq_sum ν).symm.trans h, Finset.subset_univ _⟩
  have w109201 : ∀ ν ∈ w224615, ν.degree = N - m := fun ν h =>
    (Finsupp.degree_eq_sum ν).trans (Finset.mem_finsuppAntidiag.1 h).1
  let col : κ × w224615 → MvPolynomial ι F := fun j => monomial (j.2 : ι →₀ ℕ) 1 * f j.1
  have w793231 : ∀ j, (col j).IsHomogeneous N := fun j => by
    have := (isHomogeneous_monomial (1 : F) (w109201 _ j.2.2)).mul (hf j.1)
    rwa [Nat.sub_add_cancel hmN] at this
  have w393951 : (X b ^ N : MvPolynomial ι F).IsHomogeneous N := by
    simpa using (isHomogeneous_X F b).pow N
  have w477261 : (X b ^ N : MvPolynomial ι F) ∈ Submodule.span F (Set.range col) := by
    obtain ⟨a, ha⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hmem
    have h1 : (X b ^ N : MvPolynomial ι F) = ∑ k, homogeneousComponent (N - m) (a k) * f k := by
      rw [← w439130.V.w618655.w798481.w682428.w723360 a f hf hmN, ha,
        homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2 w393951), if_pos rfl]
    rw [h1]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [(homogeneousComponent (N - m) (a k)).as_sum, Finset.sum_mul]
    refine Submodule.sum_mem _ fun ν hν => ?_
    have w713990 : ν.degree = N - m := by
      by_contra h
      exact (mem_support_iff.1 hν) ((homogeneousComponent_isHomogeneous (N - m) (a k)).coeff_eq_zero h)
    have heq : monomial ν ((homogeneousComponent (N - m) (a k)).coeff ν) * f k =
        (homogeneousComponent (N - m) (a k)).coeff ν • col (k, ⟨ν, w244713 ν w713990⟩) := by
      simp only [col, ← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  let π : MvPolynomial ι F →ₗ[F] (w379601 → F) := LinearMap.pi fun μ => lcoeff (R := F) (μ : ι →₀ ℕ)
  have hπ : ∀ p (μ : w379601), π p μ = p.coeff (μ : ι →₀ ℕ) := fun _ _ => rfl
  let c : κ × w224615 → w379601 → F := fun j => π (col j)
  let e : w379601 → F := π (X b ^ N)
  have he : e ∈ Submodule.span F (Set.range c) := by
    have := Submodule.mem_map_of_mem (f := π) w477261
    rwa [Submodule.map_span, ← Set.range_comp] at this
  obtain ⟨κ', a', ha', w217862, hli⟩ := exists_linearIndependent' F c
  haveI : Finite κ' := Finite.of_injective a' ha'
  set s := Nat.card κ' with hs
  let eq' : κ' ≃ Fin s := Finite.equivFin κ'
  let J : Fin s → κ × w224615 := a' ∘ eq'.symm
  have w513829 : Function.Injective J := ha'.comp eq'.symm.injective
  let r : Fin s → w379601 → F := fun i => c (J i)
  have w805868 : LinearIndependent F r := hli.comp eq'.symm eq'.symm.injective
  have w000827 : Submodule.span F (Set.range r) = Submodule.span F (Set.range c) := by
    rw [← w217862]
    congr 1
    ext y
    simp only [Set.mem_range, Function.comp_apply, r, J]
    exact ⟨fun ⟨i, hi⟩ => ⟨eq'.symm i, hi⟩, fun ⟨k, hk⟩ => ⟨eq' k, by simpa using hk⟩⟩
  obtain ⟨ρ, -, w557112⟩ := w616471 r w805868
  obtain ⟨u, hu⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 (w000827 ▸ he)
  let A : Matrix (Fin s) (Fin s) F := Matrix.of fun k i => r i (ρ k)
  have hA : A.det ≠ 0 := by
    have h := w557112
    rw [← Matrix.det_transpose] at h
    exact h
  have w020695 : A *ᵥ u = fun k => e (ρ k) := by
    funext k
    have := congrFun hu (ρ k)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hdU : IsUnit A.det := isUnit_iff_ne_zero.2 hA
  have hinj : Function.Injective A.mulVec := by
    intro x y hxy
    calc x = A⁻¹ *ᵥ (A *ᵥ x) := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdU, Matrix.one_mulVec]
      _ = A⁻¹ *ᵥ (A *ᵥ y) := by rw [hxy]
      _ = y := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdU, Matrix.one_mulVec]
  have w294798 : ∀ i, u i = (A.updateCol i fun k => e (ρ k)).det / A.det := by
    have hu' : u = A.det⁻¹ • Matrix.cramer A (fun k => e (ρ k)) := by
      apply hinj
      rw [w020695, Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ hA, one_smul]
    intro i
    rw [hu', Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply, div_eq_inv_mul]
  have hP : ∑ i, u i • col (J i) = X b ^ N := by
    have w627885 : (∑ i, u i • col (J i)) ∈ homogeneousSubmodule ι F N :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ((mem_homogeneousSubmodule _ _).2 (w793231 _))
    have w635700 : π (∑ i, u i • col (J i)) = e := by
      rw [map_sum]
      simp only [map_smul]
      exact hu
    ext μ
    by_cases hμ : μ.degree = N
    · exact congrFun w635700 ⟨μ, w646551 μ hμ⟩
    · rw [((mem_homogeneousSubmodule _ _).1 w627885).coeff_eq_zero hμ, w393951.coeff_eq_zero hμ]
  have w908846 : ∀ w219224 : Fin s, ∑ i, logHeight₁ (r i (ρ w219224)) ≤ S := by
    intro w219224
    have hg : Function.Injective fun i => ((J i).1, ((J i).2 : ι →₀ ℕ)) := by
      intro i j h
      simp only [Prod.mk.injEq] at h
      exact w513829 (Prod.ext h.1 (Subtype.ext h.2))
    refine (Finset.sum_congr rfl fun i _ => ?_).trans_le (w578906 _ hg f (ρ w219224 : ι →₀ ℕ))
    simp only [r, c, hπ, col, coeff_monomial_mul', one_mul]
  let w : Fin s → Option (Fin s) → F := fun w219224 o => o.elim (e (ρ w219224)) fun i => r i (ρ w219224)
  have hw0 : ∀ w219224, w w219224 ≠ 0 := by
    intro w219224 w058584
    apply hA
    exact Matrix.det_eq_zero_of_row_eq_zero w219224 fun i => congrFun w058584 (some i)
  have w291673 : ∀ w219224, logHeight (w w219224) ≤ S := by
    intro w219224
    rw [← logHeight_comp_equiv (finSuccEquiv s) (w w219224)]
    refine (w439130.V.w159965.w243799 _).trans ?_
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp (finSuccEquiv s) (fun o => logHeight₁ (w w219224 o)), Fintype.sum_option]
    have he0 : logHeight₁ (w w219224 none) = 0 := by
      simp only [w, Option.elim, e, hπ, X_pow_eq_monomial, coeff_monomial]
      split_ifs <;> simp [logHeight₁_one, logHeight₁_zero]
    rw [he0, zero_add]
    exact w908846 w219224
  have w663595 : ∀ t : ℕ, 0 ≤ w506766 * (t : ℝ) ^ 2 + t * S := fun t =>
    add_nonneg (mul_nonneg w121203 (by positivity)) (mul_nonneg (Nat.cast_nonneg _) hS0)
  have w108786 : ∀ i, logHeight₁ (u i) ≤ w506766 * (s : ℝ) ^ 2 + s * S := by
    intro i
    have hs1 : 1 ≤ s := Fin.pos i
    have hA' : (A.updateCol i fun k => e (ρ k)) =
        Matrix.of fun w219224 i' => w w219224 (Function.update (some : Fin s → Option (Fin s)) i none i') := by
      ext w219224 i'
      simp only [Matrix.updateCol_apply, Matrix.of_apply, Function.update_apply, A, w]
      split_ifs <;> rfl
    have w671926 : A = Matrix.of fun w219224 i' => w w219224 (some i') := Matrix.ext fun _ _ => rfl
    rw [w294798 i, logHeight₁_div_eq_logHeight, hA', w671926]
    refine (w886522 w hw0 _ _).trans ?_
    have hsum : ∑ w219224, logHeight (w w219224) ≤ s * S := by
      calc ∑ w219224, logHeight (w w219224) ≤ ∑ w133798 : Fin s, S := Finset.sum_le_sum fun w219224 _ => w291673 w219224
        _ = s * S := by simp
    have w463900 := w745875 hs1
    rw [totalWeight_eq_finrank]
    have : (finrank ℚ F : ℝ) * Real.log (s.factorial * 2) ≤ finrank ℚ F * s ^ 2 :=
      mul_le_mul_of_nonneg_left w463900 (Nat.cast_nonneg _)
    linarith
  let a : κ → MvPolynomial ι F := fun k =>
    ∑ i, if (J i).1 = k then monomial ((J i).2 : ι →₀ ℕ) (u i) else 0
  have w934672 : ∀ k, (a k).IsHomogeneous (N - m) := fun k => by
    refine (mem_homogeneousSubmodule _ _).1 (Submodule.sum_mem _ fun i _ => ?_)
    split_ifs
    · exact (mem_homogeneousSubmodule _ _).2 (isHomogeneous_monomial _ (w109201 _ (J i).2.2))
    · exact Submodule.zero_mem _
  have hsS : s ≤ Fintype.card κ * w224615.card := by
    have := Nat.card_le_card_of_injective a' ha'
    simpa [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_coe] using this
  refine ⟨a, ?_, fun k => ⟨w934672 k, ?_⟩⟩
  · rw [← hP]
    simp only [a, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [col, Finset.sum_ite_eq, Finset.sum_ite_eq', ← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]
  ·
    have w639332 : ∀ α, logHeight₁ ((a k).coeff α) ≤ w506766 * (s : ℝ) ^ 2 + s * S := by
      intro α
      have hc : (a k).coeff α =
          ∑ i ∈ Finset.univ.filter (fun i => (J i).1 = k ∧ ((J i).2 : ι →₀ ℕ) = α), u i := by
        simp only [a, coeff_sum]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with h1 h2 h2 <;> simp_all [coeff_monomial]
      rw [hc]
      rcases (Finset.univ.filter (fun i => (J i).1 = k ∧ ((J i).2 : ι →₀ ℕ) = α)).eq_empty_or_nonempty with
        hT | ⟨i₀, hi₀⟩
      · rw [hT, Finset.sum_empty, logHeight₁_zero]
        exact w663595 s
      · have hT : Finset.univ.filter (fun i => (J i).1 = k ∧ ((J i).2 : ι →₀ ℕ) = α) = {i₀} := by
          refine Finset.eq_singleton_iff_unique_mem.2 ⟨hi₀, fun j hj => ?_⟩
          have h1 := (Finset.mem_filter.1 hj).2
          have h2 := (Finset.mem_filter.1 hi₀).2
          exact w513829 (Prod.ext (h1.1.trans h2.1.symm) (Subtype.ext (h1.2.trans h2.2.symm)))
        rw [hT, Finset.sum_singleton]
        exact w108786 i₀
    have hsupp : (a k).support ⊆ w224615 := fun α hα => w244713 α (by
      by_contra h
      exact (mem_support_iff.1 hα) ((w934672 k).coeff_eq_zero h))
    have hcard := w073951 (ι := ι) (N - m)
    have hκ : 0 < Fintype.card κ := Fintype.card_pos_iff.2 ⟨k⟩
    set Q : ℕ := Fintype.card κ * (N + 1) ^ Fintype.card ι with hQ
    have hP1 : (N - m + 1) ^ Fintype.card ι ≤ (N + 1) ^ Fintype.card ι := Nat.pow_le_pow_left (by omega) _
    have w042860 : w224615.card ≤ Q := hcard.trans (hP1.trans (Nat.le_mul_of_pos_left _ hκ))
    have w034466 : s ≤ Q := hsS.trans (Nat.mul_le_mul_left _ (hcard.trans hP1))
    have h1 : w913095 (a k) ≤ (a k).support.card * (w506766 * (s : ℝ) ^ 2 + s * S) := by
      unfold w913095
      have := Finset.sum_le_card_nsmul (a k).support _ _ fun α _ => w639332 α
      rw [nsmul_eq_mul] at this
      exact this
    have w626210 : ((a k).support.card : ℝ) ≤ Q := by exact_mod_cast (Finset.card_le_card hsupp).trans w042860
    have w793417 : (s : ℝ) ≤ Q := by exact_mod_cast w034466
    have w307765 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
    have w344415 : (s : ℝ) ^ 2 ≤ (Q : ℝ) ^ 2 := by gcongr
    have h2 : w506766 * (s : ℝ) ^ 2 + s * S ≤ w506766 * (Q : ℝ) ^ 2 + Q * S := by
      nlinarith [mul_le_mul_of_nonneg_left w344415 w121203, mul_le_mul_of_nonneg_right w793417 hS0]
    have h3 : ((a k).support.card : ℝ) * (w506766 * (s : ℝ) ^ 2 + s * S) ≤ Q * (w506766 * (Q : ℝ) ^ 2 + Q * S) :=
      mul_le_mul w626210 h2 (w663595 s) w307765
    have h4 : (Q : ℝ) * (w506766 * (Q : ℝ) ^ 2 + Q * S) ≤ ((Q : ℝ) + 1) ^ 3 * (S + w506766) := by
      have hq3 : (Q : ℝ) ^ 3 ≤ ((Q : ℝ) + 1) ^ 3 := by gcongr; linarith
      have w423175 : (Q : ℝ) ^ 2 ≤ ((Q : ℝ) + 1) ^ 3 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hq3 w121203, mul_le_mul_of_nonneg_right w423175 hS0]
    calc w913095 (a k) ≤ _ := h1
      _ ≤ _ := h3
      _ ≤ _ := h4
      _ = _ := by push_cast; ring

end w387988.w430892.w577383
