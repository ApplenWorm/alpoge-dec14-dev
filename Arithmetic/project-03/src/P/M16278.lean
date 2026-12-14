module
public import P.M87805
import P.M50812

noncomputable section

namespace w439130.w611278

open MvPolynomial NumberField Height Module

section Local

variable {K : Type*} [Field K] {σ : Type*}

private lemma w799126 (v : AbsoluteValue K ℝ) (c : ℤ) : v (c : K) ≤ |(c : ℝ)| := by
  have hn : ∀ m : ℕ, v (m : K) ≤ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      push_cast
      calc v ((m : K) + 1) ≤ v (m : K) + v 1 := v.add_le _ _
        _ ≤ m + 1 := by rw [v.map_one]; linarith
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg c <;> simpa using hn m

private lemma w323155 [Fintype σ] (v : AbsoluteValue K ℝ) {x : σ → K} {ρ : σ → ℝ}
    (hρ : ∀ i, v (x i) ≤ ρ i) (d : σ →₀ ℕ) :
    v (∏ i ∈ d.support, x i ^ d i) ≤ ∏ i, ρ i ^ d i := by
  rw [map_prod]
  simp_rw [map_pow]
  calc ∏ i ∈ d.support, v (x i) ^ d i ≤ ∏ i ∈ d.support, ρ i ^ d i := by
        gcongr with i hi
        exact hρ i
    _ = ∏ i, ρ i ^ d i := Finset.prod_subset (Finset.subset_univ _)
          (fun i _ hi => by rw [Finsupp.notMem_support_iff.mp hi, pow_zero])

private lemma w415422 (v : AbsoluteValue K ℝ) (G : MvPolynomial σ ℤ) (x : σ → K) {β : ℝ}
    (h : ∀ d ∈ G.support, v (∏ i ∈ d.support, x i ^ d i) ≤ β) :
    v (aeval x G) ≤ (∑ d ∈ G.support, |(G.coeff d : ℝ)|) * β := by
  rw [aeval_def, eval₂_eq, Finset.sum_mul]
  refine (AbsoluteValue.sum_le v _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [map_mul, algebraMap_int_eq, Int.coe_castRingHom]
  exact mul_le_mul (w799126 v _) (h d hd) (v.nonneg _) (abs_nonneg _)

private lemma w156787 {v : AbsoluteValue K ℝ} (w573381 : IsNonarchimedean v)
    (G : MvPolynomial σ ℤ) (x : σ → K) {β : ℝ} (hβ : 0 ≤ β)
    (h : ∀ d ∈ G.support, v (∏ i ∈ d.support, x i ^ d i) ≤ β) : v (aeval x G) ≤ β := by
  rw [aeval_def, eval₂_eq]
  refine w573381.apply_sum_le.trans (Real.iSup_le (fun d => ?_) hβ)
  rw [map_mul, algebraMap_int_eq, Int.coe_castRingHom]
  have h1 : v ((G.coeff d : ℤ) : K) ≤ 1 :=
    w573381.apply_intCast_le_one (by simp) (by simp) (fun a => v.map_neg a)
  exact (mul_le_mul h1 (h d d.prop) (v.nonneg _) zero_le_one).trans_eq (one_mul β)

end Local

section w854257

open AdmissibleAbsValues

variable {K : Type*} [Field K] [AdmissibleAbsValues K]

private lemma w386316 {ι : Type*} [Finite ι] {x : ι → K} (hx : x ≠ 0) :
    (fun v : nonarchAbsVal (K := K) ↦ ⨆ i, v.val (x i)).HasFiniteMulSupport := by
  have : Nonempty {j // x j ≠ 0} := nonempty_subtype.mpr <| Function.ne_iff.mp hx
  suffices (fun v : nonarchAbsVal (K := K) ↦
      ⨆ i : {j // x j ≠ 0}, v.val (x i)).HasFiniteMulSupport by
    convert this using 2 with v
    obtain ⟨i, hi⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
    have : Nonempty ι := .intro i
    refine le_antisymm (ciSup_le fun j ↦ ?_) (ciSup_le fun ⟨j, hj⟩ ↦ Finite.le_ciSup_of_le j le_rfl)
    rcases eq_or_ne (x j) 0 with h | h
    · rw [h, v.val.map_zero]
      exact Real.iSup_nonneg' ⟨⟨i, hi⟩, v.val.nonneg ..⟩
    · exact Finite.le_ciSup_of_le ⟨j, h⟩ le_rfl
  exact Function.HasFiniteMulSupport.iSup fun j => hasFiniteMulSupport j.prop

private lemma w862333 {ι ι' : Type*} [Finite ι] [Finite ι'] {x : ι → K}
    (hx : x ≠ 0) (z : ι' → K) (k : ℕ) {B : ℝ} (hB : 1 ≤ B)
    (w075085 : ∀ v ∈ archAbsVal (K := K), ∀ j, v (z j) ≤ B * (⨆ i, v (x i)) ^ k)
    (hnon : ∀ v ∈ nonarchAbsVal (K := K), ∀ j, v (z j) ≤ (⨆ i, v (x i)) ^ k) :
    mulHeight z ≤ B ^ totalWeight K * mulHeight x ^ k := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [mulHeight_zero]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) (one_le_pow₀ (one_le_mulHeight x))
  have := (Function.ne_iff.mp hz).nonempty
  have w409063 := w386316 hx
  have w146112 := w386316 hz
  rw [Height.mulHeight_eq hz, Height.mulHeight_eq hx, mul_pow, ← mul_assoc]
  have e1 : B ^ totalWeight K * ((archAbsVal (K := K)).map fun v => ⨆ i, v (x i)).prod ^ k =
      ((archAbsVal (K := K)).map fun v => B * (⨆ i, v (x i)) ^ k).prod := by
    rw [Multiset.prod_map_mul, Multiset.prod_map_pow, Multiset.map_const', Multiset.prod_replicate]
    rfl
  have hA : ((archAbsVal (K := K)).map fun v => ⨆ j, v (z j)).prod ≤
      B ^ totalWeight K * ((archAbsVal (K := K)).map fun v => ⨆ i, v (x i)).prod ^ k := by
    rw [e1]
    exact Multiset.prod_map_le_prod_map₀ _ _ (fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _)
      fun v w573381 => Real.iSup_le (w075085 v w573381) (mul_nonneg (zero_le_one.trans hB)
        (pow_nonneg (Real.iSup_nonneg_of_nonnegHomClass v _) _))
  have hN : ∏ᶠ v : nonarchAbsVal (K := K), ⨆ j, v.val (z j) ≤
      (∏ᶠ v : nonarchAbsVal (K := K), ⨆ i, v.val (x i)) ^ k := by
    rw [finprod_pow w409063]
    exact finprod_le_finprod₀ w146112 (fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _) (w409063.pow k)
      fun v => Real.iSup_le (hnon v.val v.prop) (pow_nonneg
        (Real.iSup_nonneg_of_nonnegHomClass v.val _) _)
  exact mul_le_mul hA hN (finprod_nonneg fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _)
    (mul_nonneg (pow_nonneg (zero_le_one.trans hB) _) (pow_nonneg
      (Multiset.prod_map_nonneg fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _) _))

end w854257

section Norm

variable {σ τ : Type*}

private def w661807 (G : MvPolynomial σ ℤ) : ℝ := ∑ d ∈ G.support, |(G.coeff d : ℝ)|

private lemma w931432 (G : MvPolynomial σ ℤ) : 0 ≤ w661807 G :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma w572046 (G : MvPolynomial σ ℤ) {s : Finset (σ →₀ ℕ)}
    (hs : G.support ⊆ s) : w661807 G = ∑ d ∈ s, |(G.coeff d : ℝ)| :=
  Finset.sum_subset hs fun d _ hd => by rw [MvPolynomial.notMem_support_iff.mp hd]; simp

private lemma w983077 (G H : MvPolynomial σ ℤ) :
    w661807 (G + H) ≤ w661807 G + w661807 H := by
  classical
  rw [w572046 G (Finset.subset_union_left (s₂ := H.support)),
    w572046 H (Finset.subset_union_right (s₁ := G.support)),
    w572046 (G + H) support_add, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [show (G + H).coeff d = G.coeff d + H.coeff d by simp]
  push_cast
  exact abs_add_le _ _

private lemma w396325 {ι : Type*} (s : Finset ι) (G : ι → MvPolynomial σ ℤ) :
    w661807 (∑ i ∈ s, G i) ≤ ∑ i ∈ s, w661807 (G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w661807]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (w983077 _ _).trans (add_le_add le_rfl ih)

private lemma w979642 (m : σ →₀ ℕ) (a : ℤ) :
    w661807 (monomial m a) ≤ |(a : ℝ)| := by
  classical
  rw [w572046 _ support_monomial_subset]
  simp

private lemma w366653 (G H : MvPolynomial σ ℤ) :
    w661807 (G * H) ≤ w661807 G * w661807 H := by
  conv_lhs => rw [G.as_sum, H.as_sum, Finset.sum_mul_sum]
  refine (w396325 _ _).trans ?_
  rw [w661807, w661807, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun d _ => (w396325 _ _).trans
    (Finset.sum_le_sum fun e _ => ?_)
  rw [monomial_mul_monomial]
  refine (w979642 _ _).trans (le_of_eq ?_)
  push_cast
  rw [abs_mul]

private lemma w402108 (f : σ → τ) (G : MvPolynomial σ ℤ) :
    w661807 (rename f G) ≤ w661807 G := by
  conv_lhs => rw [G.as_sum, map_sum]
  refine (w396325 _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [rename_monomial]
  exact w979642 _ _

private lemma w736194 (s : σ) (i : ℕ) : w661807 (X s ^ i : MvPolynomial σ ℤ) ≤ 1 := by
  rw [X_pow_eq_monomial]
  simpa using w979642 (Finsupp.single s i) (1 : ℤ)

private lemma w886380 (w : σ → ℕ) (m : ℕ)
    (G : MvPolynomial σ ℤ) : w661807 (weightedHomogeneousComponent w m G) ≤ w661807 G := by
  have hs : (weightedHomogeneousComponent w m G).support ⊆ G.support := by
    intro d hd
    rw [MvPolynomial.mem_support_iff, coeff_weightedHomogeneousComponent] at hd
    split_ifs at hd
    · exact MvPolynomial.mem_support_iff.mpr hd
    · exact absurd rfl hd
  rw [w572046 _ hs, w661807]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [coeff_weightedHomogeneousComponent]
  split_ifs <;> simp

private lemma w202137 [Fintype σ] (G : MvPolynomial σ ℤ) {M D : ℕ}
    (hc : ∀ d, |G.coeff d| ≤ M) (hd : ∀ d ∈ G.support, ∀ i, d i ≤ D) :
    w661807 G ≤ M * (D + 1) ^ Fintype.card σ := by
  classical
  let S : Finset (σ →₀ ℕ) := (Fintype.piFinset fun _ : σ => Finset.range (D + 1)).map
    Finsupp.equivFunOnFinite.symm.toEmbedding
  have hS : G.support ⊆ S := by
    intro d w382075
    simp only [S, Finset.mem_map_equiv, Equiv.symm_symm, Fintype.mem_piFinset, Finset.mem_range,
      Finsupp.equivFunOnFinite_apply]
    exact fun i => Nat.lt_succ_of_le (hd d w382075 i)
  have hcard : S.card = (D + 1) ^ Fintype.card σ := by simp [S, Fintype.card_piFinset]
  calc w661807 G ≤ ∑ _d ∈ S, (M : ℝ) := by
        rw [w572046 G hS]
        exact Finset.sum_le_sum fun d _ => by exact_mod_cast hc d
    _ = M * (D + 1) ^ Fintype.card σ := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
        push_cast
        ring

private lemma w663916 {G : MvPolynomial σ ℤ} {d : σ →₀ ℕ} (hd : d ∈ G.support)
    (i : σ) : d i ≤ G.totalDegree :=
  (Finsupp.le_degree i d).trans (le_totalDegree hd)

end Norm

section Cone

variable (𝒞 : Cone)

private lemma v551194 (d : 𝒞.θ ⊕ 𝒞.η →₀ ℕ) :
    Finsupp.weight (Sum.elim (fun _ => 1) 𝒞.wt) d =
      ∑ a, d (.inl a) + ∑ b, d (.inr b) * 𝒞.wt b := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [smul_eq_mul]

private lemma w113283 (b : 𝒞.η) (q : Polynomial (MvPolynomial 𝒞.θ ℤ))
    (hq : q.Monic) (w403134 : q.eval₂ (rename Sum.inl).toRingHom (X (.inr b)) ∈ 𝒞.I) :
    ∃ R : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ, X (.inr b) ^ q.natDegree + R ∈ 𝒞.I ∧
      R.IsWeightedHomogeneous (Sum.elim (fun _ => 1) 𝒞.wt) (q.natDegree * 𝒞.wt b) ∧
      (∀ d ∈ R.support, d (.inr b) < q.natDegree ∧ ∀ b', b' ≠ b → d (.inr b') = 0) ∧
      w661807 R ≤ ∑ i ∈ Finset.range q.natDegree, w661807 (q.coeff i) := by
  classical
  set ω : 𝒞.θ ⊕ 𝒞.η → ℕ := Sum.elim (fun _ => 1) 𝒞.wt with hω
  set n := q.natDegree
  set E := q.eval₂ (rename Sum.inl).toRingHom (X (.inr b) : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)
  have w244328 : (X (.inr b) ^ n : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ).IsWeightedHomogeneous ω
      (n * 𝒞.wt b) := by
    rw [X_pow_eq_monomial]
    apply isWeightedHomogeneous_monomial
    simp [ω, Finsupp.weight_apply, Finsupp.sum_single_index]
  have hE : E - X (.inr b) ^ n =
      ∑ i ∈ Finset.range n, rename Sum.inl (q.coeff i) * X (.inr b) ^ i := by
    have h := congrArg
      (Polynomial.eval₂ (rename Sum.inl).toRingHom (X (.inr b) : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ))
      hq.as_sum
    rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum] at h
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow] at h
    rw [show E = _ from h, add_sub_cancel_left]
    rfl
  refine ⟨weightedHomogeneousComponent ω (n * 𝒞.wt b) (E - X (.inr b) ^ n), ?_,
    weightedHomogeneousComponent_isWeightedHomogeneous _ _, ?_, ?_⟩
  · have := 𝒞.w582376 E w403134 (n * 𝒞.wt b)
    rwa [show E = (E - X (.inr b) ^ n) + X (.inr b) ^ n by ring, map_add,
      w244328.weightedHomogeneousComponent_same, add_comm] at this
  · intro d hd
    rw [MvPolynomial.mem_support_iff, coeff_weightedHomogeneousComponent] at hd
    split_ifs at hd with hw
    · rw [hE, coeff_sum] at hd
      obtain ⟨i, hi, w713276⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
      rw [X_pow_eq_monomial, coeff_mul_monomial'] at w713276
      split_ifs at w713276 with hle
      · have hmem : d - Finsupp.single (Sum.inr b) i ∈ (rename Sum.inl (q.coeff i)).support :=
          MvPolynomial.mem_support_iff.mpr (by simpa using w713276)
        rw [support_rename_of_injective Sum.inl_injective, Finset.mem_image] at hmem
        obtain ⟨u, -, hu⟩ := hmem
        have key : ∀ b', d (.inr b') - Finsupp.single (Sum.inr b) i (.inr b') = 0 := fun b' => by
          rw [← Finsupp.tsub_apply, ← hu, Finsupp.mapDomain_of_notMem_range]
          simp
        have hib : i ≤ d (.inr b) := by simpa using hle (Sum.inr b)
        have w660186 : i < n := Finset.mem_range.mp hi
        refine ⟨?_, fun b' hb' => ?_⟩
        · have := key b
          simp at this
          omega
        · have := key b'
          simpa [Finsupp.single_apply, Ne.symm hb'] using this
      · exact absurd rfl w713276
    · exact absurd rfl hd
  · refine (w886380 _ _ _).trans ?_
    rw [hE]
    refine (w396325 _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (w366653 _ _).trans ?_
    calc w661807 (rename Sum.inl (q.coeff i)) * w661807 (X (Sum.inr b) ^ i :
          MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) ≤ w661807 (q.coeff i) * 1 :=
          mul_le_mul (w402108 _ _) (w736194 _ _) (w931432 _)
            (w931432 _)
      _ = w661807 (q.coeff i) := mul_one _

end Cone

section Bounds

variable (𝒞 : Cone) {K : Type*} [Field K]

private lemma w680689 (v : AbsoluteValue K ℝ) {κ : ℝ} (x : 𝒞.θ ⊕ 𝒞.η → K) {μ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ : ∀ a, v (x (.inl a)) ≤ μ) (b : 𝒞.η) (n : ℕ)
    (R : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (w221876 : aeval x (X (.inr b) ^ n + R) = 0)
    (w675626 : R.IsWeightedHomogeneous (Sum.elim (fun _ => 1) 𝒞.wt) (n * 𝒞.wt b))
    (hRs : ∀ d ∈ R.support, d (.inr b) < n ∧ ∀ b', b' ≠ b → d (.inr b') = 0)
    (hsum : ∀ β, 0 ≤ β → (∀ d ∈ R.support, v (∏ i ∈ d.support, x i ^ d i) ≤ β) →
      v (aeval x R) ≤ κ * β) :
    v (x (.inr b)) ≤ max 1 κ * μ ^ 𝒞.wt b := by
  set w := 𝒞.wt b
  set w491099 := v (x (.inr b)) with hyv
  rcases Nat.eq_zero_or_pos n with hn | hn
  · exfalso
    have hR : R = 0 := by
      rw [← MvPolynomial.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
      intro d hd
      have := (hRs d hd).1
      omega
    simp [hR, hn] at w221876
  have hy : w491099 ^ n = v (aeval x R) := by
    rw [map_add, map_pow, aeval_X, add_eq_zero_iff_eq_neg] at w221876
    rw [hyv, ← map_pow, w221876, AbsoluteValue.map_neg]
  by_cases hle : w491099 ≤ μ ^ w
  · exact hle.trans (le_mul_of_one_le_left (pow_nonneg hμ0 _) (le_max_left _ _))
  rw [not_le] at hle
  have hy0 : 0 < w491099 := lt_of_le_of_lt (pow_nonneg hμ0 _) hle
  have w220495 : ∀ d ∈ R.support, v (∏ i ∈ d.support, x i ^ d i) ≤ μ ^ w * w491099 ^ (n - 1) := by
    intro d hd
    obtain ⟨hk, w579418⟩ := hRs d hd
    have hwt : ∑ a, d (.inl a) + d (.inr b) * w = n * w := by
      have := w675626 (MvPolynomial.mem_support_iff.mp hd)
      rw [v551194] at this
      rw [← this, Fintype.sum_eq_single b (fun b' hb' => by rw [w579418 b' hb', zero_mul])]
    let ρ : 𝒞.θ ⊕ 𝒞.η → ℝ := Sum.elim (fun _ => μ) (fun b' => v (x (.inr b')))
    refine (w323155 v (ρ := ρ) (fun i => ?_) d).trans ?_
    · cases i with
      | inl a => exact hμ a
      | inr b' => exact le_rfl
    rw [Fintype.prod_sum_type, Fintype.prod_eq_single b (fun b' hb' => by simp [w579418 b' hb'])]
    simp only [ρ, Sum.elim_inl, Sum.elim_inr]
    rw [Finset.prod_pow_eq_pow_sum]
    set k := d (.inr b)
    have hs : ∑ a, d (.inl a) = w * (n - k) := by
      rw [Nat.mul_sub, mul_comm w n, mul_comm w k]
      omega
    obtain ⟨j, hj⟩ : ∃ j, n - k = j + 1 := ⟨n - k - 1, by omega⟩
    rw [hs, pow_mul, hj, pow_succ', mul_assoc]
    gcongr
    calc (μ ^ w) ^ j * w491099 ^ k ≤ w491099 ^ j * w491099 ^ k := by gcongr
      _ = w491099 ^ (n - 1) := by rw [← pow_add]; congr 1; omega
  have h1 := hsum _ (mul_nonneg (pow_nonneg hμ0 _) (pow_nonneg hy0.le _)) w220495
  rw [← hy] at h1
  have h2 : w491099 * w491099 ^ (n - 1) ≤ (κ * μ ^ w) * w491099 ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
    linarith
  have h3 := le_of_mul_le_mul_right h2 (pow_pos hy0 _)
  exact h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hμ0 _))

private lemma w752105 (v : AbsoluteValue K ℝ) {κ c μ : ℝ} (hc : 1 ≤ c) (hμ0 : 0 ≤ μ)
    (x : 𝒞.θ ⊕ 𝒞.η → K) (hμ : ∀ a, v (x (.inl a)) ≤ μ)
    (hy : ∀ b, v (x (.inr b)) ≤ c * μ ^ 𝒞.wt b) (f : 𝒞.Φ)
    (hsum : ∀ β, 0 ≤ β → (∀ d ∈ (𝒞.W f).support, v (∏ i ∈ d.support, x i ^ d i) ≤ β) →
      v (aeval x (𝒞.W f)) ≤ κ * β) :
    v (aeval x (𝒞.W f)) ≤ κ * (c ^ (𝒞.W f).totalDegree * μ ^ 𝒞.k₁) := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  refine hsum _ (by positivity) fun d hd => ?_
  let ρ : 𝒞.θ ⊕ 𝒞.η → ℝ := Sum.elim (fun _ => μ) (fun b => c * μ ^ 𝒞.wt b)
  refine (w323155 v (ρ := ρ) (fun i => ?_) d).trans ?_
  · cases i with
    | inl a => exact hμ a
    | inr b => exact hy b
  have hwt := (𝒞.w945878 f) (MvPolynomial.mem_support_iff.mp hd)
  rw [v551194] at hwt
  have w795580 := le_totalDegree hd
  rw [Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type] at w795580
  rw [Fintype.prod_sum_type]
  simp only [ρ, Sum.elim_inl, Sum.elim_inr, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← pow_mul]
  have e : ∑ b, 𝒞.wt b * d (.inr b) = ∑ b, d (.inr b) * 𝒞.wt b :=
    Finset.sum_congr rfl fun b _ => mul_comm _ _
  rw [e]
  calc μ ^ (∑ a, d (.inl a)) * (c ^ (∑ b, d (.inr b)) * μ ^ (∑ b, d (.inr b) * 𝒞.wt b))
      = c ^ (∑ b, d (.inr b)) * μ ^ 𝒞.k₁ := by rw [← hwt, pow_add]; ring
    _ ≤ c ^ (𝒞.W f).totalDegree * μ ^ 𝒞.k₁ := by
      gcongr
      omega

end Bounds

private lemma w624792 {L L' ι : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] [Finite ι] (t : ι → L) :
    mulHeight (fun a => algebraMap L L' (t a)) = mulHeight t ^ finrank L L' := by
  let e := Finite.equivFin ι
  have h1 : (fun a => algebraMap L L' (t a)) =
      (fun i => algebraMap L L' ((t ∘ e.symm) i)) ∘ e := by
    funext a
    simp
  rw [h1, mulHeight_comp_equiv, w439130.v447140.v804606.w659254, mulHeight_comp_equiv]

private lemma w963622 (𝒞 : Cone) (n : 𝒞.η → ℕ)
    (R : 𝒞.η → MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (hRI : ∀ b, X (.inr b) ^ n b + R b ∈ 𝒞.I)
    (w675626 : ∀ b, (R b).IsWeightedHomogeneous (Sum.elim (fun _ => 1) 𝒞.wt) (n b * 𝒞.wt b))
    (hRs : ∀ b, ∀ d ∈ (R b).support, d (.inr b) < n b ∧ ∀ b', b' ≠ b → d (.inr b') = 0)
    {c B : ℝ} (hc : 1 ≤ c) (hB : 1 ≤ B) (w180920 : ∀ b, w661807 (R b) ≤ c)
    (w173605 : ∀ f, w661807 (𝒞.W f) * c ^ (𝒞.W f).totalDegree ≤ B)
    (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    (t : 𝒞.θ → L) (y : 𝒞.η → L') (hI : ∀ G ∈ 𝒞.I, aeval (𝒞.w071940 t y) G = 0) :
    logHeight (fun f => aeval (𝒞.w071940 t y) (𝒞.W f)) / finrank ℚ L' ≤
      𝒞.k₁ * logHeight t / finrank ℚ L + Real.log B := by
  set x := 𝒞.w071940 t y with hx
  set t' : 𝒞.θ → L' := fun a => algebraMap L L' (t a) with ht'
  set z : 𝒞.Φ → L' := fun f => aeval x (𝒞.W f) with hz
  have hloc : ∀ (v : AbsoluteValue L' ℝ) (κ : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ → ℝ) (c' : ℝ),
      1 ≤ c' → (∀ b, κ (R b) ≤ c') →
      (∀ G β, 0 ≤ β → (∀ d ∈ G.support, v (∏ i ∈ d.support, x i ^ d i) ≤ β) →
        v (aeval x G) ≤ κ G * β) →
      ∀ f, v (z f) ≤ κ (𝒞.W f) * (c' ^ (𝒞.W f).totalDegree * (⨆ a, v (t' a)) ^ 𝒞.k₁) := by
    intro v κ c' hc' w459738 hsum f
    have hμ0 : 0 ≤ ⨆ a, v (t' a) := Real.iSup_nonneg_of_nonnegHomClass v _
    have hμ : ∀ a, v (x (.inl a)) ≤ ⨆ a, v (t' a) := fun a => Finite.le_ciSup (fun a => v (t' a)) a
    have hy : ∀ b, v (x (.inr b)) ≤ c' * (⨆ a, v (t' a)) ^ 𝒞.wt b := fun b =>
      (w680689 𝒞 v x hμ0 hμ b (n b) (R b) (hI _ (hRI b)) (w675626 b) (hRs b) (hsum (R b))).trans
        (mul_le_mul_of_nonneg_right (max_le hc' (w459738 b)) (pow_nonneg hμ0 _))
    exact w752105 𝒞 v hc' hμ0 x hμ hy f (hsum (𝒞.W f))
  have w075085 : ∀ v : AbsoluteValue L' ℝ, ∀ f, v (z f) ≤ B * (⨆ a, v (t' a)) ^ 𝒞.k₁ := by
    intro v f
    have h := hloc v w661807 c hc w180920 (fun G β _ h => w415422 v G x h) f
    have hμ0 : 0 ≤ ⨆ a, v (t' a) := Real.iSup_nonneg_of_nonnegHomClass v _
    calc v (z f) ≤ w661807 (𝒞.W f) * (c ^ (𝒞.W f).totalDegree * (⨆ a, v (t' a)) ^ 𝒞.k₁) := h
      _ = (w661807 (𝒞.W f) * c ^ (𝒞.W f).totalDegree) * (⨆ a, v (t' a)) ^ 𝒞.k₁ := by ring
      _ ≤ B * (⨆ a, v (t' a)) ^ 𝒞.k₁ := by gcongr; exact w173605 f
  have hnon : ∀ v : AbsoluteValue L' ℝ, IsNonarchimedean v → ∀ f,
      v (z f) ≤ (⨆ a, v (t' a)) ^ 𝒞.k₁ := by
    intro v w573381 f
    have h := hloc v (fun _ => 1) 1 le_rfl (fun _ => le_rfl)
      (fun G β hβ h => by rw [one_mul]; exact w156787 w573381 G x hβ h) f
    simpa using h
  have w718289 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have w834145 : (0 : ℝ) < finrank ℚ L' := by exact_mod_cast Module.finrank_pos
  have : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  have hfin : (finrank ℚ L' : ℝ) = finrank ℚ L * finrank L L' := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ L L').symm
  have w837082 : 0 ≤ Real.log B := Real.log_nonneg hB
  by_cases ht : t = 0
  · have h0 : ∀ v : AbsoluteValue L' ℝ, (⨆ a, v (t' a)) ^ 𝒞.k₁ ≤ 1 := by
      intro v
      have : ∀ a, v (t' a) = 0 := fun a => by simp [ht', ht]
      simp only [this, Real.iSup_const_zero]
      exact pow_le_one₀ le_rfl zero_le_one
    have h := w862333 (x := fun _ : Unit => (1 : L'))
      (fun h => one_ne_zero (congr_fun h ())) z 0 hB
      (fun v _ f => by simpa using (w075085 v f).trans (mul_le_of_le_one_right (by linarith) (h0 v)))
      (fun v w573381 f => by
        simpa using (hnon v (AdmissibleAbsValues.isNonarchimedean v w573381) f).trans (h0 v))
    rw [pow_zero, mul_one, totalWeight_eq_finrank] at h
    have w147078 : logHeight z ≤ finrank ℚ L' * Real.log B := by
      rw [logHeight_eq_log_mulHeight, ← Real.log_pow]
      exact Real.log_le_log (mulHeight_pos _) h
    rw [ht, logHeight_zero, mul_zero, zero_div, zero_add, div_le_iff₀ w834145]
    linarith
  · have w758230 : t' ≠ 0 := fun h => ht (funext fun a =>
      (algebraMap L L').injective (by simpa [ht'] using congr_fun h a))
    have h := w862333 w758230 z 𝒞.k₁ hB (fun v _ f => w075085 v f)
      (fun v w573381 f => hnon v (AdmissibleAbsValues.isNonarchimedean v w573381) f)
    rw [totalWeight_eq_finrank, ht', w624792] at h
    have w147078 : logHeight z ≤
        finrank ℚ L' * Real.log B + 𝒞.k₁ * (finrank L L' * logHeight t) := by
      rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight]
      calc _ ≤ Real.log (B ^ finrank ℚ L' * (mulHeight t ^ finrank L L') ^ 𝒞.k₁) :=
            Real.log_le_log (mulHeight_pos _) h
        _ = _ := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
            Real.log_pow]
    rw [div_le_iff₀ w834145]
    have e : (𝒞.k₁ * logHeight t / finrank ℚ L + Real.log B) * finrank ℚ L' =
        finrank ℚ L' * Real.log B + 𝒞.k₁ * (finrank L L' * logHeight t) := by
      rw [hfin]
      field_simp
      ring
    linarith

private def w372506 (N : ℕ) : ℕ :=
  1 + N * (N + 1) ^ (2 * N) * (1 + N * (N * (N + 1) ^ (2 * N))) ^ N

private theorem w252459 : Primrec₂ fun a n : ℕ => a ^ n :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem w240960 : Computable w372506 := by
  have ha : Primrec fun N : ℕ => N * (N + 1) ^ (2 * N) :=
    Primrec.nat_mul.comp Primrec.id (w252459.comp
      (Primrec.nat_add.comp Primrec.id (Primrec.const 1))
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id))
  exact (Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_mul.comp ha
    (w252459.comp (Primrec.nat_add.comp (Primrec.const 1)
      (Primrec.nat_mul.comp Primrec.id ha)) Primrec.id))).to_comp

public theorem w965425 : w177073 := by
  refine ⟨w372506, w240960, ?_⟩
  intro 𝒞 N hN L L' _ _ _ _ _ t y hI
  obtain ⟨-, q, -, -, -, hq, hθ, hη, -, -, -, -, hW, -, -⟩ := hN
  choose R hRI w675626 hRs hRA using fun b => w113283 𝒞 b (q b) (hq b).1 (hq b).2.1
  set a : ℝ := N * (N + 1) ^ (2 * N) with ha
  have w595136 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hN1 : (1 : ℝ) ≤ N + 1 := by linarith
  have ha0 : 0 ≤ a := by positivity
  have w004919 : ∀ b k, w661807 ((q b).coeff k) ≤ a := by
    intro b k
    obtain ⟨w795580, w639332⟩ := (hq b).2.2.2 k
    refine (w202137 _ (M := N) (D := N) w639332
      (fun d hd i => (w663916 hd i).trans w795580)).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN1 (by omega)) w595136
  have w712313 : ∀ f, w661807 (𝒞.W f) ≤ a := by
    intro f
    refine (w202137 _ (M := N) (D := N) (hW f).2
      (fun d hd i => (w663916 hd i).trans (hW f).1)).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN1 (by rw [Fintype.card_sum]; omega)) w595136
  set c : ℝ := 1 + N * a with w215133
  have hc : 1 ≤ c := by linarith [mul_nonneg w595136 ha0]
  have w180920 : ∀ b, w661807 (R b) ≤ c := by
    intro b
    refine (hRA b).trans ?_
    calc ∑ i ∈ Finset.range (q b).natDegree, w661807 ((q b).coeff i)
        ≤ ∑ _i ∈ Finset.range (q b).natDegree, a := Finset.sum_le_sum fun i _ => w004919 b i
      _ = (q b).natDegree * a := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ N * a := by gcongr; exact_mod_cast (hq b).2.2.1
      _ ≤ c := by linarith
  have w969555 : (w372506 N : ℝ) = 1 + a * c ^ N := by
    rw [w215133, ha, w372506]
    push_cast
    ring
  have w133564 : 0 ≤ a * c ^ N := mul_nonneg ha0 (pow_nonneg (zero_le_one.trans hc) N)
  have hB : 1 ≤ (w372506 N : ℝ) := by rw [w969555]; linarith
  have w173605 : ∀ f, w661807 (𝒞.W f) * c ^ (𝒞.W f).totalDegree ≤ w372506 N := by
    intro f
    rw [w969555]
    have := mul_le_mul (w712313 f) (pow_le_pow_right₀ hc (hW f).1)
      (pow_nonneg (zero_le_one.trans hc) _) ha0
    linarith
  have h := w963622 𝒞 (fun b => (q b).natDegree) R hRI w675626 hRs hc hB w180920
    w173605 L L' t y hI
  have w463900 : Real.log (w372506 N) ≤ w372506 N :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  linarith

end w439130.w611278
