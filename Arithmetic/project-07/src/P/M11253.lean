module
public import P.M66912
public import P.M25666
public import P.M73365
public import P.M88599
public import P.M61091
public import P.M94054
public import P.M92674

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

private lemma w670797 (p : ℕ) (γ : SL(2, ℤ)) :
    γ.1.map ((↑) : ℤ → ZMod p) * (γ⁻¹).1.map ((↑) : ℤ → ZMod p) = 1 ∧
      (γ⁻¹).1.map ((↑) : ℤ → ZMod p) * γ.1.map ((↑) : ℤ → ZMod p) = 1 := by
  have key : ∀ A B : Matrix (Fin 2) (Fin 2) ℤ, A * B = 1 →
      A.map ((↑) : ℤ → ZMod p) * B.map ((↑) : ℤ → ZMod p) = 1 := by
    intro A B h
    have := congrArg (Int.castRingHom (ZMod p)).mapMatrix h
    simpa [map_mul, RingHom.mapMatrix_apply] using this
  refine ⟨key _ _ ?_, key _ _ ?_⟩
  · rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  · rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]

private lemma w247144 (w144036 : w341627) (k : Fin 3) (p : ℕ) [Fact p.Prime] (γ : SL(2, ℤ))
    (a : Fin 2 → ZMod p) (τ : ℍ) :
    w709496 k p a (γ • τ) = w709496 k p (((γ⁻¹).1.map ((↑) : ℤ → ZMod p)) *ᵥ a) τ := by
  have h := w144036 k p γ (((γ⁻¹).1.map ((↑) : ℤ → ZMod p)) *ᵥ a) τ
  rwa [Matrix.mulVec_mulVec, (w670797 p γ).1, Matrix.one_mulVec] at h

private def w192242 {p : ℕ} (M M' : Matrix (Fin 2) (Fin 2) (ZMod p)) (h₁ : M' * M = 1)
    (h₂ : M * M' = 1) : Equiv.Perm {v : Fin 2 → ZMod p // v ≠ 0} where
  toFun i := ⟨M *ᵥ i.1, fun h => i.2 (by
    rw [← Matrix.one_mulVec i.1, ← h₁, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero])⟩
  invFun i := ⟨M' *ᵥ i.1, fun h => i.2 (by
    rw [← Matrix.one_mulVec i.1, ← h₂, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero])⟩
  left_inv i := Subtype.ext (by
    change M' *ᵥ (M *ᵥ i.1) = i.1
    rw [Matrix.mulVec_mulVec, h₁, Matrix.one_mulVec])
  right_inv i := Subtype.ext (by
    change M *ᵥ (M' *ᵥ i.1) = i.1
    rw [Matrix.mulVec_mulVec, h₂, Matrix.one_mulVec])

private lemma w973950 {c : ℕ} (hc : c = 0 ∨ c = 1728) : w949631 (w130661 c) = c := by
  rcases hc with rfl | rfl
  · have h : w130661 0 = UpperHalfPlane.ρ := by
      apply UpperHalfPlane.ext
      apply Complex.ext <;> simp [w130661, UpperHalfPlane.ρ]
    rw [h, w002640]
    simp
  · have h : w130661 1728 = UpperHalfPlane.I := by simp [w130661]
    rw [h, w308344]
    norm_num

private lemma w658279 (p : ℕ) (τ : ℍ) : w102959 p 0 τ = 0 := by
  simp [w102959, w030968, PeriodPair.weierstrassP_zero]

private lemma w778250 (p : ℕ) [Fact p.Prime] {z : ℂ}
    (hz : z ∈ w012249 p) : IsIntegral ℚ z := by
  have hζ : IsIntegral ℚ (ZMod.stdAddChar (1 : ZMod p) : ℂ) := by
    refine IsIntegral.of_pow (Fact.out : p.Prime).pos ?_
    have h : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow]
      simp
    rw [h]
    exact isIntegral_one
  have hle : w012249 p ≤ (integralClosure ℚ ℂ).toSubring :=
    Subring.closure_le.2 (Set.singleton_subset_iff.2 hζ)
  exact hle hz

private lemma w234363 {Q : Polynomial ℂ} (hQ : Q.Monic)
    (hc : ∀ n, IsIntegral ℚ (Q.coeff n)) {x : ℂ} (hx : Q.eval x = 0) : IsIntegral ℚ x := by
  have hl : Q ∈ Polynomial.lifts (algebraMap (integralClosure ℚ ℂ) ℂ) :=
    (Polynomial.lifts_iff_coeff_lifts Q).2 fun n => ⟨⟨Q.coeff n, hc n⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hQ
  have h : IsIntegral (integralClosure ℚ ℂ) x :=
    ⟨q, hqm, by rw [Polynomial.eval₂_eq_eval_map, hq, hx]⟩
  exact isIntegral_trans x h

private lemma w811591 (w144036 : w341627) (w445303 : w032589) (w403273 : w356851)
    (p : ℕ) [Fact p.Prime] {τ₀ : ℍ} (hj : IsIntegral ℚ (w949631 τ₀)) (k : Fin 3)
    (v : Fin 2 → ZMod p) : IsIntegral ℚ (w709496 k p v τ₀) := by
  by_cases w573381 : v = 0
  · subst w573381
    have h : w709496 k p 0 τ₀ = 0 := by fin_cases k <;> simp [w709496, w658279]
    rw [h]
    exact isIntegral_zero
  let F : {v : Fin 2 → ZMod p // v ≠ 0} → ℍ → ℂ := fun i τ =>
    w258430 k p * w709496 k p i.1 τ
  have hβ : ∀ i : {v : Fin 2 → ZMod p // v ≠ 0}, ∃ β : ℕ → ℂ,
      (∀ n, β n ∈ w012249 p) ∧ w935909 p p (F i) β := fun i => w445303 k p i.1 i.2
  choose β w393177 w152810 using hβ
  have w063764 : ∀ γ : SL(2, ℤ), ∃ e : Equiv.Perm {v : Fin 2 → ZMod p // v ≠ 0},
      ∀ i (τ : ℍ), F i (γ • τ) = F (e i) τ := by
    intro γ
    obtain ⟨h₁, h₂⟩ := w670797 p γ
    refine ⟨w192242 _ _ h₁ h₂, fun i τ => ?_⟩
    simp only [F, w192242, Equiv.coe_fn_mk]
    rw [w247144 w144036]
  have hsym := w403273 (w012249 p) ⊤ {v : Fin 2 → ZMod p // v ≠ 0} F p p
    (fun i n => ⟨β i n, w393177 i n⟩) (Fact.out : p.Prime).pos w063764 (fun _ _ => Submodule.mem_top)
    (fun i τ => (w152810 i).2 τ)
  set s := Finset.univ.val.map fun i => F i τ₀ with hs
  have hesymm : ∀ m, IsIntegral ℚ (s.esymm m) := by
    intro m
    obtain ⟨P, -, -, hP⟩ := hsym m
    rw [hP τ₀, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    refine Subalgebra.sum_mem (integralClosure ℚ ℂ) fun n _ => ?_
    exact Subalgebra.mul_mem _ (w778250 p (P.coeff n).2)
      (Subalgebra.pow_mem _ hj _)
  have w432456 : IsIntegral ℚ (F ⟨v, w573381⟩ τ₀) := by
    refine w234363 (Q := (s.map fun a => Polynomial.X - Polynomial.C a).prod)
      (Polynomial.monic_multiset_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C a)
      (fun n => ?_) ?_
    · by_cases hn : n ≤ Multiset.card s
      · rw [Multiset.prod_X_sub_C_coeff s hn]
        exact (isIntegral_one.neg.pow _).mul (hesymm _)
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by
          rw [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card]; omega)]
        exact isIntegral_zero
    · refine Polynomial.isRoot_of_mem_roots ?_
      rw [Polynomial.roots_multiset_prod_X_sub_C]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val _)
  have hm : (w258430 k p : ℂ) ≠ 0 := by
    simp [w258430, (Fact.out : p.Prime).ne_zero]
  have h : w709496 k p v τ₀ = ((w258430 k p : ℚ)⁻¹ : ℚ) • F ⟨v, w573381⟩ τ₀ := by
    rw [Rat.smul_def]
    simp only [F]
    push_cast
    field_simp
  rw [h]
  exact w432456.smul _

private lemma w649177 {V : Set ℂ} (hV : V.Finite) {n : ℕ} (hn : 0 < n) :
    {y : ℂ | y ^ n ∈ V}.Finite := by
  refine (hV.biUnion fun z _ => (Polynomial.nthRoots n z).toFinset.finite_toSet).subset ?_
  intro y hy
  simp only [Set.mem_iUnion, Finset.mem_coe, Multiset.mem_toFinset]
  exact ⟨y ^ n, hy, (Polynomial.mem_nthRoots hn).2 rfl⟩

private lemma w337117 {τ : ℍ} {c : ℕ} (hc : c = 0 ∨ c = 1728) (w513829 : w383786 τ = c)
    (p : ℕ) (a b : Fin 2 → ZMod p) :
    w579167 p a b τ = 0 ∨
      (∃ y₁ y₂ : ℂ, y₁ ^ 2 = w709496 1 p a τ ∧ y₂ ^ 2 = w709496 1 p b τ ∧
        w579167 p a b τ = (y₁ - y₂) ^ 12 * (1 / 1728 ^ 4)) ∨
      (∃ y₁ y₂ : ℂ, y₁ ^ 3 = w709496 2 p a τ ∧ y₂ ^ 3 = w709496 2 p b τ ∧
        w579167 p a b τ = (y₁ - y₂) ^ 12 * (1 / 1728 ^ 2)) := by
  have w963605 : w062041 τ = (w235363 τ ^ 3 - w325411 τ ^ 2) / 1728 := rfl
  have hR : w579167 p a b τ = (w102959 p a τ - w102959 p b τ) ^ 12 / w062041 τ ^ 2 := rfl
  have h1 : w709496 1 p a τ = w235363 τ ^ 2 * w102959 p a τ ^ 2 / w062041 τ := rfl
  have w860464 : w709496 1 p b τ = w235363 τ ^ 2 * w102959 p b τ ^ 2 / w062041 τ := rfl
  have h2 : w709496 2 p a τ = w325411 τ * w102959 p a τ ^ 3 / w062041 τ := rfl
  have h2' : w709496 2 p b τ = w325411 τ * w102959 p b τ ^ 3 / w062041 τ := rfl
  have hJ' : w235363 τ ^ 3 / w062041 τ = c := w513829
  generalize w062041 τ = D at w963605 hR h1 w860464 h2 h2' hJ'
  generalize w235363 τ = C₄ at w963605 h1 w860464 hJ'
  generalize w325411 τ = C₆ at w963605 h2 h2'
  generalize w102959 p a τ = xa at hR h1 h2
  generalize w102959 p b τ = w698452 at hR w860464 h2'
  rw [hR, h1, w860464, h2, h2']
  by_cases hD : D = 0
  · left
    simp [hD]
  rcases hc with rfl | rfl
  · have w538917 : C₄ = 0 := by simpa [hD] using hJ'
    have w664067 : C₆ ^ 2 = -1728 * D := by
      rw [w963605, w538917]
      ring
    have w421745 : C₆ ≠ 0 := by
      rintro rfl
      apply hD
      linear_combination w664067 / 1728
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (D / C₆) (by norm_num : 0 < 3)
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [zero_pow (by norm_num), eq_comm, div_eq_zero_iff] at hs
      exact hs.elim hD w421745
    right; right
    refine ⟨xa / s, w698452 / s, ?_, ?_, ?_⟩
    · rw [div_pow, hs]
      field_simp
    · rw [div_pow, hs]
      field_simp
    · rw [← sub_div, div_pow,    show s ^ 12 = (s ^ 3) ^ 4 by ring, hs]
      field_simp
      rw [show C₆ ^ 4 = (C₆ ^    2) ^ 2 by ring, w664067]
      ring
  · have h3 : C₄ ^ 3 = 1728 * D := by
      field_simp at hJ'
      push_cast at hJ'
      linear_combination hJ'
    have w664067 : C₆ = 0 := by
      have h : C₆ ^ 2 = 0 := by
        linear_combination 1728 * w963605 + h3
      exact pow_eq_zero_iff (by norm_num) |>.1 h
    have w538917 : C₄ ≠ 0 := by
      rintro rfl
      apply hD
      linear_combination -h3 / 1728
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (D / C₄ ^ 2) (by norm_num : 0 < 2)
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [zero_pow (by norm_num), eq_comm, div_eq_zero_iff] at hs
      exact hs.elim hD fun h => w538917 (pow_eq_zero_iff (by norm_num) |>.1 h)
    right; left
    refine ⟨xa / s, w698452 / s, ?_, ?_, ?_⟩
    · rw [div_pow, hs]
      field_simp
    · rw [div_pow, hs]
      field_simp
    · rw [← sub_div, div_pow, show s ^ 12 = (s ^ 2) ^ 6 by ring, hs]
      field_simp
      rw [show C₄ ^ 12 = (C₄ ^ 3) ^ 4 by ring, h3]
      ring

theorem w084695 (w144036 : w341627) (w445303 : w032589) (w328628 : w786731)
    (w350212 : w039463) (w403273 : w356851) (w513829 : w207341) (p : ℕ) [Fact p.Prime] {c : ℕ}
    (hc : c = 0 ∨ c = 1728) :
    ∃ S : Set ℂ, S.Finite ∧ (∀ s ∈ S, IsAlgebraic ℚ s) ∧ ∀ (γ : SL(2, ℤ)) (k : Fin 3)
      (a b : Fin 2 → ZMod p), w709496 k p a (γ • w130661 c) ∈ S ∧
        w579167 p a b (γ • w130661 c) ∈ S := by
  have hj : w949631 (w130661 c) = c := w973950 hc
  have w187398 : IsIntegral ℚ (w949631 (w130661 c)) := by
    rw [hj, ← map_natCast (algebraMap ℚ ℂ)]
    exact isIntegral_algebraMap
  have hint : ∀ k v, IsIntegral ℚ (w709496 k p v (w130661 c)) :=
    w811591 w144036 w445303 w403273 p w187398
  set V : Set ℂ := Set.range fun q : Fin 3 × (Fin 2 → ZMod p) =>
    w709496 q.1 p q.2 (w130661 c) with hV
  have w072954 : V.Finite := Set.finite_range _
  have w021286 : ∀ z ∈ V, IsIntegral ℚ z := by
    rintro _ ⟨q, rfl⟩
    exact hint q.1 q.2
  have w264864 : ∀ (γ : SL(2, ℤ)) k a, w709496 k p a (γ • w130661 c) ∈ V := fun γ k a =>
    ⟨(k, ((γ⁻¹).1.map ((↑) : ℤ → ZMod p)) *ᵥ a), (w247144 w144036 k p γ a _).symm⟩
  let D : ℕ → ℂ → Set ℂ := fun n r => (fun y : ℂ × ℂ => (y.1 - y.2) ^ 12 * r) ''
    ({y : ℂ | y ^ n ∈ V} ×ˢ {y : ℂ | y ^ n ∈ V})
  have hDf : ∀ n r, 0 < n → (D n r).Finite := fun n r hn =>
    ((w649177 w072954 hn).prod (w649177 w072954 hn)).image _
  have w793388 : ∀ n r, 0 < n → IsIntegral ℚ r → ∀ z ∈ D n r, IsIntegral ℚ z := by
    rintro n r hn hr _ ⟨y, ⟨hy₁, hy₂⟩, rfl⟩
    exact ((((w021286 _ hy₁).of_pow hn).sub ((w021286 _ hy₂).of_pow hn)).pow 12).mul hr
  have hr : ∀ m : ℕ, IsIntegral ℚ (1 / 1728 ^ m : ℂ) := fun m => by
    have h := isIntegral_algebraMap (R := ℚ) (A := ℂ) (x := 1 / 1728 ^ m)
    simpa using h
  refine ⟨V ∪ D 2 (1 / 1728 ^ 4) ∪ D 3 (1 / 1728 ^ 2) ∪ {0}, ?_, ?_, ?_⟩
  · exact ((w072954.union (hDf 2 _ (by norm_num))).union (hDf 3 _ (by norm_num))).union
      (Set.finite_singleton 0)
  · rintro s (((hs | hs) | hs) | hs)
    · exact (w021286 s hs).isAlgebraic
    · exact (w793388 2 _ (by norm_num) (hr 4) s hs).isAlgebraic
    · exact (w793388 3 _ (by norm_num) (hr 2) s hs).isAlgebraic
    · rw [Set.mem_singleton_iff.1 hs]
      exact isAlgebraic_zero
  · intro γ k a b
    refine ⟨Or.inl (Or.inl (Or.inl (w264864 γ k a))), ?_⟩
    have w735763 : w383786 (γ • w130661 c) = c := by rw [w513829, w340991, hj]
    rcases w337117 hc w735763 p a b with h | ⟨y₁, y₂, h₁, h₂, h⟩ | ⟨y₁, y₂, h₁, h₂, h⟩
    · exact Or.inr h
    · refine Or.inl (Or.inl (Or.inr ⟨(y₁, y₂), ⟨?_, ?_⟩, h.symm⟩))
      · change y₁ ^ 2 ∈ V
        rw [h₁]
        exact w264864 γ 1 a
      · change y₂ ^ 2 ∈ V
        rw [h₂]
        exact w264864 γ 1 b
    · refine Or.inl (Or.inr ⟨(y₁, y₂), ⟨?_, ?_⟩, h.symm⟩)
      · change y₁ ^ 3 ∈ V
        rw [h₁]
        exact w264864 γ 2 a
      · change y₂ ^ 3 ∈ V
        rw [h₂]
        exact w264864 γ 2 b

theorem w763244 {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ)
    (w : HeightOneSpectrum (𝓞 L)) (S : Set ℂ) (hS : S.Finite) (w873088 : ∀ s ∈ S, IsAlgebraic ℚ s) :
    ∃ (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K) (v' : Valuation K ℝ≥0), S ⊆ K ∧
      w026095 ι w K hK v' := by
  set E : IntermediateField ℚ ℂ := ι.toRatAlgHom.fieldRange ⊔ IntermediateField.adjoin ℚ S with hE
  have : Finite S := hS.to_subtype
  have : FiniteDimensional ℚ ι.toRatAlgHom.fieldRange :=
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField ι.toRatAlgHom).toLinearEquiv
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) :=
    IntermediateField.finiteDimensional_adjoin fun s hs => (w873088 s hs).isIntegral
  have : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_sup _ _
  have : NumberField E := ⟨⟩
  have w153145 : ∀ x : L, ι x ∈ E := fun x => le_sup_left (a := ι.toRatAlgHom.fieldRange) ⟨x, rfl⟩
  let _ : Algebra L E := (ι.codRestrict E w153145).toAlgebra
  have := w.isMaximal
  obtain ⟨Q, w544475, hQl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) w.asIdeal
  let W : HeightOneSpectrum (𝓞 E) := ⟨Q, w544475.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q⟩
  have w820497 : w262961 W w := hQl.over.symm
  have he : 0 < w191320 (F := L) W := W.asIdeal.ramificationIdx_pos (𝓞 L)
  set e := w191320 (F := L) W with w878028
  set c : ℝ≥0 := 2 ^ ((e : ℝ)⁻¹) with hc
  have hc1 : 1 < c := NNReal.one_lt_rpow (by norm_num) (by positivity)
  have hc0 : c ≠ 0 := (zero_lt_one.trans hc1).ne'
  let w694725 : Valuation E ℝ≥0 := (W.valuation E).map (WithZeroMulInt.toNNReal hc0)
    (WithZeroMulInt.toNNReal_strictMono hc1).monotone
  let g : E.toSubfield →+* E := RingHom.id E
  refine ⟨E.toSubfield, w153145, w694725.comap g, fun s hs => le_sup_right (a := ι.toRatAlgHom.fieldRange)
    (IntermediateField.subset_adjoin ℚ S hs), ?_⟩
  intro x hx
  have hy : W.valuation E (algebraMap L E x) ≠ 0 := by simp [hx]
  change WithZeroMulInt.toNNReal hc0 (W.valuation E (algebraMap L E x)) = _
  rw [WithZeroMulInt.toNNReal_neg_apply hc0 hy]
  have w463900 : (WithZero.unzero hy).toAdd = WithZero.log (W.valuation E (algebraMap L E x)) := by
    conv_rhs => rw [← WithZero.coe_unzero hy]
    rfl
  have w472461 : WithZero.log (W.valuation E (algebraMap L E x)) = -w698702 W (algebraMap L E x) := by
    simp [w698702]
  rw [w463900, w472461, w835629 w820497 x, hc, ← NNReal.rpow_intCast, ← NNReal.rpow_mul,
    ← NNReal.rpow_intCast]
  congr 1
  have he0 : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
  push_cast
  field_simp
  rfl

end w387988
