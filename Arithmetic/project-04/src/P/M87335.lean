module
public import P.M76378
public import P.M02163
public import P.M08320
public import P.M45301
public import P.M88575
public import P.M29285
public import P.M07173
public import P.M29589
public import P.M76744
public import P.M46442

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups NNReal

open Classical in
theorem w230717 (hT : w434199) {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L] (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime]
    (hp : 1000 ≤ p) (W : Fin 2 → WeierstrassCurve K) (hΔ : ∀ i, (W i).Δ ≠ 0)
    (e : ∀ i, (Fin 2 → ZMod p) →+ ((W i).baseChange L).toAffine.Point)
    (he : ∀ i, Function.Injective (e i) ∧ ∀ T, p • T = 0 → T ∈ (e i).range) (τ : Fin 2 → ℍ)
    (hτ : ∀ i, ∃ Λ : PeriodPair, w266749 ((W i).map (ι.comp (algebraMap K L))) Λ ∧
      (τ i : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e i v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L (W i).b₂) / 12)
    {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → w012249 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → w012249 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : w076961 t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ρ : L)
    (hρ : ι ρ = R ψ (τ 0) (τ 1)) (l : ℕ) (hl : l.Prime) (w356582 : 5 ≤ l) (w159769 : l ≠ p)
    {M : Type} [Field M] [NumberField M] [Algebra L M] (ιM : M →+* ℂ)
    (w976501 : ιM.comp (algebraMap L M) = ι)
    (hζ : ∃ z : M, ιM z = w996617 p)
    (w672386 : ∀ (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = l → w891620 A τ₀ τ₀ →
      (∃ x : M, ιM x = w949631 τ₀) ∧ ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 →
        ∃ x : M, ιM x = w258430 k p * w709496 k p v τ₀)
    (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal)
    (s g : Fin 2) (hsg : s ≠ g) (hjs : w420111 (W s) = 0 ∨ w420111 (W s) = 1728)
    (τ₀ : Fin 2 → ℍ) (w925897 : τ₀ s = τ s) (A₀ : Matrix (Fin 2) (Fin 2) ℤ) (hA₀ : A₀.det = l)
    (w352057 : w891620 A₀ (τ₀ g) (τ₀ g)) (j₀ : M) (w095346 : ιM j₀ = w949631 (τ₀ g))
    (w159470 : ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 → ∃ x : M,
      ιM x = w258430 k p * w709496 k p v (τ₀ g) ∧
      w'.valuation M (algebraMap L M (w520342 k p (W g) (e g v)) - x) < 1)
    (X₀ : Matrix (Fin 2) (Fin 2) ℤ) (w640087 : w891620 X₀ (τ₀ 0) (τ₀ 1)) (K₀ : ℕ)
    (w619434 : ∀ k : ℕ, 1 ≤ k → k ≤ K₀ → w109447 ψ ((k : ℤ) • X₀))
    (w259817 : w'.valuation M j₀ = 1 ∧ w'.valuation M (j₀ - 1728) = 1) :
    ∃ (Q : Polynomial (Polynomial M)) (w801325 : M), Q.Monic ∧
      (∀ i k, w'.valuation M ((Q.coeff i).coeff k) ≤ 1) ∧ w'.valuation M w801325 = 1 ∧
      (Q.map (Polynomial.evalRingHom (algebraMap L M (algebraMap K L (w420111 (W g)))))).eval
        (algebraMap L M ρ * w801325) = 0 ∧
      ∀ i, ∃ C δ : ℝ, 0 < δ ∧ ∀ (z : ℍ) (ε : ℝ), ε < δ → dist z (τ₀ g) ≤ ε →
        ‖((Q.coeff i).map ιM).eval (w949631 z)‖ ≤ C * ε ^ ((Q.natDegree - i) * (N * K₀)) := by
  classical
  have w122007 : 7 ≤ p := by omega
  have w258551 := w320134 (Fact.out : p.Prime) hl w356582 w159769 q hq w hw w' hw'
  obtain ⟨⟨w805999, hprim⟩, A, w536121, w540726, w915905⟩ := w935117 ιM w' p hζ
  obtain ⟨H, w602104, hH⟩ := w645247 ψ w640087 K₀ w619434
  set μ₀ := N * K₀ with hμ₀
  set red : SL(2, ℤ) →* SL(2, ZMod p) :=
    Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) with w339673
  have w418967 : ∀ γ : SL(2, ℤ),
      ((red γ : SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) = γ.1.map ((↑) : ℤ → ZMod p) :=
    fun γ => rfl
  have w495259 : ∀ (h : SL(2, ZMod p)) (v : Fin 2 → ZMod p), v ≠ 0 → h.1.mulVec v ≠ 0 := by
    intro h v w573381 e
    apply w573381
    rw [← Matrix.one_mulVec v, ← Matrix.SpecialLinearGroup.coe_one, ← inv_mul_cancel h,
      Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, e, Matrix.mulVec_zero]
  have hgs : ∀ i : Fin 2, i ≠ s → i = g := by
    intro i hi
    have h1 : i.val ≠ s.val := fun e => hi (Fin.ext e)
    have h2 : s.val ≠ g.val := fun e => hsg (Fin.ext e)
    have := i.isLt
    have := s.isLt
    have := g.isLt
    exact Fin.ext (by omega)
  have w706711 : ∀ i, w949631 (τ i) = ιM (algebraMap L M (algebraMap K L (w420111 (W i)))) := by
    intro i
    obtain ⟨Λ, hΛ, w455007, -⟩ := hτ i
    rw [w432647 hT.w383786 _
      (by rw [WeierstrassCurve.map_Δ]; exact (map_ne_zero _).2 (hΔ i)) Λ hΛ (τ i) w455007,
      ← RingHom.comp_apply ιM, w976501, w420111, w420111, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ,
      map_div₀, map_pow]
    simp [map_div₀, map_pow]
  obtain ⟨c, hc, hjc⟩ : ∃ c : ℕ, (c = 0 ∨ c = 1728) ∧ w420111 (W s) = c := by
    rcases hjs with h | h
    · exact ⟨0, Or.inl rfl, by simpa using h⟩
    · exact ⟨1728, Or.inr rfl, by rw [h]; norm_num⟩
  have w655721 : w949631 (τ s) = c := by rw [w706711, hjc, map_natCast, map_natCast, map_natCast]
  obtain ⟨g₀, hg₀⟩ := w005958 hT.w084097 hc w655721
  set k' := w944130 c with hk'
  set w496833 : Finset SL(2, ZMod p) :=
    Finset.univ.filter fun h => ∀ U : SL(2, ℤ), U • τ s = τ s → red U ≠ h with w961691
  have w613251 : ∀ h ∈ w496833, ∃ a : Fin 2 → ZMod p, a ≠ 0 ∧ ∀ U : SL(2, ℤ), U • τ s = τ s →
      (h⁻¹).1.mulVec a ≠ (U.1.map ((↑) : ℤ → ZMod p)).mulVec a := by
    intro h hh
    rw [w961691, Finset.mem_filter] at hh
    rw [hg₀]
    exact w221198 w122007 c g₀ h fun U hU e =>
      hh.2 U (by rw [hg₀]; exact hU) (Subtype.ext e)
  set w421579 : Finset SL(2, ZMod p) := Finset.univ.filter fun h => h ≠ 1 ∧ h ≠ -1 with w935674
  have w586231 : ∀ h ∈ w421579, ∃ a : Fin 2 → ZMod p, a ≠ 0 ∧ (h⁻¹).1.mulVec a ≠ a ∧
      (h⁻¹).1.mulVec a ≠ -a := by
    intro h hh
    rw [w935674, Finset.mem_filter] at hh
    refine w340766 h⁻¹ (inv_ne_one.2 hh.2.1) fun e => hh.2.2 ?_
    rw [← inv_inv h, e]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  choose! as w994966 using w613251
  choose! w412269 w535100 using w586231
  obtain ⟨w618929, w846441⟩ : ∃ w264715 : (Fin 2 → ZMod p) → M, ∀ v, v ≠ 0 →
      ιM (w264715 v) = w258430 0 p * w709496 0 p v (τ₀ g) := by
    choose! f hf using (w672386 (τ₀ g) A₀ hA₀ w352057).2 0
    exact ⟨f, hf⟩
  set w555031 : (Fin 2 → ZMod p) → M := fun v => algebraMap L M (w520342 k' p (W s) (e s v)) with w874933
  have w301954 : ∀ v, v ≠ 0 → ιM (w555031 v) = w258430 k' p * w709496 k' p v (τ s) := by
    intro v w573381
    change (ιM.comp (algebraMap L M)) _ = _
    rw [w976501]
    exact w476850 ι p (W s) (e s) (he s) (τ s) (hτ s) (hΔ s) k' v w573381
  set w219224 : Fin 2 → Fin 3 := fun i => if i = s then k' else 0 with w058584
  set w744042 : Fin 2 → Finset SL(2, ZMod p) := fun i => if i = s then w496833 else w421579 with w962639
  set w141433 : Fin 2 → SL(2, ZMod p) → Fin 2 → ZMod p := fun i => if i = s then as else w412269 with w824370
  set w335936 : Fin 2 → SL(2, ZMod p) → M := fun i h =>
    if i = s then w555031 ((h⁻¹).1.mulVec (as h)) else w618929 ((h⁻¹).1.mulVec (w412269 h)) with hcM
  have w124573 : ∀ i, ∀ h ∈ w744042 i, w141433 i h ≠ 0 ∧ (h⁻¹).1.mulVec (w141433 i h) ≠ 0 ∧
      ιM (w335936 i h) = w258430 (w219224 i) p * w709496 (w219224 i) p ((h⁻¹).1.mulVec (w141433 i h)) (τ₀ i) ∧
      w'.valuation M (w335936 i h) ≤ 1 := by
    intro i h hh
    by_cases hi : i = s
    · rw [hi] at hh ⊢
      simp only [w962639, w824370, hcM, w058584, ite_true] at hh ⊢
      have ha0 := (w994966 h hh).1
      have w055743 := w495259 h⁻¹ _ ha0
      have hC : IsIntegral ℤ (ιM.toIntAlgHom (w555031 ((h⁻¹).1.mulVec (as h)))) := by
        rw [RingHom.toIntAlgHom_apply, w301954 _ w055743]
        refine w108503 hT k' p ?_ w055743
        rw [w655721]
        simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (c : ℤ))
      refine ⟨ha0, w055743, by rw [w301954 _ w055743, w925897], ?_⟩
      exact w'.valuation_le_one (K := M) (⟨_, (isIntegral_algHom_iff _ ιM.injective).1 hC⟩ : 𝓞 M)
    · rw [hgs i hi] at hh ⊢
      simp only [w962639, w824370, hcM, w058584, hsg.symm, ite_false] at hh ⊢
      have ha0 := (w535100 h hh).1
      have w055743 := w495259 h⁻¹ _ ha0
      exact ⟨ha0, w055743, w846441 _ w055743, w499350 hT ιM p w' hl (τ₀ g) A₀ hA₀ w352057 0
        _ w055743 _ (w846441 _ w055743)⟩
  have w588374 : ∀ i (γ : SL(2, ℤ)), (∀ δ : SL(2, ℤ), δ.1.map ((↑) : ℤ → ZMod p) = 1 →
      δ • τ₀ i ≠ γ • τ₀ i) → red γ ∈ w744042 i := by
    intro i γ hγ
    by_cases hi : i = s
    · rw [hi, w925897] at hγ
      rw [hi]
      simp only [w962639, ite_true]
      rw [w961691, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun U hU w378539 => hγ (γ * U⁻¹) ?_ ?_⟩
      · rw [← w418967, map_mul, map_inv, w378539, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
      · rw [mul_smul, inv_smul_eq_iff.2 hU.symm]
    · rw [hgs i hi] at hγ ⊢
      simp only [w962639, hsg.symm, ite_false]
      rw [w935674, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun e => hγ γ ?_ rfl, fun e => hγ (-γ) ?_ (ModularGroup.SL_neg_smul _ _)⟩
      · rw [← w418967, e]
        rfl
      · rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.map_neg _ (fun a => Int.cast_neg a), ← w418967,
          e, Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one, neg_neg]
  set T : Fin 2 → ℍ → ℂ := fun i z => ∏ h ∈ w744042 i,
    ((w258430 (w219224 i) p : ℂ) * w709496 (w219224 i) p (w141433 i h) z - ιM (w335936 i h)) ^ μ₀ with hT'
  have w378092 : ∀ i (γ : SL(2, ℤ)), γ.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ z, T i (γ • z) = T i z := by
    intro i γ hγ z
    have h1 : (γ⁻¹).1.map ((↑) : ℤ → ZMod p) = 1 := by
      rw [← w418967, map_inv, show red γ = 1 from Subtype.ext hγ, inv_one,
        Matrix.SpecialLinearGroup.coe_one]
    have e := w239935 hT.w958072 (w219224 i) p (w744042 i) (w141433 i) (fun h => ιM (w335936 i h)) μ₀ γ z
    simp only [h1, Matrix.one_mulVec] at e
    exact e
  have w354342 : ∀ i (γ : SL(2, ℤ)), ∃ (B : ℕ) (φ : ℕ → ℂ), w899367 p B (fun z => T i (γ • z)) φ ∧
      ∀ k, ∃ h : φ k ∈ ιM.fieldRange, w813870 ιM w' ⟨φ k, h⟩ ≤ 1 := by
    intro i γ
    obtain ⟨B, φ, hφ, hE⟩ := w466417 hT.w596854 (w219224 i) A w536121
      (w744042 i) (fun h => (red γ⁻¹).1.mulVec (w141433 i h)) (fun h hh => w495259 _ _ (w124573 i h hh).1)
      (fun h => ιM (w335936 i h)) (fun h hh => w540726 _ (w124573 i h hh).2.2.2) μ₀
    refine ⟨B, φ, ?_, fun k => w915905 _ (hφ k)⟩
    convert hE using 2 with z
    exact w239935 hT.w958072 (w219224 i) p (w744042 i) (w141433 i) (fun h => ιM (w335936 i h)) μ₀ γ z
  have w740289 : ∀ i (γ : SL(2, ℤ)), (∀ δ : SL(2, ℤ), δ.1.map ((↑) : ℤ → ZMod p) = 1 →
      δ • τ₀ i ≠ γ • τ₀ i) → ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ (z : ℍ) (ε : ℝ), ε < r₀ →
        dist z (γ • τ₀ i) ≤ ε → ‖T i z‖ ≤ C * ε ^ (N * H.card) := by
    intro i γ hγ
    have hh := w588374 i γ hγ
    obtain ⟨-, -, w144612, -⟩ := w124573 i _ hh
    have w451795 := hT.w958072 (w219224 i) p γ (((red γ)⁻¹).1.mulVec (w141433 i (red γ))) (τ₀ i)
    rw [← w418967, Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec] at w451795
    rw [w602104]
    exact w258278 hT.w596854 (w219224 i) (w744042 i) (w141433 i)
      (fun h hh' => (w124573 i h hh').1) (fun h => ιM (w335936 i h)) μ₀ hh (γ • τ₀ i) (by rw [w144612, w451795])
  obtain ⟨Q₂, w544475, w153896, w908116, w513898⟩ := w932858 hT.w157794 hprim hR ψ hψ
    ιM.fieldRange ιM.mem_fieldRange_self (w813870 ιM w') (w148003 ιM w') H hH
    (w378092 0) (w378092 1) (w354342 0) (w354342 1) (w740289 0) (w740289 1)
  set tt : Fin 2 → M := fun i => ∏ h ∈ w744042 i,
    (algebraMap L M (w520342 (w219224 i) p (W i) (e i (w141433 i h))) - w335936 i h) ^ μ₀ with w654578
  have w062821 : ∀ i, ιM (tt i) = T i (τ i) := by
    intro i
    simp only [w654578, hT', map_prod, map_pow, map_sub]
    refine Finset.prod_congr rfl fun h hh => ?_
    rw [← RingHom.comp_apply ιM, w976501,
      w476850 ι p (W i) (e i) (he i) (τ i) (hτ i) (hΔ i) (w219224 i) (w141433 i h) (w124573 i h hh).1]
  have htu : ∀ i, w'.valuation M (tt i) = 1 := by
    intro i
    simp only [w654578, map_prod, map_pow]
    refine Finset.prod_eq_one fun h hh => ?_
    by_cases hi : i = s
    · rw [hi] at hh ⊢
      simp only [w962639, w824370, hcM, w058584, ite_true] at hh ⊢
      obtain ⟨ha0, hab⟩ := w994966 h hh
      rw [w984049 hT ιM p w122007 w' w258551 c g₀ w555031
        (fun v w573381 => by rw [w301954 v w573381, hg₀]) (as h) _ ha0 (w495259 h⁻¹ _ ha0)
        (fun U hU e => hab U (by rw [hg₀]; exact hU) e), one_pow]
    · rw [hgs i hi] at hh ⊢
      simp only [w962639, w824370, hcM, w058584, hsg.symm, ite_false] at hh ⊢
      obtain ⟨ha0, w713276, hne'⟩ := w535100 h hh
      obtain ⟨x, hx, hxv⟩ := w159470 0 (w412269 h) ha0
      have hxe : x = w618929 (w412269 h) := ιM.injective (by rw [hx, w846441 _ ha0])
      have hsep := w214912 hT ιM p w122007 w' w258551 (τ₀ g) j₀ w095346 w259817.1 w259817.2 w618929 w846441
        (w412269 h) _ ha0 (w495259 h⁻¹ _ ha0) (Ne.symm w713276) (fun e => hne' (neg_eq_iff_eq_neg.2 e).symm)
      rw [hxe] at hxv
      have hd : algebraMap L M (w520342 0 p (W g) (e g (w412269 h))) - w618929 ((h⁻¹).1.mulVec (w412269 h)) =
          (w618929 (w412269 h) - w618929 ((h⁻¹).1.mulVec (w412269 h))) -
            (w618929 (w412269 h) - algebraMap L M (w520342 0 p (W g) (e g (w412269 h)))) := by
        ring
      rw [hd, Valuation.map_sub_eq_of_lt_left _ (by rw [hsep, Valuation.map_sub_swap]; exact hxv),
        hsep, one_pow]
  set w316332 := ιM.rangeRestrictFieldEquiv with heR
  have w911952 : ∀ k : ιM.fieldRange, ιM (w316332.symm k) = k := fun k =>
    congrArg Subtype.val (w316332.apply_symm_apply k)
  set w541482 : M := algebraMap L M (algebraMap K L (w420111 (W s))) with w601912
  have w664236 : w'.valuation M w541482 ≤ 1 := by
    have h := w'.valuation_le_one (K := M) (c : 𝓞 M)
    rw [w601912, hjc, map_natCast, map_natCast]
    simpa using h
  set X' : Fin 2 → Polynomial M := fun i => if i = s then Polynomial.C w541482 else Polynomial.X with hX'
  set σ' : MvPolynomial (Fin 2) ιM.fieldRange →+* Polynomial M :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp (w316332.symm : ιM.fieldRange →+* M)) X' with hσ'
  have w795580 : (Q₂.map σ').natDegree = Q₂.natDegree := w544475.natDegree_map σ'
  refine ⟨Q₂.map σ', tt 0 * tt 1, w544475.map σ', fun i k => ?_,
    by rw [map_mul, htu 0, htu 1, one_mul], ?_, fun i => ?_⟩
  ·
    set O := (w'.valuation M).integer
    have w880492 : ∀ j, X' j ∈ Polynomial.lifts O.subtype := by
      intro j
      by_cases hj : j = s
      · simp only [hX', hj, ite_true]
        exact Polynomial.C_mem_lifts O.subtype ⟨w541482, w664236⟩
      · simp only [hX', hj, ite_false]
        exact Polynomial.X_mem_lifts O.subtype
    have hmem : σ' (Q₂.coeff i) ∈ Polynomial.lifts O.subtype := by
      rw [(Q₂.coeff i).as_sum, map_sum]
      refine Subsemiring.sum_mem _ fun e _ => ?_
      rw [hσ', MvPolynomial.eval₂Hom_monomial]
      refine Subsemiring.mul_mem _ ?_ (Subsemiring.prod_mem _ fun j _ => Subsemiring.pow_mem _ (w880492 j) _)
      have w573381 : w'.valuation M (w316332.symm ((Q₂.coeff i).coeff e)) ≤ 1 :=
        (WithZeroMulInt.toNNReal_le_one_iff one_lt_two).1 (w153896 i e)
      exact Polynomial.C_mem_lifts O.subtype ⟨_, w573381⟩
    obtain ⟨y, hy⟩ := (Polynomial.lifts_iff_coeff_lifts _).1 hmem k
    rw [Polynomial.coeff_map, ← hy]
    exact y.2
  ·
    have h₁ : ∀ i, w949631 (τ i) ∈ ιM.fieldRange := fun i => by
      rw [w706711 i]
      exact ιM.mem_fieldRange_self _
    have hy : R ψ (τ 0) (τ 1) * T 0 (τ 0) * T 1 (τ 1) ∈ ιM.fieldRange := by
      rw [← w062821 0, ← w062821 1, ← hρ, ← w976501, RingHom.comp_apply, ← map_mul, ← map_mul]
      exact ιM.mem_fieldRange_self _
    have hyv : algebraMap L M ρ * (tt 0 * tt 1) = (w316332.symm : ιM.fieldRange →+* M) ⟨_, hy⟩ := by
      apply ιM.injective
      rw [RingEquiv.coe_toRingHom, w911952]
      change _ = R ψ (τ 0) (τ 1) * T 0 (τ 0) * T 1 (τ 1)
      rw [map_mul, map_mul, w062821 0, w062821 1, ← RingHom.comp_apply ιM, w976501, hρ, mul_assoc]
    set Φ : MvPolynomial (Fin 2) ιM.fieldRange →+* M := MvPolynomial.eval₂Hom
      (w316332.symm : ιM.fieldRange →+* M) fun i => algebraMap L M (algebraMap K L (w420111 (W i))) with hΦ
    have w133111 : (Polynomial.evalRingHom (algebraMap L M (algebraMap K L (w420111 (W g))))).comp σ' = Φ := by
      refine MvPolynomial.ringHom_ext (fun a => by simp [hσ', hΦ]) fun j => ?_
      by_cases hj : j = s
      · rw [hj]
        simp [hσ', hΦ, hX', w601912]
      · rw [hgs j hj]
        simp [hσ', hΦ, hX', hsg.symm]
    have w533180 : (w316332.symm : ιM.fieldRange →+* M).comp (MvPolynomial.eval ![⟨_, h₁ 0⟩, ⟨_, h₁ 1⟩]) = Φ := by
      refine MvPolynomial.ringHom_ext (fun a => by simp [hΦ]) fun j => ?_
      apply ιM.injective
      fin_cases j <;> simp [hΦ, w911952, w706711]
    rw [Polynomial.map_map, w133111, ← w533180, ← Polynomial.map_map, Polynomial.eval_map, hyv,
      Polynomial.eval₂_at_apply, w513898 (τ 0) (τ 1) (h₁ 0) (h₁ 1) hy, map_zero]
  ·
    obtain ⟨C, r₀, hr₀, w700477⟩ := w908116 i
    refine ⟨C, r₀, hr₀, fun z ε hε hz => ?_⟩
    have hε0 : 0 ≤ ε := dist_nonneg.trans hz
    set w476996 : Fin 2 → ℍ := fun j => if j = s then τ₀ s else z with w808970
    have hd : ∀ j, dist (w476996 j) (τ₀ j) ≤ ε := by
      intro j
      by_cases hj : j = s
      · simp only [w808970, hj, ite_true, dist_self]
        exact hε0
      · simp only [w808970, hj, ite_false]
        rw [hgs j hj]
        exact hz
    have w619250 : ∀ j, (![w949631 (w476996 0), w949631 (w476996 1)] : Fin 2 → ℂ) j = w949631 (w476996 j) := by
      intro j
      fin_cases j <;> rfl
    have hhom : (Polynomial.evalRingHom (w949631 z)).comp ((Polynomial.mapRingHom ιM).comp σ') =
        (MvPolynomial.eval ![w949631 (w476996 0), w949631 (w476996 1)]).comp (MvPolynomial.map ιM.fieldRange.subtype) := by
      refine MvPolynomial.ringHom_ext (fun a => by simp [hσ', w911952]) fun j => ?_
      simp only [RingHom.comp_apply, MvPolynomial.map_X, MvPolynomial.eval_X, w619250]
      by_cases hj : j = s
      · simp only [hσ', MvPolynomial.eval₂Hom_X', hX', hj, ite_true, w808970, Polynomial.coe_mapRingHom,
          Polynomial.map_C, Polynomial.coe_evalRingHom, Polynomial.eval_C, w601912, ← w706711, w925897]
      · simp only [hσ', MvPolynomial.eval₂Hom_X', hX', hj, ite_false, w808970, Polynomial.coe_mapRingHom,
          Polynomial.map_X, Polynomial.coe_evalRingHom, Polynomial.eval_X]
    have w107972 : (((Q₂.map σ').coeff i).map ιM).eval (w949631 z) =
        MvPolynomial.eval ![w949631 (w476996 0), w949631 (w476996 1)] (MvPolynomial.map ιM.fieldRange.subtype (Q₂.coeff i)) := by
      rw [Polynomial.coeff_map]
      exact congrArg (fun φ => φ (Q₂.coeff i)) hhom
    rw [w107972, w795580]
    have h := w700477 (w476996 0) (w476996 1) ε hε (hd 0) (hd 1)
    rwa [w602104] at h

end w387988
