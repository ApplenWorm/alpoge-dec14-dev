module
public import P.M76378
public import P.M02163
public import P.M76744
public import P.M29589
public import P.M29285
public import P.M10306
public import P.M41068
public import P.M43203
public import P.M46442

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups NNReal Manifold

private lemma w320134 {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Field M] [NumberField M] [Algebra L M] {p l : ℕ} (hp : p.Prime) (hl : l.Prime)
    (w356582 : 5 ≤ l) (w159769 : l ≠ p) (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal) :
    ((6 * p : ℕ) : 𝓞 M) ∉ w'.asIdeal := by
  intro h
  have hL : ((6 * p : ℕ) : 𝓞 L) ∈ w.asIdeal := by
    rw [← hw', Ideal.mem_comap, map_natCast]
    exact h
  have hK : ((6 * p : ℕ) : 𝓞 K) ∈ q.asIdeal := by
    rw [← hw, Ideal.mem_comap, map_natCast]
    exact hL
  have hlq : ((l : ℕ) : 𝓞 K) ∈ q.asIdeal := by
    rw [← hq]
    exact Ideal.absNorm_mem q.asIdeal
  have hcop : Nat.Coprime l (6 * p) := by
    rw [Nat.Prime.coprime_iff_not_dvd hl]
    intro hd
    rcases (Nat.Prime.dvd_mul hl).1 hd with w911673 | hpd
    · have := Nat.le_of_dvd (by norm_num) w911673
      interval_cases l
      · norm_num at w911673
      · norm_num at hl
    · exact w159769 ((Nat.prime_dvd_prime_iff_eq hl hp).1 hpd)
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 hcop
  have h1 : (1 : 𝓞 K) = (a : 𝓞 K) * ((l : ℕ) : 𝓞 K) + (b : 𝓞 K) * ((6 * p : ℕ) : 𝓞 K) := by
    have := congrArg (Int.cast : ℤ → 𝓞 K) hab
    push_cast at this ⊢
    exact this.symm
  exact q.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (h1 ▸ q.asIdeal.add_mem
    (q.asIdeal.mul_mem_left _ hlq) (q.asIdeal.mul_mem_left _ hK)))

private noncomputable def w813870 {M : Type} [Field M] [NumberField M] (ιM : M →+* ℂ)
    (w' : HeightOneSpectrum (𝓞 M)) : Valuation ιM.fieldRange ℝ≥0 :=
  ((w'.valuation M).map (WithZeroMulInt.toNNReal (e := 2) two_ne_zero)
    (WithZeroMulInt.toNNReal_strictMono one_lt_two).monotone).comap
    (ιM.rangeRestrictFieldEquiv.symm : ιM.fieldRange →+* M)

private lemma w922044 {M : Type} [Field M] [NumberField M] (ιM : M →+* ℂ)
    (w' : HeightOneSpectrum (𝓞 M)) (k : ιM.fieldRange) :
    w813870 ιM w' k = WithZeroMulInt.toNNReal (e := 2) two_ne_zero
      (w'.valuation M (ιM.rangeRestrictFieldEquiv.symm k)) := rfl

private lemma w592037 {M : Type} [Field M] (ιM : M →+* ℂ) (x : M) :
    ιM.rangeRestrictFieldEquiv.symm ⟨ιM x, ιM.mem_fieldRange_self x⟩ = x :=
  (RingEquiv.symm_apply_eq _).2 rfl

private lemma w350737 (p : ℕ) [Fact p.Prime] : IsPrimitiveRoot (w996617 p) p := by
  have w462571 : ∀ l : ℕ, w996617 p ^ l = ZMod.stdAddChar (l : ZMod p) := by
    intro l
    rw [w996617, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  refine IsPrimitiveRoot.iff_def _ _ |>.2 ⟨?_, fun l hl => ?_⟩
  · rw [w462571, ZMod.natCast_self, AddChar.map_zero_eq_one]
  · rw [w462571, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at hl
    exact (ZMod.natCast_eq_zero_iff l p).1 (ZMod.injective_stdAddChar hl)

private lemma w874964 {R S : Type} [CommRing R] [CommRing S] (f : R ≃+* S)
    (Q : Polynomial (MvPolynomial (Fin 2) R)) (x : Fin 2 → R) (y : R) :
    f ((Q.map (MvPolynomial.eval x)).eval y) =
      ((Q.map (MvPolynomial.map (f : R →+* S))).map (MvPolynomial.eval (f ∘ x))).eval (f y) := by
  have h : (MvPolynomial.eval (f ∘ x)).comp (MvPolynomial.map (f : R →+* S)) =
      (f : R →+* S).comp (MvPolynomial.eval x) := by
    ext <;> simp
  rw [Polynomial.map_map, h, ← Polynomial.map_map]
  exact (Polynomial.eval₂_at_apply (f : R →+* S) y).symm.trans (Polynomial.eval_map _ _).symm

open Classical in
theorem w952021 (hT : w434199) {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime]
    (hp : 1000 ≤ p) (W : Fin 2 → WeierstrassCurve K) (hΔ : ∀ i, (W i).Δ ≠ 0)
    (e : ∀ i, (Fin 2 → ZMod p) →+ ((W i).baseChange L).toAffine.Point)
    (he : ∀ i, Function.Injective (e i) ∧ ∀ T, p • T = 0 → T ∈ (e i).range) (τ : Fin 2 → ℍ)
    (hτ : ∀ i, ∃ Λ : PeriodPair, w266749 ((W i).map (ι.comp (algebraMap K L))) Λ ∧
      (τ i : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e i v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L (W i).b₂) / 12)
    {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → w012249 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → w012249 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : w076961 t N A r b β n m R) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ρ : L)
    (hρ : ι ρ = R ψ (τ 0) (τ 1)) (l : ℕ) (hl : l.Prime) (w356582 : 5 ≤ l) (w159769 : l ≠ p) {M : Type} [Field M] [NumberField M] [Algebra L M] (ιM : M →+* ℂ)
    (w976501 : ιM.comp (algebraMap L M) = ι) (hζ : ∃ z : M, ιM z = w996617 p)
    (w672386 : ∀ (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = l → w891620 A τ₀ τ₀ →
      (∃ x : M, ιM x = w949631 τ₀) ∧ ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 →
        ∃ x : M, ιM x = w258430 k p * w709496 k p v τ₀)
    (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal)
    (τ₀ : Fin 2 → ℍ) (A₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ) (hA₀ : ∀ i, (A₀ i).det = l)
    (w352057 : ∀ i, w891620 (A₀ i) (τ₀ i) (τ₀ i)) (j₀ : Fin 2 → M) (w095346 : ∀ i, ιM (j₀ i) = w949631 (τ₀ i))
    (w259817 : ∀ i, w'.valuation M (j₀ i) = 1 ∧ w'.valuation M (j₀ i - 1728) = 1)
    (w159470 : ∀ i (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 → ∃ x : M,
      ιM x = w258430 k p * w709496 k p v (τ₀ i) ∧
      w'.valuation M (algebraMap L M (w520342 k p (W i) (e i v)) - x) < 1)
    (X₀ : Matrix (Fin 2) (Fin 2) ℤ) (w640087 : w891620 X₀ (τ₀ 0) (τ₀ 1)) (K₀ : ℕ)
    (w619434 : ∀ k : ℕ, 1 ≤ k → k ≤ K₀ → w109447 ψ ((k : ℤ) • X₀)) :
    ∃ (Q : Polynomial (MvPolynomial (Fin 2) M)) (w801325 : M), Q.Monic ∧
      (∀ i (s : Fin 2 →₀ ℕ), w'.valuation M ((Q.coeff i).coeff s) ≤ 1) ∧ w'.valuation M w801325 = 1 ∧
      (Q.map (MvPolynomial.eval (fun i => algebraMap L M (algebraMap K L (w420111 (W i)))))).eval
        (algebraMap L M ρ * w801325) = 0 ∧
      ∀ i, ∃ C δ : ℝ, 0 < δ ∧ ∀ (z₁ z₂ : ℍ) (ε : ℝ), ε < δ → dist z₁ (τ₀ 0) ≤ ε →
        dist z₂ (τ₀ 1) ≤ ε → ‖MvPolynomial.eval ![w949631 z₁, w949631 z₂] ((Q.coeff i).map ιM)‖ ≤
          C * ε ^ ((Q.natDegree - i) * (N * K₀)) := by
  classical
  obtain ⟨w805999, w875972⟩ := hζ
  have w122007 : 7 ≤ p := by omega
  have w258551 := w320134 (Fact.out : p.Prime) hl w356582 w159769 q hq w hw w' hw'
  set Ξ : (Fin 2 → ZMod p) → ℍ → ℂ := fun v z => (w258430 0 p : ℂ) * w709496 0 p v z with w943557
  let red : SL(2, ℤ) → SL(2, ZMod p) := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p))
  have w418967 : ∀ γ : SL(2, ℤ), (red γ : Matrix (Fin 2) (Fin 2) (ZMod p)) = γ.1.map ((↑) : ℤ → ZMod p) :=
    fun γ => rfl
  have w451795 : ∀ (γ : SL(2, ℤ)) (v : Fin 2 → ZMod p) (z : ℍ),
      Ξ v (γ • z) = Ξ ((red γ)⁻¹.1.mulVec v) z := by
    intro γ v z
    have h := hT.w958072 0 p γ ((red γ)⁻¹.1.mulVec v) z
    rw [← w418967, Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec] at h
    simp only [w943557, h]
  have w495259 : ∀ (g : SL(2, ZMod p)) (v : Fin 2 → ZMod p), v ≠ 0 → g.1.mulVec v ≠ 0 := by
    intro g v w573381 h
    apply w573381
    rw [← Matrix.one_mulVec v, ← Matrix.SpecialLinearGroup.coe_one, ← inv_mul_cancel g,
      Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
  have w682920 : ∀ v : Fin 2 → ZMod p, v ≠ 0 → MDiff (Ξ v) := fun v w573381 =>
    (hT.w596854 0 p v w573381).choose_spec.2.1
  set S : Finset SL(2, ZMod p) := Finset.univ.filter fun g => g ≠ 1 ∧ g ≠ -1 with hS
  have w926297 : ∀ g ∈ S, ∃ a : Fin 2 → ZMod p, a ≠ 0 ∧ (g⁻¹).1.mulVec a ≠ a ∧ (g⁻¹).1.mulVec a ≠ -a := by
    intro g hg
    rw [hS, Finset.mem_filter] at hg
    refine w340766 g⁻¹ (inv_ne_one.2 hg.2.1) fun h => hg.2.2 ?_
    rw [← inv_inv g, h]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  choose! a ha using w926297
  set b : SL(2, ZMod p) → Fin 2 → ZMod p := fun g => (g⁻¹).1.mulVec (a g) with hb
  have w055743 : ∀ g ∈ S, b g ≠ 0 := fun g hg => w495259 _ _ (ha g hg).1
  have w284517 : ∀ i, ∃ w264715 : (Fin 2 → ZMod p) → M, ∀ v, v ≠ 0 →
      ιM (w264715 v) = w258430 0 p * w709496 0 p v (τ₀ i) := by
    intro i
    choose! f hf using (w672386 (τ₀ i) (A₀ i) (hA₀ i) (w352057 i)).2 0
    exact ⟨f, hf⟩
  choose w264715 w234234 using w284517
  set μ₀ := N * K₀ with hμ₀
  set T : Fin 2 → ℍ → ℂ := fun i z => ∏ g ∈ S, (Ξ (a g) z - ιM (w264715 i (b g))) ^ μ₀ with hT'
  have w883158 : X₀ ≠ 0 := by
    rintro rfl
    simp [w891620] at w640087
  have w130037 : Function.Injective fun k : ℕ => (k : ℤ) • X₀ := by
    intro k k' h
    have h' : ((k : ℤ) - k') • X₀ = 0 := by
      simp only at h
      rw [sub_smul, h, sub_self]
    rcases smul_eq_zero.1 h' with h'' | h''
    · exact_mod_cast sub_eq_zero.1 h''
    · exact absurd h'' w883158
  set s : Finset (Matrix (Fin 2) (Fin 2) ℤ) := (Finset.Icc 1 K₀).image fun k : ℕ => (k : ℤ) • X₀ with w333378
  have hscard : s.card = K₀ := by
    rw [w333378, Finset.card_image_of_injective _ w130037, Nat.card_Icc]
    omega
  have hs : ∀ X ∈ s, w109447 ψ X ∧ w891620 X (τ₀ 0) (τ₀ 1) ∧ -X ∉ s := by
    intro X hX
    rw [w333378, Finset.mem_image] at hX
    obtain ⟨k, hk, rfl⟩ := hX
    rw [Finset.mem_Icc] at hk
    refine ⟨w619434 k hk.1 hk.2, ⟨?_, ?_⟩, ?_⟩
    · rw [Matrix.det_smul, Fintype.card_fin]
      have : (0 : ℤ) < k := by exact_mod_cast hk.1
      exact mul_pos (pow_pos this 2) w640087.1
    · simp only [Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
      linear_combination (k : ℂ) * w640087.2
    · rw [w333378, Finset.mem_image]
      rintro ⟨k', hk', h⟩
      rw [Finset.mem_Icc] at hk'
      have h' : ((k' : ℤ) + k) • X₀ = 0 := by rw [add_smul, h, neg_add_cancel]
      rcases smul_eq_zero.1 h' with h'' | h''
      · omega
      · exact w883158 h''
  set w990568 := ιM.fieldRange
  set v' := w813870 ιM w' with hv'
  have hKx : ∀ x : M, ιM x ∈ w990568 := fun x => ιM.mem_fieldRange_self x
  have w032772 : ∀ x : M, v' ⟨ιM x, hKx x⟩ =
      WithZeroMulInt.toNNReal (e := 2) two_ne_zero (w'.valuation M x) := by
    intro x
    rw [hv', w922044, w592037]
  have w233730 : ∀ x : M, v' ⟨ιM x, hKx x⟩ ≤ 1 ↔ w'.valuation M x ≤ 1 := fun x => by
    rw [w032772]
    exact WithZeroMulInt.toNNReal_le_one_iff one_lt_two
  have w855606 : w026095 ιM w' w990568 hKx v' := by
    intro x hx
    rw [w032772]
    apply NNReal.coe_injective
    rw [w215793 w' x hx, NNReal.coe_zpow, NNReal.coe_ofNat]
  set A : Subring ℂ := v'.integer.map w990568.subtype
  have w915905 : ∀ z ∈ A, ∃ h : z ∈ w990568, v' ⟨z, h⟩ ≤ 1 := by
    intro z hz
    obtain ⟨k, hk, rfl⟩ := Subring.mem_map.1 hz
    exact ⟨k.2, hk⟩
  have w540726 : ∀ x : M, w'.valuation M x ≤ 1 → ιM x ∈ A := fun x hx =>
    Subring.mem_map.2 ⟨⟨ιM x, hKx x⟩, (w233730 x).2 hx, rfl⟩
  have w462571 : w805999 ^ p = 1 :=
    ιM.injective (by rw [map_pow, w875972, (w350737 p).pow_eq_one, map_one])
  have w536121 : (w012249 p : Set ℂ) ⊆ A := by
    have w663548 : w'.valuation M w805999 ≤ 1 :=
      (pow_le_one_iff (Fact.out : p.Prime).ne_zero).1 (by rw [← map_pow, w462571, map_one])
    have hmem : w996617 p ∈ A := w875972 ▸ w540726 w805999 w663548
    exact Subring.closure_le.2 (Set.singleton_subset_iff.2 hmem)
  have hprim : IsPrimitiveRoot w805999 p :=
    IsPrimitiveRoot.of_map_of_injective (f := ιM) (by rw [w875972]; exact w350737 p)
      ιM.injective
  have w378092 : ∀ i (γ : SL(2, ℤ)), γ.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ z, T i (γ • z) = T i z := by
    intro i γ hγ z
    have h1 : red γ = 1 := Subtype.ext (by rw [w418967, hγ]; rfl)
    simp only [hT', w451795, h1, inv_one, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
  have w354342 : ∀ i (γ : SL(2, ℤ)), ∃ (B : ℕ) (φ : ℕ → ℂ), w935909 p B (fun z => T i (γ • z)) φ ∧
      ∀ k, ∃ h : φ k ∈ w990568, v' ⟨φ k, h⟩ ≤ 1 := by
    intro i γ
    obtain ⟨B, φ, hφ, hE⟩ := w762254 hT.w596854 A w536121 S
      (fun g => (red γ)⁻¹.1.mulVec (a g)) (fun g hg => w495259 _ _ (ha g hg).1)
      (fun g => ιM (w264715 i (b g))) (fun g hg => w540726 _ (w499350 hT ιM p w' hl
        (τ₀ i) (A₀ i) (hA₀ i) (w352057 i) 0 (b g) (w055743 g hg) _ (w234234 i _ (w055743 g hg)))) μ₀
    refine ⟨B, φ, ?_, fun k => w915905 _ (hφ k)⟩
    convert hE using 2 with z
    simp only [hT']
    simp only [w451795]
    rfl
  have w740289 : ∀ i (γ : SL(2, ℤ)),
      (∀ δ : SL(2, ℤ), δ.1.map ((↑) : ℤ → ZMod p) = 1 → δ • τ₀ i ≠ γ • τ₀ i) →
      ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ (z : ℍ) (ε : ℝ), ε < r₀ → dist z (γ • τ₀ i) ≤ ε →
        ‖T i z‖ ≤ C * ε ^ (N * s.card) := by
    intro i γ hγ
    have w044020 : red γ ∈ S := by
      rw [hS, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun h => hγ γ ?_ rfl, fun h => hγ (-γ) ?_ (ModularGroup.SL_neg_smul _ _)⟩
      · rw [← w418967, h]
        rfl
      · have hneg : red (-γ) = -red γ := by
          ext i j
          simp [red]
        rw [← w418967, hneg, h, neg_neg]
        rfl
    obtain ⟨ha0, -, -⟩ := ha _ w044020
    set g := red γ
    set f : ℍ → ℂ := fun z => Ξ (a g) z - ιM (w264715 i (b g))
    have w029106 : f (γ • τ₀ i) = 0 := by
      show Ξ (a g) (γ • τ₀ i) - ιM (w264715 i (b g)) = 0
      rw [w451795, sub_eq_zero, w234234 i _ (w055743 g w044020)]
    obtain ⟨C₁, δ₁, hδ₁, hC₁⟩ :=
      w961976 ((w682920 _ ha0).sub mdifferentiable_const) (γ • τ₀ i)
    set w706793 : ℍ → ℂ := fun z => ∏ g' ∈ S.erase g, (Ξ (a g') z - ιM (w264715 i (b g'))) ^ μ₀
    have w797648 : Continuous w706793 := continuous_finsetProd _ fun g' hg' =>
      ((w682920 _ (ha g' (Finset.mem_of_mem_erase hg')).1).continuous.sub continuous_const).pow _
    obtain ⟨δ₂, hδ₂, hR₂⟩ := Metric.continuous_iff.1 w797648 (γ • τ₀ i) 1 one_pos
    refine ⟨(max C₁ 0) ^ μ₀ * (‖w706793 (γ • τ₀ i)‖ + 1), min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z ε hε hz => ?_⟩
    have w579870 : 0 ≤ dist z (γ • τ₀ i) := dist_nonneg
    have hz₁ : dist z (γ • τ₀ i) < δ₁ := lt_of_le_of_lt hz (hε.trans_le (min_le_left _ _))
    have hz₂ : dist z (γ • τ₀ i) < δ₂ := lt_of_le_of_lt hz (hε.trans_le (min_le_right _ _))
    have hfz : ‖f z‖ ≤ max C₁ 0 * ε :=
      calc ‖f z‖ = ‖f z - f (γ • τ₀ i)‖ := by rw [w029106, sub_zero]
        _ ≤ C₁ * dist z (γ • τ₀ i) := hC₁ z hz₁
        _ ≤ max C₁ 0 * dist z (γ • τ₀ i) := mul_le_mul_of_nonneg_right (le_max_left _ _) w579870
        _ ≤ max C₁ 0 * ε := mul_le_mul_of_nonneg_left hz (le_max_right _ _)
    have w184270 : ‖w706793 z‖ ≤ ‖w706793 (γ • τ₀ i)‖ + 1 := by
      have h := hR₂ z hz₂
      rw [dist_eq_norm] at h
      linarith [norm_sub_norm_le (w706793 z) (w706793 (γ • τ₀ i))]
    have hsplit : T i z = f z ^ μ₀ * w706793 z :=
      (Finset.mul_prod_erase S (fun g' => (Ξ (a g') z - ιM (w264715 i (b g'))) ^ μ₀) w044020).symm
    rw [hscard, ← hμ₀, hsplit, norm_mul, norm_pow]
    calc ‖f z‖ ^ μ₀ * ‖w706793 z‖ ≤ (max C₁ 0 * ε) ^ μ₀ * (‖w706793 (γ • τ₀ i)‖ + 1) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hfz _) w184270 (norm_nonneg _)
            (pow_nonneg (mul_nonneg (le_max_right _ _) (w579870.trans hz)) _)
      _ = (max C₁ 0) ^ μ₀ * (‖w706793 (γ • τ₀ i)‖ + 1) * ε ^ μ₀ := by rw [mul_pow]; ring
  obtain ⟨Q, w544475, w153896, w908116, w513898⟩ := w932858 hT.w157794 hprim hR ψ hψ w990568 hKx v'
    w855606 s hs (w378092 0) (w378092 1) (w354342 0) (w354342 1) (w740289 0) (w740289 1)
  have w706711 : ∀ i, w949631 (τ i) = ιM (algebraMap L M (algebraMap K L (w420111 (W i)))) := by
    intro i
    obtain ⟨Λ, hΛ, w455007, -⟩ := hτ i
    rw [w432647 hT.w383786 _
      (by rw [WeierstrassCurve.map_Δ]; exact (map_ne_zero _).2 (hΔ i)) Λ hΛ (τ i) w455007,
      ← RingHom.comp_apply ιM, w976501, w420111, w420111, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ,
      map_div₀, map_pow]
    simp [map_div₀, map_pow]
  set t : Fin 2 → M := fun i =>
    ∏ g ∈ S, (algebraMap L M (w520342 0 p (W i) (e i (a g))) - w264715 i (b g)) ^ μ₀ with ht
  have w062821 : ∀ i, ιM (t i) = T i (τ i) := by
    intro i
    simp only [ht, hT', map_prod, map_pow, map_sub]
    refine Finset.prod_congr rfl fun g hg => ?_
    rw [← RingHom.comp_apply ιM, w976501,
      w476850 ι p (W i) (e i) (he i) (τ i) (hτ i) (hΔ i) 0 (a g) (ha g hg).1]
  have htu : ∀ i, w'.valuation M (t i) = 1 := by
    intro i
    simp only [ht, map_prod, map_pow]
    refine Finset.prod_eq_one fun g hg => ?_
    obtain ⟨ha0, w713276, hne'⟩ := ha g hg
    obtain ⟨x, hx, hxv⟩ := w159470 i 0 (a g) ha0
    have hxe : x = w264715 i (a g) := ιM.injective (by rw [hx, w234234 i _ ha0])
    have hsep := w214912 hT ιM p w122007 w' w258551 (τ₀ i) (j₀ i) (w095346 i) (w259817 i).1
      (w259817 i).2 (w264715 i) (w234234 i) (a g) (b g) ha0 (w055743 g hg) (Ne.symm w713276)
      (fun h => hne' (neg_eq_iff_eq_neg.2 h).symm)
    rw [hxe] at hxv
    have hd : algebraMap L M (w520342 0 p (W i) (e i (a g))) - w264715 i (b g) =
        (w264715 i (a g) - w264715 i (b g)) - (w264715 i (a g) - algebraMap L M (w520342 0 p (W i) (e i (a g)))) := by
      ring
    rw [hd, Valuation.map_sub_eq_of_lt_left _ (by rw [hsep, Valuation.map_sub_swap]; exact hxv), hsep,
      one_pow]
  set w316332 := ιM.rangeRestrictFieldEquiv
  have w911952 : ∀ k : w990568, ιM (w316332.symm k) = k := fun k => ιM.rangeRestrictFieldEquiv_apply_symm_apply k
  have w795580 : (Q.map (MvPolynomial.map (w316332.symm : w990568 →+* M))).natDegree = Q.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (MvPolynomial.map_injective _ w316332.symm.injective) Q
  refine ⟨Q.map (MvPolynomial.map (w316332.symm : w990568 →+* M)), t 0 * t 1, w544475.map _, fun i s' => ?_,
    by rw [map_mul, htu 0, htu 1, one_mul], ?_, fun i => ?_⟩
  · rw [Polynomial.coeff_map, MvPolynomial.coeff_map]
    have h := w153896 i s'
    rwa [hv', w922044, WithZeroMulInt.toNNReal_le_one_iff one_lt_two] at h
  · have h₁ : ∀ i, w949631 (τ i) ∈ w990568 := fun i => by
      rw [w706711 i]
      exact hKx _
    have hy : R ψ (τ 0) (τ 1) * T 0 (τ 0) * T 1 (τ 1) ∈ w990568 := by
      rw [← w062821 0, ← w062821 1, ← hρ, ← w976501, RingHom.comp_apply, ← map_mul, ← map_mul]
      exact hKx _
    have hx : (fun i => algebraMap L M (algebraMap K L (w420111 (W i)))) =
        w316332.symm ∘ ![⟨_, h₁ 0⟩, ⟨_, h₁ 1⟩] := by
      funext i
      apply ιM.injective
      fin_cases i <;> simp [w911952, w706711]
    have hyv : algebraMap L M ρ * (t 0 * t 1) = w316332.symm ⟨_, hy⟩ := by
      apply ιM.injective
      rw [w911952]
      change _ = R ψ (τ 0) (τ 1) * T 0 (τ 0) * T 1 (τ 1)
      rw [map_mul, map_mul, w062821 0, w062821 1, ← RingHom.comp_apply ιM, w976501, hρ, mul_assoc]
    rw [hx, hyv, ← w874964, w513898 (τ 0) (τ 1) (h₁ 0) (h₁ 1) hy, map_zero]
  · obtain ⟨C, r₀, hr₀, w700477⟩ := w908116 i
    refine ⟨C, r₀, hr₀, fun z₁ z₂ ε hε h₁ h₂ => ?_⟩
    have w428092 : ((Q.map (MvPolynomial.map (w316332.symm : w990568 →+* M))).coeff i).map ιM =
        MvPolynomial.map w990568.subtype (Q.coeff i) := by
      rw [Polynomial.coeff_map, MvPolynomial.map_map]
      rw [show ιM.comp (w316332.symm : w990568 →+* M) = w990568.subtype from RingHom.ext fun k => w911952 k]
    rw [w428092, w795580, hμ₀, ← hscard]
    exact w700477 z₁ z₂ ε hε h₁ h₂

end w387988
