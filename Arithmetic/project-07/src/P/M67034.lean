module
public import P.M76378
public import P.M29589

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private noncomputable def w187479 {M ι : Type} [CommRing M] [Fintype ι] (E : Finset (Equiv.Perm ι))
    (z : ι → M) : MvPolynomial (Option ι) M :=
  ∏ σ ∈ E, (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (z (σ a)))

private theorem w033164 {M M' ι : Type} [CommRing M] [CommRing M'] [Fintype ι] (f : M →+* M')
    (E : Finset (Equiv.Perm ι)) (z : ι → M) :
    MvPolynomial.map f (w187479 E z) = w187479 E (fun a => f (z a)) := by
  simp [w187479, map_prod, map_sub, map_sum, map_mul]

private theorem w660984 {M ι Γ₀ : Type} [Field M] [LinearOrderedCommGroupWithZero Γ₀]
    [Fintype ι] [DecidableEq ι] (v : Valuation M Γ₀) (E : Finset (Equiv.Perm ι)) (hE : 1 ∈ E)
    (z : ι → M) (hz : ∀ m, v ((w187479 E z).coeff m) ≤ 1) (a : ι) : v (z a) ≤ 1 := by
  let s : Option ι → Polynomial M := fun o => Option.elim o Polynomial.X (fun b => if b = a then 1 else 0)
  have hQ : MvPolynomial.aeval s (w187479 E z) = ∏ σ ∈ E, (Polynomial.X - Polynomial.C (z (σ a))) := by
    simp [s, w187479, map_prod, Finset.sum_ite_eq']
  have hlift : MvPolynomial.aeval s (w187479 E z) ∈ Polynomial.lifts (algebraMap v.integer M) := by
    rw [(w187479 E z).as_sum, map_sum]
    refine Subsemiring.sum_mem _ fun m _ => ?_
    rw [MvPolynomial.aeval_monomial]
    refine Subsemiring.mul_mem _ ?_ ?_
    · have h := Polynomial.C_mem_lifts (algebraMap v.integer M) ⟨_, hz m⟩
      exact h
    · refine Subsemiring.prod_mem _ fun o _ => Subsemiring.pow_mem _ ?_ _
      cases o with
      | none => exact Polynomial.X_mem_lifts _
      | some b =>
        by_cases hb : b = a
        · simp [s, hb]
        · simp [s, hb]
  have w295639 : (MvPolynomial.aeval s (w187479 E z)).Monic := by
    rw [hQ]
    exact Polynomial.monic_prod_of_monic _ _ fun σ _ => Polynomial.monic_X_sub_C _
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift w295639
  have hint : IsIntegral v.integer (z a) := by
    refine ⟨q, hqm, ?_⟩
    rw [Polynomial.eval₂_eq_eval_map, hq, hQ, Polynomial.eval_prod]
    exact Finset.prod_eq_zero hE (by simp)
  exact (Valuation.integer.integers v).mem_of_integral hint

private theorem w609955 {M ι Γ₀ : Type} [Field M] [LinearOrderedCommGroupWithZero Γ₀]
    [Fintype ι] [DecidableEq ι] (v : Valuation M Γ₀) (E : Finset (Equiv.Perm ι)) (hE : 1 ∈ E)
    (x y : ι → M) (hx : ∀ a, v (x a) ≤ 1) (hy : ∀ a, v (y a) ≤ 1)
    (hxy : ∀ m, v ((w187479 E x).coeff m - (w187479 E y).coeff m) < 1) :
    ∃ σ ∈ E, ∀ a, v (x a - y (σ a)) < 1 := by
  let O := v.valuationSubring
  have hlt : ∀ c : O, c ∈ IsLocalRing.maximalIdeal O ↔ v c < 1 := fun c => by
    rw [ValuationSubring.valuation_lt_one_iff]
    exact (v.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one).symm
  let x' : ι → O := fun a => ⟨x a, hx a⟩
  let y' : ι → O := fun a => ⟨y a, hy a⟩
  let r := IsLocalRing.residue O
  have hr : MvPolynomial.map r (w187479 E x') = MvPolynomial.map r (w187479 E y') := by
    ext m
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map]
    refine Ideal.Quotient.eq.2 ((hlt _).2 ?_)
    have h1 := congrArg (fun P : MvPolynomial (Option ι) M => P.coeff m) (w033164 O.subtype E x')
    have h2 := congrArg (fun P : MvPolynomial (Option ι) M => P.coeff m) (w033164 O.subtype E y')
    rw [MvPolynomial.coeff_map] at h1 h2
    have h := hxy m
    simp only [x', y', ValuationSubring.coe_subtype] at h1 h2
    rw [← h1, ← h2] at h
    simpa using h
  let θ := MvPolynomial.aeval (R := IsLocalRing.ResidueField O) (fun o : Option ι =>
    Option.elim o (∑ a, MvPolynomial.X (some a) * MvPolynomial.C (r (x' a))) (fun a => MvPolynomial.X (some a)))
  have h0 : θ (MvPolynomial.map r (w187479 E x')) = 0 := by
    rw [w033164, w187479, map_prod]
    exact Finset.prod_eq_zero hE (by simp [θ])
  have h1 := congrArg θ hr
  rw [h0, w033164, w187479, map_prod, eq_comm, Finset.prod_eq_zero_iff] at h1
  obtain ⟨σ, hσ, hz⟩ := h1
  refine ⟨σ, hσ, fun a => ?_⟩
  have hc := congrArg (fun P : MvPolynomial (Option ι) (IsLocalRing.ResidueField O) => P.coeff (Finsupp.single (some a) 1)) hz
  simp [θ, MvPolynomial.coeff_X_mul'] at hc
  have : x' a - y' (σ a) ∈ IsLocalRing.maximalIdeal O := Ideal.Quotient.eq.1 (sub_eq_zero.1 hc)
  simpa using (hlt _).1 this

@[instance_reducible]
private noncomputable def w147006 (p : ℕ) : MulAction SL(2, ℤ) (Fin 3 × (Fin 2 → ZMod p)) where
  smul g b := (b.1, (g.1.map ((↑) : ℤ → ZMod p)).mulVec b.2)
  one_smul b := by
    show (b.1, ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec b.2) = b
    simp
  mul_smul g h b := by
    show (b.1, ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec b.2) =
      (b.1, (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec b.2))
    rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
    exact congrArg (fun N => (b.1, N *ᵥ b.2)) (Matrix.map_mul (f := Int.castRingHom (ZMod p)))

private theorem w714562 {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠ 0 := by
  intro h
  have w557112 : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    rw [show g.1.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix g.1 from rfl,
      ← RingHom.map_det, Matrix.SpecialLinearGroup.det_coe, map_one]
  apply hb
  have := congrArg (Matrix.mulVec (g.1.map ((↑) : ℤ → ZMod p)).adjugate) h
  rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, w557112, one_smul, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this

private noncomputable def w816753 (p : ℕ) (b : Fin 3 × (Fin 2 → ZMod p)) (τ : ℍ) : ℂ :=
  if b.2 = 0 then 0 else w258430 b.1 p * w709496 b.1 p b.2 τ

private theorem w883487 (hE : w032589) (p : ℕ) [Fact p.Prime]
    (b : Fin 3 × (Fin 2 → ZMod p)) :
    ∃ β : ℕ → ℂ, (∀ n, β n ∈ w012249 p) ∧ w935909 p p (w816753 p b) β := by
  by_cases h : b.2 = 0
  · refine ⟨0, fun n => zero_mem _, ?_⟩
    have hf : w816753 p b = fun _ => 0 := funext fun τ => by simp [w816753, h]
    rw [hf]
    exact ⟨mdifferentiable_const, fun τ => by simp⟩
  · obtain ⟨β, hβ, hf⟩ := hE b.1 p b.2 h
    refine ⟨β, hβ, ?_⟩
    have hf' : w816753 p b = fun τ => (w258430 b.1 p : ℂ) * w709496 b.1 p b.2 τ :=
      funext fun τ => by simp [w816753, h]
    rwa [hf']

private theorem w259868 (hL : w341627) (p : ℕ) [Fact p.Prime] (g : SL(2, ℤ))
    (b : Fin 3 × (Fin 2 → ZMod p)) (τ : ℍ) :
    w816753 p (b.1, (g.1.map ((↑) : ℤ → ZMod p)).mulVec b.2) (g • τ) = w816753 p b τ := by
  by_cases h : b.2 = 0
  · simp [w816753, h]
  · simp only [w816753, h, w714562 g h, ite_false]
    rw [hL b.1 p g b.2 τ]

private theorem w588405 {M Γ₀ : Type} [Field M] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation M Γ₀) (ιM : M →+* ℂ) (p : ℕ) [Fact p.Prime] (hζ : ∃ z : M, ιM z = w996617 p)
    {c : ℂ} (hc : c ∈ w012249 p) : ∃ m : M, v m ≤ 1 ∧ ιM m = c := by
  obtain ⟨z, hz⟩ := hζ
  have hp : (p : ℕ) ≠ 0 := (Fact.out : p.Prime).ne_zero
  have w432456 : w996617 p ^ p = 1 := by
    rw [w996617, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  have w042980 : z ^ p = 1 := ιM.injective (by rw [map_pow, hz, w432456, map_one])
  have w525928 : v z ≤ 1 := (pow_le_one_iff hp).1 (by rw [← map_pow, w042980, map_one])
  refine Subring.closure_induction (p := fun c _ => ∃ m : M, v m ≤ 1 ∧ ιM m = c) ?_ ?_ ?_ ?_ ?_ ?_ hc
  · intro x hx
    rw [Set.mem_singleton_iff] at hx
    exact ⟨z, w525928, hz.trans hx.symm⟩
  · exact ⟨0, by simp, map_zero ιM⟩
  · exact ⟨1, by simp, map_one ιM⟩
  · rintro x y - - ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, v.map_add_le ha hb, map_add ιM a b⟩
  · rintro x - ⟨a, ha, rfl⟩
    exact ⟨-a, by rwa [Valuation.map_neg], map_neg ιM a⟩
  · rintro x y - - ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, by rw [map_mul]; exact mul_le_one' ha hb, map_mul ιM a b⟩

private theorem w125873 {M Γ₀ : Type} [Field M] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation M Γ₀) (ιM : M →+* ℂ) (p : ℕ) [Fact p.Prime] (hζ : ∃ z : M, ιM z = w996617 p)
    (c : Polynomial (w012249 p)) : ∃ d : ℕ → M, (∀ i, v (d i) ≤ 1) ∧ ∀ t : M,
      ιM (∑ i ∈ c.support, d i * t ^ i) = Polynomial.eval₂ (w012249 p).subtype (ιM t) c := by
  choose d w110546 w469865 using fun i => w588405 v ιM p hζ (c.coeff i).2
  refine ⟨d, w110546, fun t => ?_⟩
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, w469865]
  rfl

private theorem w393526 {M Γ₀ : Type} [Field M] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation M Γ₀) (s : Finset ℕ) (d : ℕ → M) (hd : ∀ i, v (d i) ≤ 1) {a : M} (ha : v a ≤ 1) :
    v (∑ i ∈ s, d i * a ^ i) ≤ 1 :=
  v.map_sum_le fun i _ => by rw [map_mul, map_pow]; exact mul_le_one' (hd i) (pow_le_one' ha i)

private theorem w559192 {M Γ₀ : Type} [Field M] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation M Γ₀) (s : Finset ℕ) (d : ℕ → M) (hd : ∀ i, v (d i) ≤ 1) {a b : M}
    (ha : v a ≤ 1) (hb : v b ≤ 1) (hab : v (a - b) < 1) :
    v (∑ i ∈ s, d i * a ^ i - ∑ i ∈ s, d i * b ^ i) < 1 := by
  rw [← Finset.sum_sub_distrib]
  refine v.map_sum_lt one_ne_zero fun i _ => ?_
  rw [← mul_sub, ← geom_sum₂_mul, map_mul, map_mul]
  refine mul_lt_of_le_one_of_lt (hd i) (mul_lt_of_le_one_of_lt ?_ hab)
  refine v.map_sum_le fun k _ => ?_
  rw [map_mul, map_pow, map_pow]
  exact mul_le_one' (pow_le_one' ha _) (pow_le_one' hb _)

open Classical in
theorem w619366 (hT : w434199) {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime]
    (W : WeierstrassCurve K) (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) (τ : ℍ)
    (hτ : ∃ Λ : PeriodPair, w266749 (W.map (ι.comp (algebraMap K L))) Λ ∧
      (τ : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L W.b₂) / 12) (hΔ : W.Δ ≠ 0) (l : ℕ) (hl : l.Prime) (w356582 : 5 ≤ l) (w159769 : l ≠ p) {M : Type} [Field M] [NumberField M] [Algebra L M] (ιM : M →+* ℂ)
    (w976501 : ιM.comp (algebraMap L M) = ι) (hζ : ∃ z : M, ιM z = w996617 p)
    (w672386 : ∀ (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = l → w891620 A τ₀ τ₀ →
      ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 → ∃ x : M, ιM x = w258430 k p * w709496 k p v τ₀)
    (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal) (w602861 : q.valuation K (w420111 W) ≤ 1) (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ)
    (hA : A.det = l) (w807303 : w891620 A τ₀ τ₀) (j₀ : M) (w095346 : ιM j₀ = w949631 τ₀)
    (w337904 : w'.valuation M (algebraMap L M (algebraMap K L (w420111 W)) - j₀) < 1) :
    ∃ g : SL(2, ℤ), ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 → ∃ x : M,
      ιM x = w258430 k p * w709496 k p v (g • τ₀) ∧
      w'.valuation M (algebraMap L M (w520342 k p W (e v)) - x) < 1 := by
  classical
  obtain ⟨Λ, hΛ, w455007, -⟩ := id hτ
  set V := w'.valuation M
  set w372653 := algebraMap L M (algebraMap K L (w420111 W)) with w600964
  have w421886 : ιM w372653 = w949631 τ := by
    have h1 : ιM w372653 = ι (algebraMap K L (w420111 W)) := RingHom.congr_fun w976501 _
    have w870431 : (W.map (ι.comp (algebraMap K L))).Δ ≠ 0 := by
      rw [WeierstrassCurve.map_Δ]
      exact (map_ne_zero _).2 hΔ
    rw [h1, w432647 hT.w383786 _ w870431 Λ hΛ τ w455007]
    simp [w420111, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
  have w044308 : V w372653 ≤ 1 := by
    have : w.asIdeal.LiesOver q.asIdeal := ⟨hw.symm⟩
    have : w'.asIdeal.LiesOver w.asIdeal := ⟨hw'.symm⟩
    rw [w600964, ← HeightOneSpectrum.valuation_liesOver M w w',
      ← HeightOneSpectrum.valuation_liesOver L q w]
    exact pow_le_one' (pow_le_one' w602861 _) _
  have hj0 : V j₀ ≤ 1 := by
    rw [show j₀ = w372653 - (w372653 - j₀) by ring]
    exact V.map_sub_le w044308 w337904.le
  let _ := w147006 p
  obtain ⟨H, hH⟩ := hT.symmetric (w012249 p) (Fin 3 × (Fin 2 → ZMod p)) p p (w816753 p)
    (Fact.out : p.Prime).pos (w883487 hT.w596854 p)
    (fun g b τ => w259868 hT.w958072 p g b τ)
  set E := Finset.univ.filter
    (fun σ : Equiv.Perm (Fin 3 × (Fin 2 → ZMod p)) => ∃ g : SL(2, ℤ), ∀ a, g • a = σ a) with w730890
  have w074969 : 1 ∈ E := Finset.mem_filter.2 ⟨Finset.mem_univ _, 1, fun a => one_smul _ a⟩
  let w139685 : Fin 3 × (Fin 2 → ZMod p) → M := fun b =>
    if b.2 = 0 then 0 else algebraMap L M (w520342 b.1 p W (e b.2))
  have hxv : ∀ b, ιM (w139685 b) = w816753 p b τ := by
    intro b
    by_cases h : b.2 = 0
    · simp [w139685, w816753, h]
    · simp only [w139685, w816753, h, ite_false]
      rw [← w476850 ι p W e he τ hτ hΔ b.1 b.2 h]
      exact RingHom.congr_fun w976501 _
  have hy : ∀ b : Fin 3 × (Fin 2 → ZMod p), ∃ y : M, ιM y = w816753 p b τ₀ := by
    intro b
    by_cases h : b.2 = 0
    · exact ⟨0, by simp [w816753, h]⟩
    · obtain ⟨y, hy⟩ := w672386 τ₀ A hA w807303 b.1 b.2 h
      exact ⟨y, by simp [w816753, h, hy]⟩
  choose w491099 hyv using hy
  have w497904 : ∀ (z : Fin 3 × (Fin 2 → ZMod p) → M) (t : ℍ), (∀ b, ιM (z b) = w816753 p b t) →
      MvPolynomial.map ιM (w187479 E z) =
        MvPolynomial.map (Polynomial.eval₂RingHom (w012249 p).subtype (w949631 t)) H := by
    intro z t hz
    rw [w033164]
    simp only [hz, w187479]
    convert hH t
  have hcoeff : ∀ m, ∃ d : ℕ → M, (∀ i, V (d i) ≤ 1) ∧
      (w187479 E w139685).coeff m = ∑ i ∈ (H.coeff m).support, d i * w372653 ^ i ∧
      (w187479 E w491099).coeff m = ∑ i ∈ (H.coeff m).support, d i * j₀ ^ i := by
    intro m
    obtain ⟨d, hd, hdt⟩ := w125873 V ιM p hζ (H.coeff m)
    refine ⟨d, hd, ιM.injective ?_, ιM.injective ?_⟩
    · rw [hdt, w421886, ← MvPolynomial.coeff_map, w497904 w139685 τ hxv, MvPolynomial.coeff_map]
      rfl
    · rw [hdt, w095346, ← MvPolynomial.coeff_map, w497904 w491099 τ₀ hyv, MvPolynomial.coeff_map]
      rfl
  have w314189 := w660984 V E w074969 w139685 fun m => by
    obtain ⟨d, hd, h1, -⟩ := hcoeff m
    rw [h1]
    exact w393526 V _ d hd w044308
  have w110784 := w660984 V E w074969 w491099 fun m => by
    obtain ⟨d, hd, -, h2⟩ := hcoeff m
    rw [h2]
    exact w393526 V _ d hd hj0
  obtain ⟨σ, hσ, w195098⟩ := w609955 V E w074969 w139685 w491099 w314189 w110784 fun m => by
    obtain ⟨d, hd, h1, h2⟩ := hcoeff m
    rw [h1, h2]
    exact w559192 V _ d hd w044308 hj0 w337904
  obtain ⟨g, hg⟩ := (Finset.mem_filter.1 hσ).2
  refine ⟨g⁻¹, fun k v w573381 => ⟨w491099 (σ (k, v)), ?_, ?_⟩⟩
  · rw [hyv, ← hg, ← w259868 hT.w958072 p g⁻¹ (g • (k, v)) τ₀]
    have h2 : (((g • (k, v)).1, ((g⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec (g • (k, v)).2) :
        Fin 3 × (Fin 2 → ZMod p)) = (k, v) := inv_smul_smul g (k, v)
    rw [h2]
    simp [w816753, w573381]
  · simpa [w139685, w573381] using w195098 (k, v)

end w387988
