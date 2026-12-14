module
public import P.M40439
public import P.M75733
import Mathlib.RingTheory.Valuation.Integral

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical WithZero

@[instance_reducible]
private noncomputable def w534452 (p : ℕ) : MulAction SL(2, ℤ) (Fin 2 → ZMod p) where
  smul g b := (g.1.map ((↑) : ℤ → ZMod p)).mulVec b
  one_smul b := by
    show ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec b = b
    simp
  mul_smul g h b := by
    show ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec b =
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec b)
    rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
    exact congrArg (· *ᵥ b) (Matrix.map_mul (f := Int.castRingHom (ZMod p)))

private lemma w588895 {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠ 0 := by
  intro h
  have w557112 : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    rw [show g.1.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix g.1 from rfl,
      ← RingHom.map_det, Matrix.SpecialLinearGroup.det_coe, map_one]
  apply hb
  have := congrArg (Matrix.mulVec (g.1.map ((↑) : ℤ → ZMod p)).adjugate) h
  rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, w557112, one_smul, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this

private lemma w409834 {ι : Type} [Fintype ι] [DecidableEq ι] (S : Finset (Equiv.Perm ι))
    (f : ι → ℍ → ℂ) (τ : ℍ) (a : ι) (g : Option ι → Polynomial ℂ) (hg0 : g none = Polynomial.X)
    (hg1 : ∀ b, g (some b) = if b = a then 1 else 0) :
    MvPolynomial.eval₂Hom Polynomial.C g (∏ e ∈ S, (MvPolynomial.X none -
      ∑ b, MvPolynomial.X (some b) * MvPolynomial.C (f (e b) τ))) =
    ∏ e ∈ S, (Polynomial.X - Polynomial.C (f (e a) τ)) := by
  rw [map_prod]
  refine Finset.prod_congr rfl fun e _ => ?_
  simp only [map_sub, map_sum, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, hg0,
    hg1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma w778250 {p : ℕ} [Fact p.Prime] {y : ℂ}
    (hy : y ∈ w012249 p) : IsIntegral ℤ y := by
  have hle : w012249 p ≤ (integralClosure ℤ ℂ).toSubring := by
    unfold w012249
    refine Subring.closure_le.2 (Set.singleton_subset_iff.2 ?_)
    have w462571 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
        AddChar.map_zero_eq_one]
    show IsIntegral ℤ _
    refine ⟨Polynomial.X ^ p - Polynomial.C 1,
      Polynomial.monic_X_pow_sub_C 1 (Fact.out : p.Prime).ne_zero, ?_⟩
    simp [w462571]
  exact hle hy

private lemma w060738 (hT : w434199) {M : Type} [Field M] [NumberField M]
    (ιM : M →+* ℂ) (p : ℕ) [Fact p.Prime] (w' : HeightOneSpectrum (𝓞 M)) (τ₀ : ℍ) (j₀ : M)
    (w095346 : ιM j₀ = w949631 τ₀) (hj₁ : w'.valuation M j₀ ≤ 1) {a : Fin 2 → ZMod p} (ha : a ≠ 0)
    (y : M) (hy : ιM y = w258430 0 p * w709496 0 p a τ₀) : w'.valuation M y ≤ 1 := by
  set T := (w'.valuation M).integer
  have w159931 : (w'.valuation M).Integers T := Valuation.integer.integers _
  have hinj : Function.Injective ιM := ιM.injective
  set R : Subring ℂ := T.map ιM
  set B : Subalgebra R ℂ := integralClosure R ℂ
  have hAB : ∀ z ∈ w012249 p, z ∈ B := fun z hz =>
    (w778250 hz).tower_top
  have w627974 : w949631 τ₀ ∈ R := w095346 ▸ ⟨j₀, hj₁, rfl⟩
  have w496850 : w949631 τ₀ ∈ B := isIntegral_algebraMap (R := R) (x := ⟨w949631 τ₀, w627974⟩)
  let _ := w534452 p
  set Ξ : (Fin 2 → ZMod p) → ℍ → ℂ :=
    fun b τ => if b = 0 then 0 else (w258430 0 p : ℂ) * w709496 0 p b τ
  have w354342 : ∀ b, ∃ β : ℕ → ℂ, (∀ n, β n ∈ w012249 p) ∧ w899367 p p (Ξ b) β := by
    intro b
    by_cases hb : b = 0
    · have h0 : Ξ b = fun _ => 0 := funext fun τ => by simp [Ξ, hb]
      refine ⟨0, fun _ => zero_mem _, ?_⟩
      rw [h0]
      exact ⟨mdifferentiable_const, fun τ => by simp [hasSum_zero]⟩
    · obtain ⟨β, hβ, hE⟩ := hT.w596854 0 p b hb
      have h1 : Ξ b = fun τ => (w258430 0 p : ℂ) * w709496 0 p b τ :=
        funext fun τ => by simp [Ξ, hb]
      exact ⟨β, hβ, h1 ▸ hE⟩
  have hinv : ∀ (g : SL(2, ℤ)) b τ, Ξ (g • b) (g • τ) = Ξ b τ := by
    intro g b τ
    change Ξ ((g.1.map ((↑) : ℤ → ZMod p)).mulVec b) (g • τ) = Ξ b τ
    by_cases hb : b = 0
    · simp [Ξ, hb]
    · simp only [Ξ, hb, w588895 g hb, ↓reduceIte]
      rw [hT.w958072 0 p g b τ]
  obtain ⟨H, hH⟩ := hT.symmetric (w012249 p) (Fin 2 → ZMod p) p p Ξ
    (Fact.out : p.Prime).pos w354342 hinv
  let ψ : Polynomial (w012249 p) →+* B :=
    Polynomial.eval₂RingHom ((w012249 p).subtype.codRestrict B fun z => hAB z z.2)
      ⟨w949631 τ₀, w496850⟩
  have hψ : (algebraMap B ℂ).comp ψ =
      Polynomial.eval₂RingHom (w012249 p).subtype (w949631 τ₀) := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp [ψ]
      rfl
    · simp [ψ]
  let w889255 : Option (Fin 2 → ZMod p) → Polynomial B :=
    fun o => o.elim Polynomial.X fun b => if b = a then 1 else 0
  let w153652 : Option (Fin 2 → ZMod p) → Polynomial ℂ :=
    fun o => o.elim Polynomial.X fun b => if b = a then 1 else 0
  let Q : Polynomial B := MvPolynomial.eval₂Hom Polynomial.C w889255 (MvPolynomial.map ψ H)
  have key : ∀ Hc : MvPolynomial (Option (Fin 2 → ZMod p)) B,
      (MvPolynomial.eval₂Hom Polynomial.C w889255 Hc).map (algebraMap B ℂ) =
        MvPolynomial.eval₂Hom Polynomial.C w153652 (MvPolynomial.map (algebraMap B ℂ) Hc) := by
    intro Hc
    induction Hc using MvPolynomial.induction_on with
    | C c => simp
    | add f g hf hg => simp only [map_add, Polynomial.map_add, hf, hg]
    | mul_X f o hf =>
      simp only [map_mul, Polynomial.map_mul, hf, MvPolynomial.map_X, MvPolynomial.eval₂Hom_X']
      congr 1
      cases o with
      | none => simp [w889255, w153652]
      | some b => by_cases h : b = a <;> simp [w889255, w153652, h]
  have hQ := congrArg (MvPolynomial.eval₂Hom Polynomial.C w153652) (hH τ₀)
  rw [← hψ, ← MvPolynomial.map_map, ← key,
    w409834 _ _ _ a w153652 rfl fun b => rfl] at hQ
  have w295639 : (Q.map (algebraMap B ℂ)).Monic := by
    rw [← hQ]
    exact Polynomial.monic_prod_of_monic _ _ fun e _ => Polynomial.monic_X_sub_C _
  have w544475 : Q.Monic := Polynomial.monic_of_injective Subtype.val_injective w295639
  have w432456 : (Q.map (algebraMap B ℂ)).eval (Ξ a τ₀) = 0 := by
    rw [← hQ, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (i := Equiv.refl _) ?_ (by simp)
    refine Finset.mem_filter.2 ⟨?_, 1, fun b => one_smul _ b⟩
    convert Finset.mem_univ (Equiv.refl (Fin 2 → ZMod p))
  have w552476 : IsIntegral B (Ξ a τ₀) := ⟨Q, w544475, by rw [← Polynomial.eval_map]; exact w432456⟩
  obtain ⟨P, w022361, hP⟩ : IsIntegral R (Ξ a τ₀) := isIntegral_trans _ w552476
  let eT : T ≃+* R := T.equivMapOfInjective ιM hinj
  have w967371 : ιM y = Ξ a τ₀ := by simp only [hy, Ξ, ha, ↓reduceIte]
  have hint : IsIntegral T y := by
    refine ⟨P.map (eT.symm : R →+* T), w022361.map _, hinj ?_⟩
    rw [Polynomial.hom_eval₂, map_zero, w967371, Polynomial.eval₂_map, ← hP]
    congr 1
    ext x
    change ιM ((eT.symm x : T) : M) = (x : ℂ)
    rw [← Subring.coe_equivMapOfInjective_apply T ιM hinj, RingEquiv.apply_symm_apply]
  exact w159931.mem_of_integral hint

private lemma w347967 {M : Type} [Field M] [NumberField M] {p : ℕ}
    {w' : HeightOneSpectrum (𝓞 M)} (hw' : ((6 * p : ℕ) : 𝓞 M) ∉ w'.asIdeal) {n : ℕ}
    (hn : n ∣ 6 * p) : w'.valuation M (n : M) = 1 := by
  obtain ⟨k, hk⟩ := hn
  rw [← map_natCast (algebraMap (𝓞 M) M), HeightOneSpectrum.valuation_eq_one_iff_notMem]
  intro h
  exact hw' (by rw [hk, Nat.cast_mul]; exact w'.asIdeal.mul_mem_right _ h)

private lemma w256518 {x : ℤᵐ⁰} (h : x ^ 12 = 1) : x = 1 := by
  rcases lt_trichotomy x 1 with hx | hx | hx
  · exact absurd h (pow_lt_one₀ zero_le hx (by norm_num)).ne
  · exact hx
  · exact absurd h (one_lt_pow' hx (by norm_num)).ne'

theorem w214912 (hT : w434199) {M : Type} [Field M] [NumberField M]
    (ιM : M →+* ℂ) (p : ℕ) [Fact p.Prime] (hp : 7 ≤ p) (w' : HeightOneSpectrum (𝓞 M))
    (hw' : ((6 * p : ℕ) : 𝓞 M) ∉ w'.asIdeal) (τ₀ : ℍ) (j₀ : M) (w095346 : ιM j₀ = w949631 τ₀)
    (w259817 : w'.valuation M j₀ = 1) (w725855 : w'.valuation M (j₀ - 1728) = 1)
    (Ξ : (Fin 2 → ZMod p) → M) (w943557 : ∀ v, v ≠ 0 → ιM (Ξ v) = w258430 0 p * w709496 0 p v τ₀)
    (a b : Fin 2 → ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hab' : a ≠ -b) :
    w'.valuation M (Ξ a - Ξ b) = 1 := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hinj : Function.Injective ιM := ιM.injective
  have w538026 : w'.valuation M ((12 * p : ℕ) : M) = 1 := by
    rw [show 12 * p = 2 * (6 * p) by ring, Nat.cast_mul, map_mul,
      w347967 hw' (Dvd.dvd.mul_right (by norm_num) p),
      w347967 hw' dvd_rfl, one_mul]
  have hvp : w'.valuation M (p : M) = 1 := w347967 hw' (dvd_mul_left p 6)
  have hj0 : j₀ ≠ 0 := fun h => by simp [h] at w259817
  have hj1 : j₀ - 1728 ≠ 0 := fun h => by simp [h] at w725855
  set c₄ := w235363 τ₀ with w296399
  set c₆ := w325411 τ₀ with w142266
  set Δ := w062041 τ₀ with w162775
  have w513829 : c₄ ^ 3 / Δ = ιM j₀ := by rw [w095346, ← hT.w383786 τ₀]; rfl
  have w421886 : ιM j₀ ≠ 0 := (map_ne_zero ιM).2 hj0
  have hΔ : Δ ≠ 0 := fun h => w421886 (by rw [← w513829, h, div_zero])
  have hc₄ : c₄ ≠ 0 := fun h => w421886 (by rw [← w513829, h]; simp)
  have hrel : 1728 * Δ = c₄ ^ 3 - c₆ ^ 2 := by
    rw [w162775, w062041]; ring
  have hJ' : c₆ ^ 2 / Δ = ιM (j₀ - 1728) := by
    rw [map_sub, ← w513829, map_ofNat, eq_comm, eq_div_iff hΔ, sub_mul, div_mul_cancel₀ _ hΔ]
    linear_combination -hrel
  have w857313 : c₆ ≠ 0 := fun h =>
    (map_ne_zero ιM).2 hj1 (by rw [← hJ', h]; simp)
  set D : M := ((12 * p : ℕ) : M) ^ 12 * j₀ ^ 4 * (j₀ - 1728) ^ 6 with w527052
  have w889214 : w'.valuation M D = 1 := by
    simp only [w527052, map_mul, map_pow, w538026, w259817, w725855, one_pow, one_mul]
  have hD0 : D ≠ 0 := fun h => by simp [h] at w889214
  let U : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → M := fun x => (Ξ x.1 - Ξ x.2) ^ 12 / D
  have w612789 : ∀ x : (Fin 2 → ZMod p) × (Fin 2 → ZMod p), x.1 ≠ 0 → x.2 ≠ 0 →
      ιM (U x) = w579167 p x.1 x.2 τ₀ := by
    intro x h₁ h₂
    have w676863 : ιM D = ((12 * p : ℕ) : ℂ) ^ 12 * (c₄ ^ 3 / Δ) ^ 4 * (c₆ ^ 2 / Δ) ^ 6 := by
      rw [w513829, hJ', w527052]; simp only [map_mul, map_pow, map_natCast]
    have h12 : ((12 * p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
    simp only [U, map_div₀, map_pow, map_sub, w943557 _ h₁, w943557 _ h₂, w676863]
    simp only [w258430, w709496, w579167, Fin.val_zero, zero_add, pow_one]
    rw [← w296399, ← w142266, ← w162775]
    field_simp
  have w065777 : ∀ v, v ≠ 0 → w'.valuation M (Ξ v) ≤ 1 := fun v w573381 =>
    w060738 hT ιM p w' τ₀ j₀ w095346 w259817.le w573381 (Ξ v) (w943557 v w573381)
  have hint : ∀ x : (Fin 2 → ZMod p) × (Fin 2 → ZMod p), x.1 ≠ 0 → x.2 ≠ 0 →
      w'.valuation M (U x) ≤ 1 := by
    intro x h₁ h₂
    simp only [U, map_div₀, map_pow, w889214, div_one]
    refine pow_le_one' ((w'.valuation M).map_sub _ _ |>.trans (max_le (w065777 _ h₁) (w065777 _ h₂))) _
  obtain ⟨s, k, m, c, y, w994966, hk, hs, -, hy, w924030, w728137⟩ :=
    w926382 hT.symmetric hT.w084097 p a b ha hb hab hab'
  set u : M := (∏ x ∈ s, (p : M) ^ 24 * U x) ^ k with hu
  have w382336 : ιM u = c := by
    rw [← w728137 τ₀, hu, map_pow, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun x hx => ?_
    rw [map_mul, map_pow, map_natCast]
    exact congrArg _ (w612789 x (hs x hx).1 (hs x hx).2.1)
  have hc0 : c ≠ 0 := by
    intro h
    have hp' : ((p : ℂ) ^ m) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp0)
    exact hp' (by rw [← w924030, h, zero_mul])
  have hu0 : u ≠ 0 := fun h => hc0 (by rw [← w382336, h, map_zero])
  set y' : M := (p : M) ^ m / u with w197665
  have w419837 : ιM y' = y := by
    rw [w197665, map_div₀, map_pow, map_natCast, w382336, ← w924030]
    field_simp
  have w929076 : IsIntegral ℤ y' :=
    (isIntegral_algHom_iff ιM.toIntAlgHom hinj).1 (w419837 ▸ w778250 hy)
  have w656973 : w'.valuation M y' ≤ 1 := w'.valuation_le_one (⟨y', w929076⟩ : 𝓞 M)
  have huy : u * y' = (p : M) ^ m := by rw [w197665, mul_div_cancel₀ _ hu0]
  have w112245 : 1 ≤ w'.valuation M u := by
    refine not_lt.1 fun hlt => ?_
    have h := congrArg (w'.valuation M) huy
    rw [map_mul, map_pow (w'.valuation M) (p : M) m, hvp, one_pow] at h
    exact (mul_lt_one_of_lt_of_le hlt w656973).ne h
  have hvu : w'.valuation M u = (∏ x ∈ s, w'.valuation M (U x)) ^ k := by
    rw [hu, map_pow, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [map_mul, map_pow, hvp, one_pow, one_mul]
  have w771119 : w'.valuation M (U (a, b)) = 1 := by
    refine le_antisymm (hint (a, b) ha hb) (not_lt.1 fun hlt => ?_)
    have hlt' : ∏ x ∈ s, w'.valuation M (U x) < 1 := by
      rw [← Finset.mul_prod_erase s _ w994966]
      refine mul_lt_one_of_lt_of_le hlt (Finset.prod_le_one fun x hx => ?_)
      have hxs := hs x (Finset.mem_of_mem_erase hx)
      exact hint x hxs.1 hxs.2.1
    have h := pow_lt_one₀ zero_le hlt' hk.ne'
    rw [← hvu] at h
    exact absurd w112245 (not_le.2 h)
  have w462571 : (Ξ a - Ξ b) ^ 12 = U (a, b) * D := by
    simp only [U]
    rw [div_mul_cancel₀ _ hD0]
  have h12 : w'.valuation M (Ξ a - Ξ b) ^ 12 = 1 := by
    rw [← map_pow, w462571, map_mul, w771119, w889214, one_mul]
  exact w256518 h12

end w387988
