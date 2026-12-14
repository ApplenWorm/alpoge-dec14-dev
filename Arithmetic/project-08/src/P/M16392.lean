module
public import P.M89225
public import P.M07843

@[expose] public section

namespace w439130.v262029.v131027

open w387988 IsDedekindDomain NumberField Matrix
open scoped Classical

namespace w907703

theorem w659062 {F : Type} [Field F] (W : WeierstrassCurve F)
    (σ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (T : w316265 W) :
    w465311 W (σ * τ) T = w465311 W σ (w465311 W τ T) := by
  simp only [w465311]
  rw [WeierstrassCurve.Affine.Point.map_map]
  rfl

theorem w153405 {V : Type*} [AddCommGroup V] {p : ℕ} (e : (Fin 2 → ZMod p) →+ V)
    (a : Fin 2 → ZMod p) : p • e a = 0 := by
  rw [← map_nsmul]
  have h : p • a = 0 := by
    ext i
    simp
  rw [h, map_zero]

theorem w251996 {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ)
    (L : IntermediateField F (AlgebraicClosure F))
    (hL : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, σ ∈ L.fixingSubgroup →
      ∀ T : w316265 W, p • T = 0 → w465311 W σ T = T)
    (T : w316265 (W.baseChange L)) (σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L)
    (hT : p • T = 0) : w465311 (W.baseChange L) σ T = T := by
  have : Algebra.IsAlgebraic L (AlgebraicClosure F) := Algebra.IsAlgebraic.tower_top (K := F) L
  have : IsAlgClosure L (AlgebraicClosure F) := ⟨inferInstance, inferInstance⟩
  let φ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure F :=
    IsAlgClosure.equiv L (AlgebraicClosure L) (AlgebraicClosure F)
  let w575776 : AlgebraicClosure F ≃ₐ[L] AlgebraicClosure F := (φ.symm.trans σ).trans φ
  have hτ : w575776.restrictScalars F ∈ L.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact w575776.commutes ⟨x, hx⟩
  let Φ := WeierstrassCurve.Affine.Point.map (W' := W.baseChange L)
    (φ : AlgebraicClosure L →ₐ[L] AlgebraicClosure F)
  have key : Φ (w465311 _ σ T) = w465311 W (w575776.restrictScalars F) (Φ T) := by
    cases T with
    | zero => rfl
    | some x y h =>
      simp only [Φ, w465311, WeierstrassCurve.Affine.Point.map_some]
      congr 1 <;> simp [w575776]
  apply WeierstrassCurve.Affine.Point.map_injective (W' := W.baseChange L)
    (f := (φ : AlgebraicClosure L →ₐ[L] AlgebraicClosure F))
  change Φ _ = Φ T
  rw [key]
  have h := map_nsmul Φ p T
  rw [hT, map_zero] at h
  exact hL _ hτ (Φ T) h.symm

theorem w002582 {p : ℕ} {A B : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (h : ∀ v, v ᵥ* A = v ᵥ* B) : A = B := by
  ext i j
  simpa using congrFun (h (Pi.single i 1)) j

theorem w657395 {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1) (w194282 : w190013)
    {V : Type*} [AddCommGroup V] (e₁ e₂ : (Fin 2 → ZMod p) →+ V)
    (h₁ : Function.Injective e₁) (h₂ : Function.Injective e₂)
    (h₁₂ : ∀ b, ∃ a, e₂ b = e₁ a) (h₂₁ : ∀ a, ∃ b, e₁ a = e₂ b)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (w513829 : w903213 J) (f : V →+ V) (s : ℤˣ)
    (hf : ∀ a b, f (e₁ a) = e₁ b → f (e₁ (a ᵥ* J)) = (s : ℤ) • e₁ (b ᵥ* J))
    (g : Matrix (Fin 2) (Fin 2) (ZMod p)) (hg : ∀ b, f (e₂ b) = e₂ (b ᵥ* g)) (w557112 : g.det = 1)
    (w570746 : ∀ a, f (f (f (e₁ a))) = e₁ a) (a : Fin 2 → ZMod p) : f (e₁ a) = e₁ a := by
  choose w590184 w038721 using h₁₂
  let χ₀ : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
    AddMonoidHom.mk' w590184 (fun b b' => h₁ (by rw [map_add, ← w038721, ← w038721, ← w038721, map_add]))
  have hχ₀ : ∀ b, e₂ b = e₁ (χ₀ b) := w038721
  have hbij : Function.Bijective (χ₀.toZModLinearMap p) := by
    refine ⟨fun b b' h => h₂ ?_, fun a => ?_⟩
    · rw [hχ₀, hχ₀]
      exact congrArg e₁ h
    · obtain ⟨b, hb⟩ := h₂₁ a
      exact ⟨b, h₁ (by rw [hb]; exact (hχ₀ b).symm)⟩
  let χ := LinearEquiv.ofBijective (χ₀.toZModLinearMap p) hbij
  have hχ : ∀ b, e₂ b = e₁ (χ b) := hχ₀
  let m : (Fin 2 → ZMod p) →ₗ[ZMod p] (Fin 2 → ZMod p) :=
    χ.toLinearMap ∘ₗ Matrix.toLin' gᵀ ∘ₗ χ.symm.toLinearMap
  let M := (LinearMap.toMatrix' m)ᵀ
  have hmM : ∀ a, a ᵥ* M = m a := fun a => by
    simp only [M, Matrix.vecMul_transpose, LinearMap.toMatrix'_mulVec]
  have hM : ∀ a, f (e₁ a) = e₁ (a ᵥ* M) := by
    intro a
    have h1 : e₁ a = e₂ (χ.symm a) := by rw [hχ, LinearEquiv.apply_symm_apply]
    rw [h1, hg, hχ, hmM]
    simp [m, Matrix.mulVec_transpose]
  have w584815 : M.det = 1 := by
    rw [Matrix.det_transpose, LinearMap.det_toMatrix']
    simp only [m]
    rw [LinearMap.det_conj, LinearMap.det_toLin', Matrix.det_transpose, w557112]
  have w046710 : M ^ 3 = 1 := by
    refine w002582 fun v => h₁ ?_
    rw [Matrix.vecMul_one, pow_three', ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, ← hM, ← hM,
      ← hM, w570746]
  have hcomm : M * J = J * M ∨ M * J = -(J * M) := by
    have key : ∀ v, v ᵥ* (J * M) = (s : ℤ) • v ᵥ* (M * J) := by
      intro v
      apply h₁
      rw [map_zsmul, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, ← hM]
      exact hf v _ (hM v)
    rcases Int.units_eq_one_or s with rfl | rfl
    · left
      exact (w002582 fun v => by simpa using key v).symm
    · right
      refine w002582 fun v => ?_
      have := key v
      simp only [Units.val_neg, Units.val_one, neg_smul, one_smul] at this
      rw [Matrix.vecMul_neg, this, neg_neg]
  have h1 := w194282 p hp3 J M w513829 w584815 hcomm w046710
  rw [hM, h1, Matrix.vecMul_one]

theorem w381668 (p : ℕ) [Fact p.Prime] :
    IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p) : ℂ) p := by
  refine ⟨?_, fun l hl => ?_⟩
  · rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  · rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one,
      ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at hl
    exact (ZMod.natCast_eq_zero_iff l p).mp (ZMod.injective_stdAddChar hl)

theorem w466368 {R : Type*} [CommRing R] [IsDomain R] (P : Ideal R) {p : ℕ}
    [hp : Fact p.Prime] (hpP : (p : R) ∉ P) {ζ : R} (hζ : IsPrimitiveRoot ζ p) (k : ℕ)
    (h : ζ ^ k - ζ ∈ P) : ζ ^ k = ζ := by
  by_contra w713276
  have w637320 : ζ ^ (p - 1) * ζ = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel hp.out.one_lt.le, hζ.pow_eq_one]
  have hnd : ¬ p ∣ k + (p - 1) := by
    rintro ⟨q, hq⟩
    apply w713276
    calc ζ ^ k = ζ ^ k * (ζ ^ (p - 1) * ζ) := by rw [w637320, mul_one]
      _ = ζ ^ (k + (p - 1)) * ζ := by rw [pow_add]; ring
      _ = ζ := by rw [hq, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  have hμ : IsPrimitiveRoot (ζ ^ (k + (p - 1))) p :=
    hζ.pow_of_coprime _ ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hnd).symm
  have w728137 : (p : R) = ∏ ν ∈ primitiveRoots p R, (1 - ν) := by
    have := congrArg (Polynomial.eval 1) (Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hμ)
    rw [Polynomial.eval_one_cyclotomic_prime, Polynomial.eval_prod] at this
    simpa using this
  have hdvd : (1 - ζ ^ (k + (p - 1))) ∣ (p : R) :=
    w728137 ▸ Finset.dvd_prod_of_mem _ ((mem_primitiveRoots hp.out.pos).2 hμ)
  have hmem : 1 - ζ ^ (k + (p - 1)) ∈ P := by
    have h2 : 1 - ζ ^ (k + (p - 1)) = -(ζ ^ (p - 1) * (ζ ^ k - ζ)) := by
      rw [pow_add, mul_sub, mul_comm (ζ ^ (p - 1)) ζ, mul_comm ζ, w637320]
      ring
    rw [h2]
    exact P.neg_mem_iff.mpr (P.mul_mem_left _ h)
  exact hpP (P.mem_of_dvd hdvd hmem)

theorem w850064 {p : ℕ} {t : ZMod p} {g : Matrix (Fin 2) (Fin 2) (ZMod p)} (w557112 : g.det = 1)
    (h : ∀ a : Fin 2 → ZMod p, ![a 0, t * a 1] ᵥ* g = a) : t = 1 := by
  have h0 := congrFun (h ![1, 0]) 0
  have h1 := congrFun (h ![1, 0]) 1
  have h2 := congrFun (h ![0, 1]) 1
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h0 h1 h2
  rw [Matrix.det_fin_two] at w557112
  linear_combination (-t) * w557112 + h2 + (t * g 1 1) * h0 - (t * g 1 0) * h1

theorem w208300 {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (p : ℕ)
    (hw : w.valuation F (6 * p : F) = 1) : (p : 𝓞 F) ∉ w.asIdeal := by
  intro hmem
  have h1 : w.valuation F (algebraMap (𝓞 F) F p) < 1 := (w.valuation_lt_one_iff_mem _).2 hmem
  have w911673 : w.valuation F (algebraMap (𝓞 F) F 6) ≤ 1 := w.valuation_le_one _
  simp only [map_natCast, map_ofNat] at h1 w911673
  rw [map_mul] at hw
  have : w.valuation F 6 * w.valuation F p < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_left' w911673) h1
  exact this.ne hw

theorem w724615 {p : ℕ} (hp : p.Prime) (w796932 : 20 ≤ p) (hp3 : p % 3 = 1) :
    ∃ n, w629690 p n 17 10 := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have w376869 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  have w299581 : p % 3 = 2 ∧ 17 = 1 ∧ 10 = 2 ∨ p % 3 = 1 ∧ 17 = 17 ∧ 10 = 10 := Or.inr ⟨hp3, rfl, rfl⟩
  rcases w376869 with h | h | h | h
  · exact ⟨7, by norm_num, Nat.dvd_of_mod_eq_zero (by omega), w299581⟩
  · exact ⟨13, by norm_num, Nat.dvd_of_mod_eq_zero (by omega), w299581⟩
  · exact ⟨19, by norm_num, Nat.dvd_of_mod_eq_zero (by omega), w299581⟩
  · exact ⟨1, by norm_num, Nat.dvd_of_mod_eq_zero (by omega), w299581⟩

theorem w427085 {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0)
    (ι : AlgebraicClosure F →+* ℂ) :
    ι (algebraMap F _ W.c₄) ^ 3 ≠ ι (algebraMap F _ W.c₆) ^ 2 := by
  intro h
  have h2 : ι (algebraMap F _ (W.c₄ ^ 3 - W.c₆ ^ 2)) = 0 := by
    rw [map_sub, map_sub, map_pow, map_pow, map_pow, map_pow, h, sub_self]
  rw [← W.c_relation, map_eq_zero, map_eq_zero] at h2
  exact hΔ ((mul_eq_zero.mp h2).resolve_left (by norm_num))

end w907703


open w907703 in
theorem w287735 : w907703 := by
  intro hD w736504 w194282 w148780 w962825 w577424 hMod F _ _ W p hΔ hp w796932 hN hp3 w hw hj
  have w618006 : Fact p.Prime := ⟨hp⟩
  obtain ⟨L, w950324, w893253, w999046⟩ := w736504 F W p hΔ (by omega)
  have : NumberField L := NumberField.of_module_finite F L
  obtain ⟨n, hn⟩ := w724615 hp w796932 hp3
  obtain ⟨κ, hκ⟩ := w962825 n hn.1
  obtain ⟨ρ, hρ⟩ := w577424 p (by omega)
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure F) := Algebra.IsAlgebraic.trans ℚ F _
  obtain ⟨ι⟩ : Nonempty (AlgebraicClosure F →+* ℂ) := inferInstance
  obtain ⟨τ, μ, -, w245098, -⟩ := hMod _ _ (w427085 W hΔ ι)
  obtain ⟨e₂, w089370, ζ, he₂, -, w278978, hact⟩ := w148780 F W p n 17 10 κ ρ ι τ μ hΔ w796932 hn hκ hρ w245098
  obtain ⟨e₁, J, he₁, w513829, hnorm⟩ := hN
  have hζ : IsPrimitiveRoot ζ p := by
    have hc := w381668 p
    rw [← w278978] at hc
    exact (IsPrimitiveRoot.map_iff_of_injective ι.injective).mp hc
  have w182881 : ∀ σ ∈ L.fixingSubgroup, σ ζ = ζ := by
    intro σ hσ
    obtain ⟨t, g, w445839, w789497, -⟩ := hact σ
    have w789389 : ∀ a, ![a 0, t * a 1] ᵥ* g.1 = a := fun a =>
      he₂.1 (by rw [← w789497]; exact (w999046 σ).1 hσ _ (w153405 e₂ a))
    rw [w445839, w850064 g.2 w789389, ZMod.val_one, pow_one]
  have w901455 : ζ ∈ L := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup L]
    exact fun σ => w182881 σ.1 σ.2
  have w104348 : IsPrimitiveRoot (⟨ζ, w901455⟩ : L) p :=
    (IsPrimitiveRoot.map_iff_of_injective (f := L.val) Subtype.val_injective).mp hζ
  have := w.isMaximal
  obtain ⟨⟨P, hP, w106157⟩⟩ := (inferInstance : Nonempty (w.asIdeal.primesOver (𝓞 L)))
  let w' : HeightOneSpectrum (𝓞 L) := ⟨P, hP, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot P⟩
  have w563765 : w'.asIdeal.under (𝓞 F) = w.asIdeal := w106157.over.symm
  have hpP : ((p : ℕ) : 𝓞 L) ∉ w'.asIdeal := fun hmem =>
    w208300 w p hw (w563765 ▸ Ideal.mem_comap.mpr (by simpa using hmem))
  let G := L ≃ₐ[F] L
  have hcard := Ideal.card_inertia_eq_ramificationIdxIn (G := G) w.asIdeal w'.asIdeal
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx w.asIdeal w'.asIdeal G] at hcard
  have w166399 : ¬ 3 ∣ w'.asIdeal.ramificationIdx (𝓞 F) := by
    intro h3
    rw [← hcard] at h3
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 3 h3
    have hx3 : orderOf (x : G) = 3 := by rw [Subgroup.orderOf_coe, hx]
    obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := L)
      (E := AlgebraicClosure F) x.1
    obtain ⟨t, g, w445839, w789497, -⟩ := hact σ
    have hz : x.1 • w104348.toInteger - w104348.toInteger ∈ w'.asIdeal := Ideal.mem_inertia.mp x.2 _
    have hzt : x.1 • w104348.toInteger = w104348.toInteger ^ t.val := by
      apply RingOfIntegers.coe_injective
      apply Subtype.val_injective
      rw [← hσ]
      change ((AlgEquiv.restrictNormalHom L σ (⟨ζ, w901455⟩ : L) : L) : AlgebraicClosure F) = _
      rw [AlgEquiv.restrictNormalHom_apply]
      exact w445839
    rw [hzt] at hz
    have ht : t = 1 := by
      have h := w466368 w'.asIdeal hpP w104348.toInteger_isPrimitiveRoot t.val hz
      have h' := w104348.toInteger_isPrimitiveRoot.pow_inj (ZMod.val_lt t) hp.one_lt
        (h.trans (pow_one _).symm)
      exact ZMod.val_injective p (by rw [h', ZMod.val_one])
    subst ht
    have hg : ∀ b, w465311 W σ (e₂ b) = e₂ (b ᵥ* g.1) := fun b => by
      rw [w789497]
      congr 2
      ext i
      fin_cases i <;> simp
    have w643469 : σ ^ 3 ∈ L.fixingSubgroup := by
      rw [← IntermediateField.restrictNormalHom_ker, MonoidHom.mem_ker, map_pow, hσ, ← hx3,
        pow_orderOf_eq_one]
    have w570746 : ∀ a, w465311 W σ (w465311 W σ (w465311 W σ (e₁ a))) = e₁ a := fun a => by
      rw [← w659062, ← w659062, ← pow_three']
      exact (w999046 _).1 w643469 _ (w153405 e₁ a)
    obtain ⟨s, hs⟩ := hnorm σ
    have hfix := w657395 hp3 w194282 e₁ e₂ he₁.1 he₂.1
      (fun b => by obtain ⟨a, ha⟩ := he₁.2 _ (w153405 e₂ b); exact ⟨a, ha.symm⟩)
      (fun a => by obtain ⟨b, hb⟩ := he₂.2 _ (w153405 e₁ a); exact ⟨b, hb.symm⟩)
      J w513829 (w465311 W σ) s hs g.1 hg g.2 w570746
    have w519287 : σ ∈ L.fixingSubgroup := (w999046 σ).2 fun T hT => by
      obtain ⟨a, rfl⟩ := he₁.2 T hT
      exact hfix a
    rw [← IntermediateField.restrictNormalHom_ker, MonoidHom.mem_ker, hσ] at w519287
    rw [w519287, orderOf_one] at hx3
    exact absurd hx3 (by norm_num)
  have w953168 : w'.asIdeal.LiesOver w.asIdeal := w106157
  have w701094 : (W.baseChange L).Δ = algebraMap F L W.Δ := by simp [WeierstrassCurve.baseChange]
  have w005394 : w420111 (W.baseChange L) = algebraMap F L (w420111 W) := by
    simp [w420111, WeierstrassCurve.baseChange, map_div₀]
  have w596092 : w'.valuation L (6 * p : L) = 1 := by
    have h := HeightOneSpectrum.valuation_liesOver (A := 𝓞 F) (K := F) (B := 𝓞 L) L w w'
      (6 * p : F)
    rw [hw, one_pow, map_mul, map_natCast, map_ofNat] at h
    exact h.symm
  have h3 := hD L (W.baseChange L) p (by rw [w701094]; exact (map_ne_zero _).2 hΔ) hp (by omega)
    (w251996 W p L fun σ hσ => (w999046 σ).1 hσ) w' w596092
    (by rw [w005394, w696447.w134930 w w' _ w563765]; exact mul_nonneg (by positivity) hj)
  rw [w701094, w696447.w134930 w w' _ w563765] at h3
  exact (Int.prime_three.dvd_or_dvd h3).resolve_left fun h => w166399 (Int.natCast_dvd_natCast.mp h)

end w439130.v262029.v131027
