module
public import P.M69478

@[expose] public section

namespace w439130.v262029.v131027

open w351061 w387988 Matrix
open scoped MatrixGroups Classical

namespace w412279

variable {p : ℕ} [Fact p.Prime]

theorem w804761 (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (n g : SL(2, ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ) : w849359 ρ n (w849359 ρ g φ) = w849359 ρ (n * g) φ := by
  funext x
  simp only [w849359, map_mul, Matrix.mul_apply, Finset.prod_univ_sum, Fintype.piFinset_univ,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

theorem w978911 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {a b : SL(2, ZMod p)}
    (ha : a ∈ w808351 J) (hb : b ∈ w808351 J) : a * b ∈ w808351 J := by
  simp only [w808351, Finset.mem_filter, Finset.mem_univ, true_and,
    Matrix.SpecialLinearGroup.coe_mul] at *
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · left; rw [Matrix.mul_assoc, hb, ← Matrix.mul_assoc, ha, Matrix.mul_assoc]
  · right; rw [Matrix.mul_assoc, hb, Matrix.mul_neg, ← Matrix.mul_assoc, ha, Matrix.mul_assoc]
  · right; rw [Matrix.mul_assoc, hb, ← Matrix.mul_assoc, ha, Matrix.neg_mul, Matrix.mul_assoc]
  · left; rw [Matrix.mul_assoc, hb, Matrix.mul_neg, ← Matrix.mul_assoc, ha, Matrix.neg_mul, neg_neg,
      Matrix.mul_assoc]

theorem w568815 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {a : SL(2, ZMod p)}
    (ha : a ∈ w808351 J) : a⁻¹ ∈ w808351 J := by
  have h1 : (a⁻¹ : SL(2, ZMod p)).1 * a.1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  have h2 : a.1 * (a⁻¹ : SL(2, ZMod p)).1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  simp only [w808351, Finset.mem_filter, Finset.mem_univ, true_and] at *
  have e1 : (a⁻¹ : SL(2, ZMod p)).1 * J = (a⁻¹ : SL(2, ZMod p)).1 * (J * a.1) * (a⁻¹ : SL(2, ZMod p)).1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one]
  rcases ha with ha | ha
  · left
    rw [e1, ← ha, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  · right
    rw [e1, neg_eq_iff_eq_neg.mp ha.symm, Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, h1,
      Matrix.one_mul]

theorem w377434 {M : Type*} [AddCommMonoid M] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {g : SL(2, ZMod p)} (hg : g ∈ w808351 J) (h : SL(2, ZMod p) → M) :
    ∑ n ∈ w808351 J, h (n * g) = ∑ n ∈ w808351 J, h n :=
  Finset.sum_nbij' (fun n => n * g) (fun n => n * g⁻¹)
    (fun _ hn => w978911 hn hg)
    (fun _ hn => w978911 hn (w568815 hg))
    (fun n _ => by simp [mul_assoc]) (fun n _ => by simp [mul_assoc]) (fun _ _ => rfl)


theorem w702598 {M : Type*} [AddCommGroup M] (e : (Fin 2 → ZMod p) →+ M)
    (he : Function.Injective e) (A : M →+ M) (g J : Matrix (Fin 2) (Fin 2) (ZMod p)) (s : ℤˣ)
    (hg : ∀ u, A (e u) = e (u ᵥ* g)) (w513829 : ∀ u, A (e (u ᵥ* J)) = (s : ℤ) • e ((u ᵥ* g) ᵥ* J)) :
    g * J = J * g ∨ g * J = -(J * g) := by
  have key : J * g = (s : ℤ) • (g * J) := by
    refine Matrix.ext_of_single_vecMul fun i => ?_
    have h := w513829 (Pi.single i 1)
    rw [hg, ← map_zsmul] at h
    rw [← Matrix.vecMul_vecMul, he h, Matrix.vecMul_vecMul, Matrix.vecMul_smul]
  rcases Int.units_eq_one_or s with rfl | rfl
  · left; simpa using key.symm
  · right; simp only [Units.val_neg, Units.val_one, neg_smul, one_smul] at key; rw [key, neg_neg]

theorem w436216 {J P Q : Matrix (Fin 2) (Fin 2) (ZMod p)} (hPQ : P * Q = 1) (w513829 : w903213 J) :
    w903213 (Q * J * P) := by
  have w557112 : (Q * J * P).det = J.det := by
    rw [Matrix.det_mul, Matrix.det_mul, mul_comm, ← mul_assoc, ← Matrix.det_mul, hPQ, Matrix.det_one,
      one_mul]
  refine ⟨?_, fun a => w557112 ▸ w513829.2 a⟩
  rw [Matrix.trace_mul_cycle, hPQ, Matrix.one_mul]
  exact w513829.1

theorem w590591 {M : Type*} [AddCommGroup M] (e e₀ : (Fin 2 → ZMod p) →+ M)
    (he : Function.Injective e) (he₀ : Function.Injective e₀) (hr : ∀ a, e₀ a ∈ e.range) :
    ∃ φ : (Fin 2 → ZMod p) ≃ₗ[ZMod p] (Fin 2 → ZMod p), ∀ a, e₀ a = e (φ a) := by
  choose φ hφ using hr
  let ψ : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) := AddMonoidHom.mk' φ fun a b => he (by
    rw [map_add, hφ, hφ, hφ, map_add])
  have hinj : Function.Injective (ψ.toZModLinearMap p) := fun a b hab => he₀ (by
    rw [← hφ, ← hφ]; exact congrArg e hab)
  exact ⟨LinearEquiv.ofInjectiveEndo _ hinj, fun a => (hφ a).symm⟩

theorem w895940 {K : Type*} [Field K] (ι : K →+* ℂ) (ζ : K)
    (hζ : ι ζ = ZMod.stdAddChar (1 : ZMod p)) : IsPrimitiveRoot ζ p := by
  refine IsPrimitiveRoot.of_map_of_injective (f := ι) ?_ ι.injective
  rw [hζ, ← Int.cast_one, ZMod.stdAddChar_coe, Int.cast_one, mul_one]
  exact Complex.isPrimitiveRoot_exp p (Fact.out : p.Prime).ne_zero

theorem v173119 {K : Type*} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ p) {t : ZMod p}
    (h : ζ = ζ ^ t.val) : t = 1 := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have := hζ.pow_inj (ZMod.val_lt t) hp (by rw [pow_one]; exact h.symm)
  exact (ZMod.val_eq_one hp t).mp this

theorem w752993 {F K : Type*} [Field F] [Field K] [Algebra F K] (ι : K →+* ℂ) (ζ : K)
    (hζ : ι ζ = ZMod.stdAddChar (1 : ZMod p)) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (hρ : w106290 ρ) (g : SL(2, ZMod p)) (x y : ZMod p) :
    ∃ c ∈ IntermediateField.adjoin F {ζ}, ι c = ρ g x y := by
  have hmem := hρ.2.1 g x y
  rw [w012249, ← hζ, ← Set.image_singleton, ← RingHom.map_closure] at hmem
  obtain ⟨d, hd, w746727⟩ := hmem
  have hp : (p : K) ≠ 0 := by
    intro h0
    have : ((p : ℂ)) = 0 := by rw [← map_natCast ι, h0, map_zero]
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) this
  refine ⟨d / (p : K) ^ 2, ?_, ?_⟩
  · refine div_mem ?_ (pow_mem (natCast_mem _ _) _)
    have hle : Subring.closure {ζ} ≤ (IntermediateField.adjoin F {ζ}).toSubalgebra.toSubring :=
      Subring.closure_le.mpr (Set.singleton_subset_iff.mpr (IntermediateField.mem_adjoin_simple_self F ζ))
    exact hle hd
  · have w357838 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    rw [map_div₀, map_pow, map_natCast, w746727]
    field_simp

end w412279

open w412279 in
theorem w919330 : w412279 := by
  intro w309721 F _ _ W p n s k _ κ ρ ι τ μ hΔ w796932 hT hS hW hM hNN
  obtain ⟨e, f, ζ, ⟨he, w270717⟩, hf, hζ, hσ⟩ := w309721 F W p n s k κ ρ ι τ μ hΔ w796932 hT hS hW hM
  obtain ⟨e₀, J₀, ⟨he₀, -⟩, hJ₀, hN⟩ := hNN
  have hr : ∀ a, e₀ a ∈ e.range := fun a => w270717 _ (by
    rw [← map_nsmul, show p • a = 0 from funext fun i => by simp [nsmul_eq_mul], map_zero])
  obtain ⟨φ, hφ⟩ := w590591 e e₀ he he₀ hr
  set P := (LinearMap.toMatrix' (φ : (Fin 2 → ZMod p) →ₗ[ZMod p] (Fin 2 → ZMod p)))ᵀ with w799076
  set Q := (LinearMap.toMatrix' (φ.symm : (Fin 2 → ZMod p) →ₗ[ZMod p] (Fin 2 → ZMod p)))ᵀ with w880091
  have hP : ∀ a, a ᵥ* P = φ a := fun a => by
    rw [w799076, Matrix.vecMul_transpose, LinearMap.toMatrix'_mulVec]; rfl
  have hQ : ∀ a, a ᵥ* Q = φ.symm a := fun a => by
    rw [w880091, Matrix.vecMul_transpose, LinearMap.toMatrix'_mulVec]; rfl
  have hPQ : P * Q = 1 := Matrix.ext_of_single_vecMul fun i => by
    rw [← Matrix.vecMul_vecMul, hP, hQ, φ.symm_apply_apply, Matrix.vecMul_one]
  have hQP : ∀ u, (u ᵥ* Q) ᵥ* P = u := fun u => by rw [hQ, hP, φ.apply_symm_apply]
  have w043025 : ∀ a, e₀ a = e (a ᵥ* P) := fun a => by rw [hP, hφ]
  set J := Q * J₀ * P with w094489
  have w513829 : w903213 J := w436216 hPQ hJ₀
  have hprim : IsPrimitiveRoot ζ p := w895940 ι ζ hζ
  set K := IntermediateField.adjoin F {ζ} with w423438
  choose c w982931 hc using w752993 (F := F) ι ζ hζ ρ hW
  let Z : ((Fin 3 → ZMod p) → AlgebraicClosure F) → (Fin 3 → ZMod p) → AlgebraicClosure F :=
    fun h x => ∑ m ∈ w808351 J, ∑ y, (∏ i, c m (x i) (y i)) * h y
  have w512847 : ∀ h x, ι (Z h x) = ∑ m ∈ w808351 J, w849359 ρ m (fun y => ι (h y)) x := by
    intro h x
    simp only [Z, w849359, map_sum, map_mul, map_prod, hc]
  have hfix : ∀ σ ∈ K.fixingSubgroup, ∀ x, σ (Z f x) = Z f x := by
    intro σ w807033 x
    have w617200 : ∀ a ∈ K, σ a = a := fun a ha => (IntermediateField.mem_fixingSubgroup_iff _ _).mp w807033 a ha
    obtain ⟨t, g, w773971, hg, hfg⟩ := hσ σ
    rw [w617200 ζ (IntermediateField.mem_adjoin_simple_self F ζ)] at w773971
    obtain rfl : t = 1 := v173119 hprim w773971
    have hg' : ∀ u, w465311 W σ (e u) = e (u ᵥ* g.1) := fun u => by
      rw [hg]; congr 2; funext i; fin_cases i <;> simp
    obtain ⟨sg, hsg⟩ := hN σ
    have w149917 : ∀ u, w465311 W σ (e (u ᵥ* J)) = (sg : ℤ) • e ((u ᵥ* g.1) ᵥ* J) := by
      intro u
      have h := hsg (u ᵥ* Q) ((u ᵥ* g.1) ᵥ* Q) (by rw [w043025, w043025, hQP, hQP, hg'])
      rw [w043025, w043025] at h
      simpa only [w094489, ← Matrix.vecMul_vecMul] using h
    have w469849 : g ∈ w808351 J := by
      simp only [w808351, Finset.mem_filter, Finset.mem_univ, true_and]
      exact w702598 e he (w465311 W σ) g.1 J sg hg' w149917
    have w504167 : σ (Z f x) = Z (fun y => σ (f y)) x := by
      simp only [Z, map_sum, map_mul, map_prod]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun y _ => ?_
      congr 1
      exact Finset.prod_congr rfl fun i _ => w617200 _ (w982931 _ _ _)
    apply ι.injective
    rw [w504167, w512847, w512847]
    simp_rw [hfg]
    rw [show (fun y => w849359 ρ g (fun y => ι (f y)) y) = w849359 ρ g (fun y => ι (f y)) from rfl]
    simp_rw [w804761]
    exact w377434 w469849 (fun m => w849359 ρ m (fun y => ι (f y)) x)
  have hmem : ∀ x, Z f x ∈ K := by
    intro x
    rw [← InfiniteGalois.fixedField_fixingSubgroup K]
    exact (IntermediateField.mem_fixedField_iff _ _).mpr fun σ hσ' => hfix σ hσ' x
  have : FiniteDimensional F K :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ)
  refine ⟨J, K, inferInstance, NumberField.of_module_finite F K, inferInstance,
    ι.comp (algebraMap K (AlgebraicClosure F)), fun x => ⟨Z f x, hmem x⟩,
    hprim.intermediateField_adjoin_isCyclotomicExtension F, w513829, fun a => rfl, fun x => ?_⟩
  show ι (Z f x) = _
  rw [w512847]
  simp only [hf, w242384, w849359, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun y _ => ?_
  ring


end w439130.v262029.v131027
