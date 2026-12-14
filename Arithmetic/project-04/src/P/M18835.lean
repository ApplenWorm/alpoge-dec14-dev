module
public import P.M66912

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

open Height InfinitePlace Finset

private lemma w200043 {K : Type} [Field K] [NumberField K] {ι : Type}
    (x : ι → K) :
    ∏ w : InfinitePlace K, (⨆ i, w (x i)) ^ w.mult = ∏ φ : K →+* ℂ, ⨆ i, ‖φ (x i)‖ := by
  rw [← Finset.prod_fiberwise Finset.univ (fun φ : K →+* ℂ ↦ InfinitePlace.mk φ)]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [← card_filter_mk_eq w, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun φ hφ ↦ ?_
  rw [Finset.mem_filter] at hφ
  simp only [← hφ.2, InfinitePlace.apply]

private lemma w264508 {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (ψ : F →+* ℂ) :
    #{φ : L →+* ℂ | φ.comp (algebraMap F L) = ψ} = finrank F L := by
  let : Algebra F ℂ := ψ.toAlgebra
  let e : {φ : L →+* ℂ // φ.comp (algebraMap F L) = ψ} ≃ (L →ₐ[F] ℂ) :=
    { toFun := fun φ ↦
        { φ.1 with
          commutes' := fun a ↦ by
            simp [RingHom.algebraMap_toAlgebra, ← RingHom.congr_fun φ.2 a] }
      invFun := fun σ ↦ ⟨σ.toRingHom, RingHom.ext fun a ↦ by
        simp [RingHom.algebraMap_toAlgebra]⟩
      left_inv := fun φ ↦ rfl
      right_inv := fun σ ↦ rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e]
  convert AlgHom.card F L ℂ

private lemma w264350 {F L : Type} [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] (g : (F →+* ℂ) → ℝ) :
    ∏ φ : L →+* ℂ, g (φ.comp (algebraMap F L)) = (∏ ψ : F →+* ℂ, g ψ) ^ finrank F L := by
  rw [← Finset.prod_fiberwise' Finset.univ (fun φ : L →+* ℂ ↦ φ.comp (algebraMap F L)) g,
    ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun ψ _ ↦ ?_
  rw [Finset.prod_const, w264508]

private lemma w473523 {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]
    (x : ι → 𝓞 K) (hx : x ≠ 0) :
    mulHeight (fun i ↦ (x i : K)) =
      (∏ φ : K →+* ℂ, ⨆ i, ‖φ (x i)‖) / (Ideal.absNorm (Ideal.span (Set.range x)) : ℝ) := by
  have h := absNorm_mul_finprod_finitePlace_eq_one hx
  have hx' : (fun i ↦ (x i : K)) ≠ 0 := fun h0 ↦
    hx (funext fun i ↦ RingOfIntegers.coe_eq_zero_iff.mp (congr_fun h0 i))
  rw [eq_div_iff (left_ne_zero_of_mul_eq_one h), NumberField.mulHeight_eq hx',
    w200043, mul_assoc, mul_comm _ (Ideal.absNorm _ : ℝ), h, mul_one]

private lemma w665678 {F L : Type} [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] {ι : Type} [Fintype ι] (x : ι → 𝓞 F) (hx : x ≠ 0) :
    mulHeight (fun i ↦ algebraMap F L (x i)) = mulHeight (fun i ↦ (x i : F)) ^ finrank F L := by
  let y : ι → 𝓞 L := fun i ↦ algebraMap (𝓞 F) (𝓞 L) (x i)
  have hcoe (i : ι) : (y i : L) = algebraMap F L (x i) := rfl
  have hy : y ≠ 0 := fun h0 ↦ hx (funext fun i ↦ RingOfIntegers.coe_eq_zero_iff.mp
    ((algebraMap F L).injective (by rw [← hcoe, congr_fun h0 i]; simp)))
  have w477261 : Ideal.span (Set.range y) =
      (Ideal.span (Set.range x)).map (algebraMap (𝓞 F) (𝓞 L)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  have w990265 : (fun i ↦ algebraMap F L (x i)) = fun i ↦ (y i : L) := rfl
  have hN : Ideal.absNorm ((Ideal.span (Set.range x)).map (algebraMap (𝓞 F) (𝓞 L))) =
      Ideal.absNorm (Ideal.span (Set.range x)) ^ finrank F L := by
    rw [Ideal.absNorm_algebraMap, IsFractionRing.finrank_eq (𝓞 F) F (𝓞 L) L]
  have hinf : ∏ φ : L →+* ℂ, ⨆ i, ‖φ (y i : L)‖ =
      (∏ φ : F →+* ℂ, ⨆ i, ‖φ (x i)‖) ^ finrank F L := by
    have h := w264350 (F := F) (L := L) (fun ψ ↦ ⨆ i, ‖ψ (x i : F)‖)
    simp only [RingHom.comp_apply] at h
    rw [← h]
    rfl
  rw [w990265, w473523 y hy, w473523 x hx, div_pow, w477261, hN, hinf, Nat.cast_pow]

theorem w465514 {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (x : F) : ht (algebraMap F L x) = ht x := by
  obtain ⟨n, hn, a, ha, -⟩ := exists_nat_ne_zero_exists_integer_mul_eq_and_absNorm_span_eq_pow x
  have hn' : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hx : x = (a : F) / (n : F) := by rw [← ha, mul_div_cancel_left₀ x hn']
  let v : Fin 2 → 𝓞 F := ![a, n]
  have w573381 : v ≠ 0 := fun h0 ↦ hn (by
    have h1 := congr_arg (fun t : 𝓞 F ↦ (t : F)) (congr_fun h0 1)
    simpa [v] using h1)
  have h1 : mulHeight₁ x = mulHeight (fun i ↦ (v i : F)) := by
    rw [hx, mulHeight₁_div_eq_mulHeight]
    congr 1
    ext i
    fin_cases i <;> simp [v]
  have h2 : mulHeight₁ (algebraMap F L x) = mulHeight (fun i ↦ algebraMap F L (v i)) := by
    rw [hx, map_div₀, mulHeight₁_div_eq_mulHeight]
    congr 1
    ext i
    fin_cases i <;> simp [v]
  have hd : finrank ℚ L = finrank ℚ F * finrank F L := (Module.finrank_mul_finrank ℚ F L).symm
  have w718289 : (finrank F L : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := F) (M := L)).ne'
  have w418463 : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).ne'
  simp only [ht, logHeight₁_eq_log_mulHeight₁, h1, h2, w665678 v w573381, Real.log_pow,
    hd, Nat.cast_mul]
  field_simp

end w387988
