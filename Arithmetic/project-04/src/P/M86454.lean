module
public import P.M90154
public import P.M76744
public import P.M88343
public import P.M98085

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix MvPolynomial
open scoped MatrixGroups

private def w443438 (σ : Type) : Subring (MvPolynomial σ ℂ) where
  carrier := {P | ∀ m, P.coeff m ∈ integralClosure ℤ ℂ}
  mul_mem' {P Q} hP hQ m := by
    classical
    rw [coeff_mul]
    exact Subalgebra.sum_mem _ fun x _ => Subalgebra.mul_mem _ (hP _) (hQ _)
  one_mem' m := by
    classical
    rw [coeff_one]
    split_ifs
    · exact Subalgebra.one_mem _
    · exact Subalgebra.zero_mem _
  add_mem' {P Q} hP hQ m := by
    rw [show (P + Q).coeff m = P.coeff m + Q.coeff m by simp]
    exact Subalgebra.add_mem _ (hP m) (hQ m)
  zero_mem' m := by
    rw [show (0 : MvPolynomial σ ℂ).coeff m = 0 by simp]
    exact Subalgebra.zero_mem _
  neg_mem' {P} hP m := by
    rw [coeff_neg]
    exact Subalgebra.neg_mem _ (hP m)

private theorem w499900 {σ : Type} {c : ℂ} (hc : IsIntegral ℤ c) :
    C c ∈ w443438 σ := fun m => by
  classical
  rw [coeff_C]
  split_ifs
  · exact hc
  · exact Subalgebra.zero_mem _

private theorem w705613 {σ : Type} (i : σ) :
    (X i : MvPolynomial σ ℂ) ∈ w443438 σ := fun m => by
  classical
  rw [coeff_X]
  split_ifs
  · exact Subalgebra.one_mem _
  · exact Subalgebra.zero_mem _

private theorem w177085 {σ τ : Type} {f : σ → MvPolynomial τ ℂ}
    (hf : ∀ i, f i ∈ w443438 τ) {P : MvPolynomial σ ℂ} (hP : P ∈ w443438 σ) :
    bind₁ f P ∈ w443438 τ := by
  rw [P.as_sum, map_sum]
  refine Subring.sum_mem _ fun d _ => ?_
  rw [bind₁_monomial]
  exact Subring.mul_mem _ (w499900 (hP d))
    (Subring.prod_mem _ fun i _ => Subring.pow_mem _ (hf i) _)

private theorem w338136 (l : ℕ) (b : Option (Fin l)) : w893473 l b 1 0 = 0 := by
  cases b <;> simp [w893473]

private theorem w659181 {l : ℕ} (hl : 0 < l) (b : Option (Fin l)) (τ : ℍ) :
    ((w932128 l b τ : ℍ) : ℂ) =
      (((w893473 l b 0 0 : ℤ) : ℂ) * τ + ((w893473 l b 0 1 : ℤ) : ℂ)) /
        ((w893473 l b 1 1 : ℤ) : ℂ) := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  cases b with
  | none =>
    have w588651 : 0 < ((l : ℂ) * τ).im := by simpa using mul_pos hl' τ.im_pos
    simp only [w932128, w893473]
    rw [ofComplex_apply_of_im_pos w588651]
    simp
  | some k =>
    have w588651 : 0 < (((τ : ℂ) + k.val) / l).im := by simpa using div_pos τ.im_pos hl'
    simp only [w932128, w893473]
    rw [ofComplex_apply_of_im_pos w588651]
    simp

private theorem w445066 {l : ℕ} (hl : 0 < l) {τ₀ : ℍ} {A : Matrix (Fin 2) (Fin 2) ℤ}
    {γ : SL(2, ℤ)} {b : Option (Fin l)} (w655964 : A = γ.1 * w893473 l b) (w807303 : w891620 A τ₀ τ₀) :
    γ • w932128 l b τ₀ = τ₀ := by
  set w := w932128 l b τ₀
  have hden : ((γ.1 1 0 : ℤ) : ℂ) * (w : ℂ) + ((γ.1 1 1 : ℤ) : ℂ) ≠ 0 := by
    intro h
    have w588651 := congrArg Complex.im h
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
      add_zero, coe_im, Complex.zero_im] at w588651
    have w754179 : γ.1 1 0 = 0 := by
      have := mul_eq_zero.1 w588651
      rcases this with h0 | h0
      · exact_mod_cast h0
      · exact absurd h0 w.im_pos.ne'
    rw [w754179] at h
    have w206190 : γ.1 1 1 = 0 := by simpa using h
    have w557112 := γ.2
    rw [Matrix.det_fin_two, w754179, w206190] at w557112
    simp at w557112
  have hd : ((w893473 l b 1 1 : ℤ) : ℂ) ≠ 0 := by
    cases b <;> simp [w893473, hl.ne']
  obtain ⟨_, hc⟩ := w807303
  have e : ∀ i j, A i j = ∑ k, γ.1 i k * w893473 l b k j := fun i j => by
    rw [w655964, Matrix.mul_apply]
  simp only [Fin.sum_univ_two] at e
  rw [e 0 0, e 0 1, e 1 0, e 1 1, w338136] at hc
  push_cast at hc
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  rw [div_eq_iff hden, w659181 hl]
  field_simp
  linear_combination hc

theorem w779747 (hT : w434199) {M : Type} [Field M] [NumberField M] (ιM : M →+* ℂ)
    (p l : ℕ) [Fact p.Prime] (hl : l.Prime) (w356582 : 5 ≤ l) (w159769 : l ≠ p)
    (w' : HeightOneSpectrum (𝓞 M)) (w080099 : ((l : 𝓞 M)) ∈ w'.asIdeal) (τ₀ : ℍ)
    (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = l) (w807303 : w891620 A τ₀ τ₀)
    (k : Fin 3) (Ξ : (Fin 2 → ZMod p) → M)
    (w943557 : ∀ v, v ≠ 0 → ιM (Ξ v) = w258430 k p * w709496 k p v τ₀) :
    (∀ v, v ≠ 0 → w'.valuation M (Ξ ((A.map ((↑) : ℤ → ZMod p)).mulVec v) - Ξ v ^ l) < 1) ∨
    (∀ v, v ≠ 0 → w'.valuation M (Ξ ((A.map ((↑) : ℤ → ZMod p)).mulVec v) ^ l -
      Ξ ((l : ZMod p) • v)) < 1) := by
  obtain ⟨γ, b, w655964⟩ := w579501 hl A hA
  have hj : IsIntegral ℤ (w949631 τ₀) := w406443 hT hl hA w807303
  have w881088 : γ • w932128 l b τ₀ = τ₀ := w445066 hl.pos w655964 w807303
  set G : Matrix (Fin 2) (Fin 2) (ZMod p) := A.map ((↑) : ℤ → ZMod p) with hG
  have w987086 : (l : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact w159769 ((Nat.prime_dvd_prime_iff_eq Fact.out hl).1 h).symm
  have w413371 : G.det ≠ 0 := by
    have : G.det = (l : ZMod p) := by
      rw [hG, show A.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix A from rfl,
        ← RingHom.map_det, hA]
      simp
    rw [this]
    exact w987086
  have w405861 : ∀ v, v ≠ 0 → G.mulVec v ≠ 0 := fun v w573381 h => w573381 (eq_zero_of_mulVec_eq_zero w413371 h)
  have hlv : ∀ v : Fin 2 → ZMod p, v ≠ 0 → (l : ZMod p) • v ≠ 0 := fun v w573381 => smul_ne_zero w987086 w573381
  set W : (Fin 2 → ZMod p) → ℂ := fun v => (w258430 k p : ℂ) * w709496 k p v τ₀ with hW
  have w930202 : ∀ v, v ≠ 0 → IsIntegral ℤ (W v) := fun v w573381 =>
    w108503 hT k p hj w573381
  have w813498 : ∀ v, v ≠ 0 → IsIntegral ℤ (Ξ v) := fun v w573381 => by
    have : IsIntegral ℤ (ιM (Ξ v)) := by rw [w943557 v w573381]; exact w930202 v w573381
    exact (isIntegral_algHom_iff ιM.toIntAlgHom ιM.injective).1 this
  let O : (Fin 2 → ZMod p) → 𝓞 M := fun v => if w573381 : v = 0 then 0 else ⟨Ξ v, w813498 v w573381⟩
  have hO : ∀ v, v ≠ 0 → algebraMap (𝓞 M) M (O v) = Ξ v := fun v w573381 => by simp [O, w573381]; rfl
  let φ : 𝓞 M →+* ℂ := ιM.comp (algebraMap (𝓞 M) M)
  have hφ : ∀ v, v ≠ 0 → φ (O v) = W v := fun v w573381 => by
    simp only [φ, RingHom.comp_apply]
    rw [hO v w573381, w943557 v w573381]
  set s := Finset.univ.filter fun a : Fin 2 → ZMod p => a ≠ 0 with hs
  have hmem : ∀ a ∈ s, a ≠ 0 := fun a ha => (Finset.mem_filter.1 ha).2
  have key := w450706 hl w' w080099 s (fun a => O (G.mulVec a)) O
    (fun a => O ((l : ZMod p) • a)) ?_
  · have w107972 : ∀ r : 𝓞 M, r ∈ w'.asIdeal → w'.valuation M (algebraMap (𝓞 M) M r) < 1 := fun r hr =>
      (w'.valuation_lt_one_iff_mem r).2 hr
    have w455385 : ∀ v, v ≠ 0 → v ∈ s := fun v w573381 => Finset.mem_filter.2 ⟨Finset.mem_univ _, w573381⟩
    rcases key with h | h
    · left
      intro v w573381
      have := w107972 _ (h v (w455385 v w573381))
      rwa [map_sub, map_pow, hO _ (w405861 v w573381), hO v w573381] at this
    · right
      intro v w573381
      have := w107972 _ (h v (w455385 v w573381))
      rwa [map_sub, map_pow, hO _ (w405861 v w573381), hO _ (hlv v w573381)] at this
  · intro m
    have w599581 : ¬ l ∣ 6 * p := by
      intro h
      rcases (Nat.Prime.dvd_mul hl).1 h with w911673 | hp
      · have : l ≤ 6 := Nat.le_of_dvd (by norm_num) w911673
        interval_cases l
        · omega
        · norm_num at hl
      · exact w159769 ((Nat.prime_dvd_prime_iff_eq hl Fact.out).1 hp)
    let f : Option (Fin 2 → ZMod p) → MvPolynomial (Fin 2 → ZMod p) ℂ :=
      fun o => o.elim (∑ a ∈ s, X a * C (W (G.mulVec a))) X
    have hf : ∀ o, f o ∈ w443438 _ := by
      rintro (_ | a)
      · exact Subring.sum_mem _ fun a ha => Subring.mul_mem _ (w705613 a)
          (w499900 (w930202 _ (w405861 a (hmem a ha))))
      · exact w705613 a
    have w157548 : IsIntegral ℤ ((bind₁ f (w437322 k p l τ₀)).coeff m / l) := by
      have w308160 : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne_zero
      have hD' : w437322 k p l τ₀ = C (l : ℂ) * (C (l : ℂ)⁻¹ * w437322 k p l τ₀) := by
        rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ w308160, C_1, one_mul]
      have w701051 : C (l : ℂ)⁻¹ * w437322 k p l τ₀ ∈ w443438 _ := fun m' => by
        rw [coeff_C_mul, inv_mul_eq_div]
        exact w666154 hT k p l hl w599581 hj m'
      rw [hD', map_mul, bind₁_C_right, coeff_C_mul, mul_div_cancel_left₀ _ w308160]
      exact w177085 hf w701051 m
    have w121947 : bind₁ f (w437322 k p l τ₀) = 0 - (f none - ∑ a ∈ s, X a * C (W a ^ l)) *
        (f none ^ l - ∑ a ∈ s, X a ^ l * C (W ((l : ZMod p) • a))) := by
      rw [w437322]
      simp only [map_sub, map_mul, map_prod, map_sum, map_pow, bind₁_X_right, bind₁_C_right]
      have w742217 : G = γ.1.map ((↑) : ℤ → ZMod p) * (w893473 l b).map ((↑) : ℤ → ZMod p) := by
        rw [hG, w655964]
        exact Matrix.map_mul (f := Int.castRingHom (ZMod p))
      rw [Finset.prod_eq_zero (Finset.mem_univ b) ?_]
      · simp only [f, Option.elim, W, C_mul, hs]
      · rw [sub_eq_zero]
        simp only [f, Option.elim]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← C_mul]
        congr 2
        have := hT.w958072 k p γ ((w893473 l b).map ((↑) : ℤ → ZMod p) *ᵥ a) (w932128 l b τ₀)
        rw [w881088, Matrix.mulVec_mulVec, ← w742217] at this
        change (w258430 k p : ℂ) * w709496 k p (G *ᵥ a) τ₀ = _
        rw [this]
    change ((∑ a ∈ s, X a * C (O (G *ᵥ a) - O a ^ l)) * ((∑ a ∈ s, X a * C (O (G *ᵥ a))) ^ l -
      ∑ a ∈ s, X a ^ l * C (O ((l : ZMod p) • a)))).coeff m ∈ w'.asIdeal
    have hsub : MvPolynomial.map φ ((∑ a ∈ s, X a * C (O (G *ᵥ a) - O a ^ l)) *
        ((∑ a ∈ s, X a * C (O (G *ᵥ a))) ^ l - ∑ a ∈ s, X a ^ l * C (O ((l : ZMod p) • a)))) =
        -(bind₁ f (w437322 k p l τ₀)) := by
      rw [w121947]
      simp only [map_mul, map_sub, map_sum, map_pow, map_X, map_C, zero_sub, neg_neg]
      have e2 : ∑ x ∈ s, X x * C (φ (O (G *ᵥ x))) = f none := by
        change _ = ∑ a ∈ s, X a * C (W (G *ᵥ a))
        exact Finset.sum_congr rfl fun a ha => by rw [hφ _ (w405861 a (hmem a ha))]
      have e1 : ∑ x ∈ s, X x * (C (φ (O (G *ᵥ x))) - C (φ (O x)) ^ l) =
          f none - ∑ x ∈ s, X x * C (W x) ^ l := by
        rw [← e2, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a ha => by rw [hφ a (hmem a ha), mul_sub]
      have w694113 : ∑ x ∈ s, X x ^ l * C (φ (O ((l : ZMod p) • x))) =
          ∑ a ∈ s, X a ^ l * C (W ((l : ZMod p) • a)) :=
        Finset.sum_congr rfl fun a ha => by rw [hφ _ (hlv a (hmem a ha))]
      rw [e1, e2, w694113]
    set c := ((∑ a ∈ s, X a * C (O (G *ᵥ a) - O a ^ l)) * ((∑ a ∈ s, X a * C (O (G *ᵥ a))) ^ l -
      ∑ a ∈ s, X a ^ l * C (O ((l : ZMod p) • a)))).coeff m with hc
    have hφc : φ c = -(bind₁ f (w437322 k p l τ₀)).coeff m := by
      rw [hc, ← MvPolynomial.coeff_map, hsub, coeff_neg]
    have w308160 : (l : M) ≠ 0 := by exact_mod_cast hl.ne_zero
    have hint : IsIntegral ℤ (algebraMap (𝓞 M) M c / l) := by
      rw [← isIntegral_algHom_iff ιM.toIntAlgHom ιM.injective]
      have : ιM.toIntAlgHom (algebraMap (𝓞 M) M c / l) =
          -((bind₁ f (w437322 k p l τ₀)).coeff m / l) := by
        rw [RingHom.toIntAlgHom_apply, map_div₀, map_natCast, ← neg_div]
        rw [← hφc]
        rfl
      rw [this]
      exact w157548.neg
    let d : 𝓞 M := ⟨algebraMap (𝓞 M) M c / l, hint⟩
    have hd : algebraMap (𝓞 M) M d = algebraMap (𝓞 M) M c / l := rfl
    have w005232 : c = (l : 𝓞 M) * d := by
      apply RingOfIntegers.ext
      change algebraMap (𝓞 M) M c = algebraMap (𝓞 M) M ((l : 𝓞 M) * d)
      rw [map_mul, map_natCast, hd]
      field_simp
    rw [w005232]
    exact Ideal.mul_mem_right _ _ w080099

end w387988
