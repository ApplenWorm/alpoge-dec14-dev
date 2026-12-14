module
public import P.M84517

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

private def w499429 (N : ℕ) (p : Fin g → ℤ) : Fin g → ℂ :=
  fun j => (((N : ℤ) * p j : ℤ) : ℂ)

private def w670513 (N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (p : Fin g → ℤ)
    (z : Fin g → ℂ) : ℂ :=
  -(Real.pi * I * (w499429 N p ⬝ᵥ τ *ᵥ w499429 N p)) -
    2 * Real.pi * I * (w499429 N p ⬝ᵥ z)

private lemma w892954 (τ : Matrix (Fin g) (Fin g) ℂ) (K : ℕ)
    (p q : Fin g → ℤ) :
    (K : ℂ) • w778996 τ p q =
      w778996 τ (fun j => (K : ℤ) * p j) (fun j => (K : ℤ) * q j) := by
  funext i
  simp only [w778996, Pi.smul_apply, Pi.add_apply, mulVec, dotProduct, smul_eq_mul,
    Int.cast_mul, Int.cast_natCast, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma w111697 (hQ : w940065) {N : ℕ} (hN : N ≠ 0)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (z : Fin g → ℂ) (p q : Fin g → ℤ) :
    w352600 N τ (z + (N : ℂ) • w778996 τ p q) =
      exp (w670513 N τ p z) • w352600 N τ z := by
  funext c
  simp only [w352600, Pi.smul_apply, smul_eq_mul]
  rw [w892954, hQ g N τ z _ _ c hτ]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨∑ j, ((c.1 j : ℕ) : ℤ) * q j - ∑ j, p j * ((c.2 j : ℕ) : ℤ), ?_⟩
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have h1 : ((fun j => (((N : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / N) =
      (w499429 N p ⬝ᵥ z) + ∑ j, (p j : ℂ) * ((c.2 j : ℕ) : ℂ) := by
    simp only [w499429, dotProduct, mul_add, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    field_simp
  have h2 : ((fun j => ((c.1 j : ℕ) : ℂ) / N) ⬝ᵥ fun j => (((N : ℤ) * q j : ℤ) : ℂ)) =
      ∑ j, ((c.1 j : ℕ) : ℂ) * (q j : ℂ) := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    field_simp
  rw [h1, h2, w670513]
  unfold w499429
  push_cast
  ring

private lemma w799062 (R : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ) :
    Differentiable ℂ fun z : Fin g → ℂ => R *ᵥ z + b :=
  (LinearMap.toContinuousLinearMap (Matrix.mulVecLin R)).differentiable.add_const b

private lemma w254899 (hI : w891226) {τ : Matrix (Fin g) (Fin g) ℂ}
    {z z' : Fin g → ℂ} (hτ : w137641 τ) (h : w807951 2 τ τ z z') :
    ∃ p q : Fin g → ℤ, z' = z + ((2 : ℕ) : ℂ) • w778996 τ p q := by
  obtain ⟨p, q, hpq⟩ := hI g τ z z' hτ h
  exact ⟨p, q, by rw [hpq, Nat.cast_ofNat]⟩

theorem w999776 : w920101 := by
  intro hD hV hI hQ hE g τ τ' R b hτ hτ' w031074
  have h2 : (0 : ℕ) < 2 := by norm_num
  have w209487 : 2 ∣ 2 := dvd_refl 2
  have w595136 : (2 : ℕ) ≠ 0 := by norm_num
  choose κ w336326 hκ using w031074
  have hθ : ∀ z, w352600 2 τ z ≠ 0 := fun z => hV g 2 τ z h2 w209487 hτ
  have hcomp : ∀ z c, w304546 2 τ z c ≠ 0 →
      κ z = w304546 2 τ' (R *ᵥ z + b) c / w304546 2 τ z c := by
    intro z c hc
    have h := congrFun (hκ z) c
    simp only [w352600, Pi.smul_apply, smul_eq_mul] at h
    rw [h, mul_div_cancel_right₀ _ hc]
  have hdiff : Differentiable ℂ κ := by
    intro z0
    obtain ⟨c, hc⟩ : ∃ c, w304546 2 τ z0 c ≠ 0 := by
      by_contra h
      push Not at h
      exact hθ z0 (funext h)
    have w000881 : ∀ᶠ z in nhds z0, w304546 2 τ z c ≠ 0 :=
      (hD g 2 τ c hτ z0).continuousAt.eventually_ne hc
    have hnum : DifferentiableAt ℂ (fun z => w304546 2 τ' (R *ᵥ z + b) c) z0 :=
      ((hD g 2 τ' c hτ').comp (w799062 R b)) z0
    have hden : DifferentiableAt ℂ (fun z => w304546 2 τ z c) z0 := hD g 2 τ c hτ z0
    refine (hnum.mul (hden.inv hc)).congr_of_eventuallyEq ?_
    filter_upwards [w000881] with z hz
    rw [hcomp z c hz, div_eq_mul_inv]
    rfl
  have hper : ∀ p q : Fin g → ℤ, ∃ (a : Fin g → ℂ) (c : ℂ), ∀ z,
      κ (z + ((2 : ℕ) : ℂ) • w778996 τ p q) = exp (a ⬝ᵥ z + c) * κ z := by
    intro p q
    have hshift : ∀ z,
        w352600 2 τ' (R *ᵥ z + b + R *ᵥ (((2 : ℕ) : ℂ) • w778996 τ p q)) =
        (κ (z + ((2 : ℕ) : ℂ) • w778996 τ p q) * exp (w670513 2 τ p z) / κ z) •
          w352600 2 τ' (R *ᵥ z + b) := by
      intro z
      have h1 : R *ᵥ z + b + R *ᵥ (((2 : ℕ) : ℂ) • w778996 τ p q) =
          R *ᵥ (z + ((2 : ℕ) : ℂ) • w778996 τ p q) + b := by
        rw [mulVec_add]
        abel
      rw [h1, hκ, w111697 hQ w595136 hτ.1 z p q, hκ z, smul_smul, smul_smul]
      congr 1
      field_simp [w336326 z]
    obtain ⟨p', q', hpq⟩ := w254899 hI (z := R *ᵥ 0 + b)
      (z' := R *ᵥ 0 + b + R *ᵥ (((2 : ℕ) : ℂ) • w778996 τ p q)) hτ'
      ⟨_, div_ne_zero (mul_ne_zero (w336326 _) (exp_ne_zero _)) (w336326 0), hshift 0⟩
    have w428503 : R *ᵥ (((2 : ℕ) : ℂ) • w778996 τ p q) =
        ((2 : ℕ) : ℂ) • w778996 τ' p' q' :=
      add_left_cancel hpq
    refine ⟨(-(2 * Real.pi * I)) • (w499429 2 p' ᵥ* R) +
        (2 * Real.pi * I) • w499429 2 p,
      -(Real.pi * I * (w499429 2 p' ⬝ᵥ τ' *ᵥ w499429 2 p')) -
        2 * Real.pi * I * (w499429 2 p' ⬝ᵥ b) +
        Real.pi * I * (w499429 2 p ⬝ᵥ τ *ᵥ w499429 2 p), fun z => ?_⟩
    have hz := hshift z
    rw [w428503, w111697 hQ w595136 hτ'.1] at hz
    have w890153 := smul_left_injective ℂ (hV g 2 τ' (R *ᵥ z + b) h2 w209487 hτ') hz
    have w036682 : κ (z + ((2 : ℕ) : ℂ) • w778996 τ p q) =
        exp (w670513 2 τ' p' (R *ᵥ z + b) - w670513 2 τ p z) * κ z := by
      rw [exp_sub, w890153]
      field_simp [w336326 z, exp_ne_zero]
    rw [w036682]
    congr 2
    simp only [w670513, dotProduct_add, dotProduct_mulVec, add_dotProduct, smul_dotProduct,
      smul_eq_mul]
    ring
  obtain ⟨A, l, c, w138681⟩ := hE g 2 τ κ h2 hτ hdiff w336326 hper
  exact ⟨A, l, c, fun z => by rw [hκ z, w138681 z]⟩

end w439130.w611278
