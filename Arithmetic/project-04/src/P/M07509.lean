module
public import P.M28044
public import P.M76365

@[expose] public section

noncomputable section

namespace w387988.w875162
open Complex Real w802302

theorem w614736 : w831864 := by
  intro Λ
  have hind := LinearIndependent.pair_iff.mp Λ.indep
  have h1 : Λ.ω₁ ≠ 0 := by
    intro h
    have := hind 1 0 (by simp [h])
    norm_num at this
  have w588651 : (Λ.ω₂ / Λ.ω₁).im ≠ 0 := by
    intro h
    have hr : (((Λ.ω₂ / Λ.ω₁).re : ℝ) : ℂ) = Λ.ω₂ / Λ.ω₁ := Complex.ext (by simp) (by simp [h])
    have := hind (Λ.ω₂ / Λ.ω₁).re (-1) (by
      rw [Complex.real_smul, hr, neg_one_smul, div_mul_cancel₀ _ h1, add_neg_cancel])
    norm_num at this
  obtain ⟨ε, hε, hτ⟩ : ∃ ε : ℤ, (ε : ℂ) * ε = 1 ∧ 0 < ((ε : ℂ) * (Λ.ω₂ / Λ.ω₁)).im := by
    rcases lt_or_gt_of_ne w588651 with h | h
    · exact ⟨-1, by norm_num, by simpa using h⟩
    · exact ⟨1, by norm_num, by simpa using h⟩
  set τ := (ε : ℂ) * (Λ.ω₂ / Λ.ω₁) with w357142
  have w721131 : ∀ m n : ℤ, Λ.basis.coord 1 (m * Λ.ω₁ + n * Λ.ω₂) = n := by
    intro m n
    rw [show (m : ℂ) * Λ.ω₁ + n * Λ.ω₂ = (m : ℝ) • Λ.basis 0 + (n : ℝ) • Λ.basis 1 by
      simp [Complex.real_smul], map_add, map_smul, map_smul, Module.Basis.coord_apply,
      Module.Basis.coord_apply, Module.Basis.repr_self, Module.Basis.repr_self]
    simp
  have w648381 : ∀ n : ℤ, ((ε * n : ℤ) : ℂ) * τ = n * (Λ.ω₂ / Λ.ω₁) := by
    intro n
    rw [w357142]
    push_cast
    linear_combination ((n : ℂ) * (Λ.ω₂ / Λ.ω₁)) * hε
  have w157548 : ∀ m n : ℤ, ((m : ℂ) * Λ.ω₁ + n * Λ.ω₂) / Λ.ω₁ = m + ((ε * n : ℤ) : ℂ) * τ := by
    intro m n
    rw [w648381]
    field_simp
  let η : ℂ →ₗ[ℝ] ℂ := (Λ.basis.coord 1).smulRight (-2 * π * I * ε / Λ.ω₁)
  have hη : ∀ m n : ℤ, η (m * Λ.ω₁ + n * Λ.ω₂) = -2 * π * I * ε * n / Λ.ω₁ := by
    intro m n
    simp only [η, LinearMap.smulRight_apply, w721131, Complex.real_smul]
    push_cast
    ring
  let θ : ℂ → ℂ := fun z => w536569 τ (z / Λ.ω₁)
  have w451795 : ∀ ω ∈ Λ.lattice, ∃ s : ℤˣ, ∀ z, θ (z + ω) = (s : ℤ) * cexp (η ω * (z + ω / 2)) * θ z := by
    intro ω hω
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hω
    refine ⟨(m + ε * n + m * (ε * n)).negOnePow, fun z => ?_⟩
    simp only [θ]
    rw [add_div, w157548, w236174 hτ, hη]
    congr 2
    rw [w648381]
    push_cast
    field_simp
  have w579418 : ∀ z, θ z = 0 ↔ z ∈ Λ.lattice := by
    intro z
    simp only [θ]
    rw [w216366 hτ, PeriodPair.mem_lattice]
    constructor
    · rintro ⟨m, k, hk⟩
      refine ⟨m, ε * k, ?_⟩
      rw [div_eq_iff h1] at hk
      rw [hk, w357142]
      push_cast
      field_simp
    · rintro ⟨m, n, rfl⟩
      exact ⟨m, ε * n, w157548 m n⟩
  have hdiff : Differentiable ℂ θ := (w682373 hτ).comp (by fun_prop)
  have w579870 : deriv θ 0 ≠ 0 := by
    have w660186 : HasDerivAt (fun z : ℂ => z / Λ.ω₁) (1 / Λ.ω₁) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).div_const Λ.ω₁
    have hout : HasDerivAt (w536569 τ) (deriv (w536569 τ) 0) (0 / Λ.ω₁) := by
      rw [zero_div]
      exact (w682373 hτ 0).hasDerivAt
    show deriv (w536569 τ ∘ fun z => z / Λ.ω₁) 0 ≠ 0
    rw [(hout.comp 0 w660186).deriv]
    exact mul_ne_zero (w040339 hτ) (one_div_ne_zero h1)
  refine ⟨η, θ, hdiff, w579418, fun z hz => ?_, w451795⟩
  obtain ⟨s, hs⟩ := w451795 z hz
  have w965683 : θ 0 = 0 := (w579418 0).mpr (zero_mem _)
  have hR : HasDerivAt (fun w => ((s : ℤ) : ℂ) * cexp (η z * (w + z / 2)) * θ w)
      (((s : ℤ) : ℂ) * (cexp (η z * (0 + z / 2)) * (η z * 1)) * θ 0 +
        ((s : ℤ) : ℂ) * cexp (η z * (0 + z / 2)) * deriv θ 0) 0 := by
    have he : HasDerivAt (fun w => η z * (w + z / 2)) (η z * 1) 0 :=
      ((hasDerivAt_id (0 : ℂ)).add_const (z / 2)).const_mul (η z)
    exact (he.cexp.const_mul ((s : ℤ) : ℂ)).fun_mul (hdiff 0).hasDerivAt
  have hL : deriv (fun w => θ (w + z)) 0 = deriv θ z := by
    rw [deriv_comp_add_const, zero_add]
  rw [← hL, show (fun w => θ (w + z)) = fun w => ((s : ℤ) : ℂ) * cexp (η z * (w + z / 2)) * θ w from funext hs,
    hR.deriv, w965683, mul_zero, zero_add]
  refine mul_ne_zero (mul_ne_zero ?_ (Complex.exp_ne_zero _)) w579870
  norm_cast
  exact s.ne_zero

end w387988.w875162
