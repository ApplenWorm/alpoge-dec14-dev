module
public import P.M82107
public import P.M15992

@[expose] public section

namespace w387988

open WeierstrassCurve WeierstrassCurve.Affine

private theorem w191524 {L₁ L₂ : PeriodPair} {β : ℂ} :
    β ∈ w036980 L₁ L₂ ↔ ∀ ω ∈ L₁.lattice, β * ω ∈ L₂.lattice :=
  Iff.rfl

private theorem w044730 {L : PeriodPair} {β β' : ℂ} (hβ : β ∈ w036980 L L)
    (hβ' : β' ∈ w036980 L L) : β * β' ∈ w036980 L L := fun ω hω => by
  simpa [mul_assoc] using hβ _ (hβ' ω hω)

private theorem w231724 (L : PeriodPair) : L.ω₁ ≠ 0 := by
  simpa using L.indep.ne_zero 0

private theorem w507432 {L : PeriodPair} {β : ℂ} (hβ : β.im = 0) {a k : ℤ}
    (h : β * L.ω₁ = a * L.ω₁ + k * L.ω₂) : k = 0 ∧ β = a := by
  have w795875 : β = (β.re : ℂ) := Complex.ext (by simp) (by simp [hβ])
  have h0 : (β.re - a) • L.ω₁ + (-(k : ℝ)) • L.ω₂ = 0 := by
    rw [w795875] at h
    simp only [Complex.real_smul]
    push_cast
    linear_combination h
  obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.mp L.indep _ _ h0
  refine ⟨by exact_mod_cast neg_eq_zero.mp h2, ?_⟩
  rw [w795875, show β.re = a by linarith]
  simp

private def w862347 (L : PeriodPair) : AddSubgroup ℤ where
  carrier := {k | ∃ β ∈ w036980 L L, ∃ a : ℤ, β * L.ω₁ = a * L.ω₁ + k * L.ω₂}
  add_mem' := by
    rintro k k' ⟨β, hβ, a, h⟩ ⟨β', hβ', a', h'⟩
    exact ⟨β + β', add_mem hβ hβ', a + a', by push_cast; linear_combination h + h'⟩
  zero_mem' := ⟨0, zero_mem _, 0, by simp⟩
  neg_mem' := by
    rintro k ⟨β, hβ, a, h⟩
    exact ⟨-β, neg_mem hβ, -a, by push_cast; linear_combination -h⟩

theorem w821669 {L : PeriodPair} (h : ∃ γ ∈ w036980 L L, ∀ m : ℤ, γ ≠ m) :
    ∃ (ω : ℂ) (t n : ℤ), ω ∈ w036980 L L ∧ ω ^ 2 = t * ω - n ∧ t ^ 2 < 4 * n ∧
      ∀ γ ∈ w036980 L L, ∃ a b : ℤ, γ = a + b * ω := by
  obtain ⟨γ, hγ, w418518⟩ := h
  obtain ⟨d, hd⟩ := Int.subgroup_cyclic (w862347 L)
  obtain ⟨ω, hω, a₀, ha₀⟩ : d ∈ w862347 L := hd ▸ AddSubgroup.mem_closure_singleton_self d
  have hrep : ∀ β ∈ w036980 L L, ∃ a b : ℤ, β = a + b * ω := by
    intro β hβ
    obtain ⟨a, k, hak⟩ := PeriodPair.mem_lattice.mp (hβ _ L.ω₁_mem_lattice)
    have hk : k ∈ w862347 L := ⟨β, hβ, a, hak.symm⟩
    rw [hd, AddSubgroup.mem_closure_singleton] at hk
    obtain ⟨n, rfl⟩ := hk
    refine ⟨a - n * a₀, n, ?_⟩
    have h1 : (β - n * ω) * L.ω₁ = ((a - n * a₀ : ℤ) : ℂ) * L.ω₁ := by
      simp only [zsmul_eq_mul] at hak
      push_cast at hak ⊢
      linear_combination (-1 : ℂ) * hak - (n : ℂ) * ha₀
    linear_combination mul_right_cancel₀ (w231724 L) h1
  have w588651 : ω.im ≠ 0 := by
    intro h0
    obtain ⟨-, w330609⟩ := w507432 h0 ha₀
    obtain ⟨a, b, rfl⟩ := hrep γ hγ
    exact w418518 (a + b * a₀) (by rw [w330609]; push_cast; ring)
  obtain ⟨a, b, hab⟩ := hrep (ω * ω) (w044730 hω hω)
  refine ⟨ω, b, -a, hω, by push_cast; linear_combination hab, ?_, hrep⟩
  have w795422 := congrArg Complex.re hab
  have w863614 := congrArg Complex.im hab
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.intCast_re,
    Complex.intCast_im] at w795422 w863614
  have hb : (b : ℝ) = 2 * ω.re := by
    apply mul_left_cancel₀ w588651
    linarith
  have hpos : 0 < ω.im ^ 2 := by positivity
  have : ((b : ℤ) : ℝ) ^ 2 < 4 * ((-a : ℤ) : ℝ) := by
    push_cast
    nlinarith
  exact_mod_cast this

theorem w531016 {F : Type} [Field F] {W : WeierstrassCurve F} {σ : F →+* ℂ}
    {L : PeriodPair} (hL : w266749 (W.map σ) L) (h : ¬ w188622 W σ) :
    ∃ γ ∈ w036980 L L, ∀ m : ℤ, γ ≠ m := by
  simp only [w188622, not_forall, not_exists] at h
  obtain ⟨L', hL', γ, hγ, w713276⟩ := h
  have he : L'.lattice = L.lattice :=
    w006740 (hL'.1.trans hL.1.symm) (hL'.2.trans hL.2.symm)
  refine ⟨γ, w191524.mpr fun ω hω => ?_, w713276⟩
  rw [← he] at hω ⊢
  exact hγ ω hω

end w387988
