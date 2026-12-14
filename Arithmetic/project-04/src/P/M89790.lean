module
public import P.M40439

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma w164373 (τ : ℍ) : (w177084 τ).ω₁ = 1 := rfl

private lemma w581545 (τ : ℍ) : (w177084 τ).ω₂ = τ := rfl

private lemma w614254 {L : PeriodPair} {α : ℂ} (h₁ : α * L.ω₁ ∈ L.lattice)
    (h₂ : α * L.ω₂ ∈ L.lattice) {ω : ℂ} (hω : ω ∈ L.lattice) : α * ω ∈ L.lattice := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hω
  have e : α * (m * L.ω₁ + n * L.ω₂) = m • (α * L.ω₁) + n • (α * L.ω₂) := by
    simp only [zsmul_eq_mul]; ring
  rw [e]
  exact add_mem (Submodule.smul_mem _ m h₁) (Submodule.smul_mem _ n h₂)

private lemma w345873 {L : PeriodPair} {α β : ℂ} (hαβ : α * β = 1)
    (hα : ∀ ω ∈ L.lattice, α * ω ∈ L.lattice) (hβ : ∀ ω ∈ L.lattice, β * ω ∈ L.lattice)
    (n : ℕ) : L.G n = (α ^ n)⁻¹ * L.G n := by
  let e : L.lattice ≃ L.lattice :=
    { toFun := fun l => ⟨α * l, hα l l.2⟩
      invFun := fun l => ⟨β * l, hβ l l.2⟩
      left_inv := fun l => Subtype.ext (by
        change β * (α * l) = l
        rw [← mul_assoc, mul_comm β, hαβ, one_mul])
      right_inv := fun l => Subtype.ext (by
        change α * (β * l) = l
        rw [← mul_assoc, hαβ, one_mul]) }
  calc L.G n = ∑' l : L.lattice, (((e l : L.lattice) : ℂ) ^ n)⁻¹ :=
        (e.tsum_eq fun l : L.lattice => ((l : ℂ) ^ n)⁻¹).symm
    _ = ∑' l : L.lattice, (α ^ n)⁻¹ * ((l : ℂ) ^ n)⁻¹ := by
        refine tsum_congr fun l => ?_
        change ((α * l) ^ n)⁻¹ = _
        rw [mul_pow, mul_inv]
    _ = (α ^ n)⁻¹ * L.G n := tsum_mul_left

private noncomputable def w758825 : ℍ :=
  ⟨⟨-1 / 2, Real.sqrt 3 / 2⟩, by
    change 0 < Real.sqrt 3 / 2
    positivity⟩

private lemma w691329 : (w758825 : ℂ) = ⟨-1 / 2, Real.sqrt 3 / 2⟩ := rfl

private lemma w572911 : (w758825 : ℂ) ^ 2 = -1 - w758825 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp [w691329, pow_two]
    linear_combination (-1 / 4 : ℝ) * h3
  · simp [w691329, pow_two]
    ring

private lemma w282667 :
    ∀ ω ∈ (w177084 w758825).lattice,
      (w758825 : ℂ) * ω ∈ (w177084 w758825).lattice := fun _ hω =>
  w614254
    (PeriodPair.mem_lattice.2 ⟨0, 1, by simp [w164373, w581545]⟩)
    (PeriodPair.mem_lattice.2 ⟨-1, -1, by
      rw [w164373, w581545]; push_cast
      linear_combination (-1 : ℂ) * w572911⟩) hω

private lemma w539987 : (w177084 w758825).G 4 = 0 := by
  set ρ : ℂ := (w758825 : ℂ) with w782590
  have hρ : ρ ^ 2 = -1 - ρ := w572911
  have hβ : ∀ ω ∈ (w177084 w758825).lattice,
      (-1 - ρ) * ω ∈ (w177084 w758825).lattice := fun _ hω =>
    w614254
      (PeriodPair.mem_lattice.2 ⟨-1, -1, by rw [w164373, w581545]; push_cast; ring⟩)
      (PeriodPair.mem_lattice.2 ⟨1, 0, by
        rw [w164373, w581545]; push_cast
        linear_combination hρ⟩) hω
  have h := w345873 (α := ρ) (by linear_combination (-1 : ℂ) * hρ)
    w282667 hβ 4
  rw [eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ w758825.ne_zero)] at h
  have h1 : ρ - 1 ≠ 0 := by
    intro h0
    have w588651 := congrArg Complex.im h0
    simp [w782590, w691329] at w588651
  have h2 : (ρ - 1) * (w177084 w758825).G 4 = 0 := by
    linear_combination h - (ρ ^ 2 - ρ) * (w177084 w758825).G 4 * hρ
  exact (mul_eq_zero.1 h2).resolve_left h1

private lemma w335503 :
    ∀ ω ∈ (w177084 UpperHalfPlane.I).lattice,
      Complex.I * ω ∈ (w177084 UpperHalfPlane.I).lattice := fun _ hω =>
  w614254
    (PeriodPair.mem_lattice.2 ⟨0, 1, by simp [w164373, w581545]⟩)
    (PeriodPair.mem_lattice.2 ⟨-1, 0, by simp [w164373, w581545]⟩) hω

private lemma w221006 : (w177084 UpperHalfPlane.I).G 6 = 0 := by
  have hβ : ∀ ω ∈ (w177084 UpperHalfPlane.I).lattice,
      (-Complex.I) * ω ∈ (w177084 UpperHalfPlane.I).lattice := fun _ hω =>
    w614254
      (PeriodPair.mem_lattice.2 ⟨0, -1, by simp [w164373, w581545]⟩)
      (PeriodPair.mem_lattice.2 ⟨1, 0, by simp [w164373, w581545]⟩) hω
  have h := w345873 (α := Complex.I) (by simp) w335503 hβ 6
  rw [eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ Complex.I_ne_zero)] at h
  linear_combination (-1 / 2 : ℂ) * h + (1 / 2 : ℂ) * (w177084 UpperHalfPlane.I).G 6 *
    (Complex.I ^ 4 - Complex.I ^ 2 + 1) * Complex.I_sq

private lemma w062767 (g : SL(2, ℤ)) (τ : ℍ) : (g 1 0 : ℂ) * τ + g 1 1 ≠ 0 := by
  have w557112 : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact g.det_coe
  intro h0
  have w588651 := congrArg Complex.im h0
  have w795422 := congrArg Complex.re h0
  simp [τ.im_ne_zero] at w588651 w795422
  simp [w588651] at w795422
  rw [w588651, w795422] at w557112
  simp at w557112

private lemma w295129 (g : SL(2, ℤ)) (τ : ℍ) :
    ((g • τ : ℍ) : ℂ) = ((g 0 0 : ℂ) * τ + g 0 1) / ((g 1 0 : ℂ) * τ + g 1 1) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp

private lemma w339345 (g : SL(2, ℤ)) (τ : ℍ) (x : ℂ) :
    x ∈ (w177084 (g • τ)).lattice ↔
      ((g 1 0 : ℂ) * τ + g 1 1) * x ∈ (w177084 τ).lattice := by
  have w557112 : (g 0 0 : ℂ) * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact g.det_coe
    exact_mod_cast h
  have hμ := w062767 g τ
  have w741465 := w295129 g τ
  simp only [PeriodPair.mem_lattice, w164373, w581545, w741465]
  constructor
  · rintro ⟨m, n, rfl⟩
    refine ⟨m * g 1 1 + n * g 0 1, m * g 1 0 + n * g 0 0, ?_⟩
    push_cast
    field_simp
    ring
  · rintro ⟨m, n, h⟩
    refine ⟨m * g 0 0 - n * g 0 1, n * g 1 1 - m * g 1 0, ?_⟩
    have hx : x = (m * 1 + n * (τ : ℂ)) / ((g 1 0 : ℂ) * τ + g 1 1) := by
      rw [h]; field_simp
    rw [hx]
    push_cast
    field_simp
    linear_combination (m + n * (τ : ℂ)) * w557112

private lemma w544997 (g : SL(2, ℤ)) : g • w758825 ≠ UpperHalfPlane.I := by
  intro hg
  have w557112 : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact g.det_coe
  have h := congrArg (fun z : ℍ => (z : ℂ)) hg
  simp only [w295129, UpperHalfPlane.coe_I] at h
  rw [div_eq_iff (w062767 g w758825)] at h
  have w795422 := congrArg Complex.re h
  have w588651 := congrArg Complex.im h
  simp [w691329] at w795422 w588651
  have hirr := (irrational_iff_ne_rational _).1 (by simpa using Nat.prime_three.irrational_sqrt)
  have hc : g 1 0 = 0 := by
    by_contra hc
    apply hirr (g 0 0 - 2 * g 0 1) (g 1 0) hc
    field_simp
    push_cast
    linarith
  have ha : g 0 0 = 0 := by
    by_contra ha
    apply hirr (2 * g 1 1 - g 1 0) (g 0 0) ha
    field_simp
    push_cast
    linarith
  rw [ha, hc] at w557112
  simp at w557112

private lemma w100214 (w513829 : w207341) : w949631 w758825 = 0 := by
  rw [← w513829, w383786, w235363, PeriodPair.g₂, w539987]
  simp

private lemma w308344 (hF : w871048) (w513829 : w207341) : w949631 UpperHalfPlane.I = 1728 := by
  have w857313 : w325411 UpperHalfPlane.I = 0 := by
    rw [w325411, PeriodPair.g₃, w221006]
    simp
  by_cases hc₄ : w235363 UpperHalfPlane.I = 0
  · exfalso
    have h0 : w949631 w758825 = w949631 UpperHalfPlane.I := by
      rw [w100214 w513829, ← w513829, w383786, hc₄]
      simp
    obtain ⟨g, hg⟩ := (hF.2 w758825 UpperHalfPlane.I).1 h0
    exact w544997 g hg
  · rw [← w513829, w383786, w062041, w857313]
    field_simp
    ring

theorem w980443 (hF : w871048) (w513829 : w207341) (τ : ℍ)
    (hj : w949631 τ = 0 ∨ w949631 τ = 1728) :
    ∃ α : ℂ, (∀ ω ∈ (w177084 τ).lattice, α * ω ∈ (w177084 τ).lattice) ∧ ∀ n : ℤ, α ≠ n := by
  obtain ⟨τ₀, α, w242663, hα, w470264⟩ : ∃ τ₀ : ℍ, ∃ α : ℂ, w949631 τ₀ = w949631 τ ∧
      (∀ ω ∈ (w177084 τ₀).lattice, α * ω ∈ (w177084 τ₀).lattice) ∧ ∀ n : ℤ, α ≠ n := by
    rcases hj with h | h
    · refine ⟨w758825, w758825, by rw [w100214 w513829, h],
        w282667, fun n hn => ?_⟩
      have w588651 := congrArg Complex.im hn
      simp [w691329] at w588651
    · refine ⟨UpperHalfPlane.I, Complex.I, by rw [w308344 hF w513829, h], w335503, fun n hn => ?_⟩
      simpa using congrArg Complex.im hn
  obtain ⟨g, rfl⟩ := (hF.2 τ₀ τ).1 w242663
  refine ⟨α, fun ω hω => ?_, w470264⟩
  rw [w339345] at hω ⊢
  rw [mul_left_comm]
  exact hα _ hω

end w387988
