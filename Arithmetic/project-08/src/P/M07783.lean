module
public import P.M24373

@[expose] public section

namespace w387988.w875162.w287950

open Complex

namespace w855434

lemma w018406 (Λ : PeriodPair) {a b : ℤ} (h : (a : ℂ) * Λ.ω₁ + b * Λ.ω₂ = 0) :
    a = 0 ∧ b = 0 := by
  have := LinearIndependent.pair_iff.mp Λ.indep (a : ℝ) (b : ℝ) (by simpa [Complex.real_smul] using h)
  exact_mod_cast this

lemma w582075 (Λ : PeriodPair) {p : ℕ} (hp : p ≠ 0) {w366876 ν₁ α β : ℤ}
    (w557112 : w366876 * β - ν₁ * α = 1) :
    LinearIndependent ℝ ![(w366876 * Λ.ω₁ + ν₁ * Λ.ω₂) / p, α * Λ.ω₁ + β * Λ.ω₂] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have w718960 : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  have w296507 : (w366876 : ℝ) * β - ν₁ * α = 1 := by exact_mod_cast w557112
  obtain ⟨h₁, h₂⟩ := LinearIndependent.pair_iff.mp Λ.indep (s / p * w366876 + t * α)
    (s / p * ν₁ + t * β) (by
      simp only [Complex.real_smul] at hst ⊢
      push_cast
      linear_combination hst)
  have hs : s / p = 0 := by linear_combination β * h₁ - α * h₂ - s / p * w296507
  refine ⟨by simpa [w718960] using hs, ?_⟩
  linear_combination w366876 * h₂ - ν₁ * h₁ - t * w296507

lemma w573860 (Λ : PeriodPair) {p : ℕ} (hp : 0 < p) {w366876 ν₁ α β : ℤ}
    (w557112 : w366876 * β - ν₁ * α = 1) {u : ℂ} (hu : (p : ℂ) * u = w366876 * Λ.ω₁ + ν₁ * Λ.ω₂) (w : ℂ) :
    (∃ m n : ℤ, m * u + n * (α * Λ.ω₁ + β * Λ.ω₂) = w) ↔
      ∃ k < p, w - k * u ∈ Λ.lattice := by
  constructor
  · rintro ⟨m, n, rfl⟩
    have h₀ : 0 ≤ m % p := Int.emod_nonneg m (by omega)
    have h₁ : m % p < p := Int.emod_lt_of_pos m (by omega)
    have hm : m = m % p + p * (m / p) := by rw [Int.emod_def]; ring
    generalize m % p = r at h₀ h₁ hm
    generalize m / p = q at hm
    refine ⟨r.toNat, by omega, PeriodPair.mem_lattice.mpr ⟨q * w366876 + n * α, q * ν₁ + n * β, ?_⟩⟩
    have hr : ((r.toNat : ℕ) : ℂ) = r := by exact_mod_cast Int.toNat_of_nonneg h₀
    have w618577 : (m : ℂ) = r + p * q := by exact_mod_cast hm
    rw [hr]
    push_cast
    linear_combination (-(q : ℂ)) * hu - u * w618577
  · rintro ⟨k, -, hmem⟩
    obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp hmem
    have w591501 : (w366876 : ℂ) * β - ν₁ * α = 1 := by exact_mod_cast w557112
    refine ⟨k + p * (a * β - b * α), b * w366876 - a * ν₁, ?_⟩
    push_cast
    linear_combination (a * β - b * α : ℂ) * hu + (w366876 * β - ν₁ * α : ℂ) * hab +
      (w - k * u) * w591501

lemma w340992 (Λ : PeriodPair) {p : ℕ} {w366876 ν₁ α β : ℤ}
    (w557112 : w366876 * β - ν₁ * α = 1) {u : ℂ} (hu : (p : ℂ) * u = w366876 * Λ.ω₁ + ν₁ * Λ.ω₂)
    {k k' : ℕ} (hk : k < p) (hk' : k' < p) (hmem : ((k : ℂ) - k') * u ∈ Λ.lattice) : k = k' := by
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp hmem
  obtain ⟨ha, hb⟩ := w018406 Λ (a := p * a - ((k : ℤ) - k') * w366876)
    (b := p * b - ((k : ℤ) - k') * ν₁) (by
      push_cast
      linear_combination (p : ℂ) * hab + ((k : ℂ) - k') * hu)
  have hdvd : (p : ℤ) ∣ (k : ℤ) - k' :=
    ⟨a * β - b * α, by linear_combination (-β) * ha + α * hb - ((k : ℤ) - k') * w557112⟩
  have habs : |(k : ℤ) - k'| < p := by rw [abs_lt]; constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd hdvd habs
  omega

lemma w632909 (τ : ℂ) {w366876 ν₁ α β : ℤ} (w557112 : w366876 * β - ν₁ * α = 1)
    (hD : (w366876 : ℂ) + ν₁ * τ ≠ 0) :
    (((α : ℂ) + β * τ) / (w366876 + ν₁ * τ)).im = τ.im / normSq ((w366876 : ℂ) + ν₁ * τ) := by
  have hN : normSq ((w366876 : ℂ) + ν₁ * τ) ≠ 0 := normSq_eq_zero.not.mpr hD
  have w296507 : (w366876 : ℝ) * β - ν₁ * α = 1 := by exact_mod_cast w557112
  rw [div_im]
  simp only [add_re, add_im, mul_re, mul_im, intCast_re, intCast_im, zero_mul, sub_zero,
    add_zero, zero_add]
  field_simp
  linear_combination τ.im * w296507

end w855434

open w855434 in
theorem w822445 : w855434 := by
  intro Λ p w366876 ν₁ α β hp w557112
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  set u : ℂ := (w366876 * Λ.ω₁ + ν₁ * Λ.ω₂) / p with w428303
  have hu : (p : ℂ) * u = w366876 * Λ.ω₁ + ν₁ * Λ.ω₂ := by rw [w428303]; field_simp
  refine ⟨⟨u, α * Λ.ω₁ + β * Λ.ω₂, w582075 Λ hp.ne_zero w557112⟩, rfl, rfl,
    fun w => ?_, fun k hk k' hk' h => w340992 Λ w557112 hu hk hk' h, ?_⟩
  · rw [PeriodPair.mem_lattice]
    exact w573860 Λ hp.pos w557112 hu w
  · have hω₁ : Λ.ω₁ ≠ 0 := by simpa using Λ.indep.ne_zero 0
    set τ := Λ.ω₂ / Λ.ω₁ with hτ
    have hD : (w366876 : ℂ) + ν₁ * τ ≠ 0 := by
      intro h0
      have h' : (w366876 : ℂ) * Λ.ω₁ + ν₁ * Λ.ω₂ = 0 := by
        rw [hτ] at h0
        field_simp at h0
        linear_combination h0
      obtain ⟨h₀, h₁⟩ := w018406 Λ h'
      simp [h₀, h₁] at w557112
    have w502249 : (α * Λ.ω₁ + β * Λ.ω₂) / u = (p : ℝ) * (((α : ℂ) + β * τ) / (w366876 + ν₁ * τ)) := by
      rw [w428303, hτ]
      rw [hτ] at hD
      push_cast
      field_simp
    have hN : 0 < normSq ((w366876 : ℂ) + ν₁ * τ) := normSq_pos.mpr hD
    change |((α * Λ.ω₁ + β * Λ.ω₂) / u).im| * ‖(w366876 : ℂ) + ν₁ * τ‖ ^ 2 = p * |τ.im|
    rw [w502249, im_ofReal_mul, w632909 τ w557112 hD, Complex.sq_norm, abs_mul, abs_div,
      abs_of_pos hN, Nat.abs_cast]
    field_simp

end w387988.w875162.w287950
