import P.M56142

set_option autoImplicit false
noncomputable section
namespace w581521.Z.w384949
open Matrix Complex Filter Topology Metric w581521.L
open w581521.N (v298013 w165337)
open w581521.w964983 (w379299 v376252)
open w581521.H
variable {D : w063846}

theorem w004245 (sys : w777587) (w976714 : w790329) {κ : Type} [Fintype κ] {θ : w295602 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} (hb : D.Base 3 θ 𝒯) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ D.X, Real.exp (-(C * (1 + ‖y‖))) ≤ w987572 D θ 𝒯 y := by
  obtain ⟨𝒞, fin, w511153, -⟩ := hb.low
  have k : ∀ᶠ C : ℝ in atTop, ∀ c ∈ 𝒞, ∀ y ∈ D.X, ∀ γ ∈ D.w499190 3, v089970 γ y ∈ c.set →
      Real.exp (-(C * (1 + ‖y‖))) ≤ w987572 D θ 𝒯 y := (eventually_all_finite fin).2 fun c _ => by
    obtain ⟨C₁, h1⟩ := sys D c
    obtain ⟨C₂, p2, h2⟩ := w976714 D κ θ 𝒯 hb c
    filter_upwards [eventually_ge_atTop (C₂ * (1 + C₁))] with C hC y hy γ hγ m
    rw [← w004847 hb hy hγ]
    refine (Real.exp_le_exp.2 (neg_le_neg ?_)).trans (h2 _ m).1
    have a := mul_le_mul_of_nonneg_left (h1 y hy γ (v783488.w851393.w206181 hγ) m) p2.le
    have b := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ 1 + ‖y‖)
    linarith [mul_nonneg p2.le (norm_nonneg y)]
  obtain ⟨C, C0, hC⟩ := ((eventually_gt_atTop 0).and k).exists
  exact ⟨C, C0, fun y hy => let ⟨γ, hγ, c, hc, m⟩ := w511153 y hy; hC c hc y hy γ hγ m⟩

theorem w691588 : w134852 := fun _ w012609 sys w976714 D κ _ θ 𝒯 hb m => by
  obtain ⟨𝒞, fin, w779923, w511153⟩ := w012609 D
  obtain ⟨C, C0, low⟩ := w004245 sys w976714 hb
  have k : ∀ᶠ k : ℕ in atTop, ∀ c ∈ 𝒞, ∃ α, w802580 D k.factorial α ∧ ∀ y ∈ D.X, y ∈ c.set →
      1 / ((k : ℝ) + 1) * w987572 D θ 𝒯 y ≤ w987572 D θ 𝒯 (v481252 D α y) ^ m := (eventually_all_finite fin).2 fun c hc => by
    obtain ⟨C₂, p2, h2⟩ := w976714 D κ θ 𝒯 hb c
    obtain ⟨α, B, iso, hB⟩ := w030235 (w779923 c hc) (ε := ((m + 1) * C * C₂)⁻¹) (by positivity)
    filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => eventually_ge_atTop (α i j).den,
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
        (ge_mem_nhds (by positivity : 0 < Real.exp (-(m * (C * (1 + B)))) / C₂))] with k w456038 w475049
    refine ⟨α, ⟨iso, fun i j => Nat.dvd_factorial (α i j).den_pos (w456038 i j)⟩, fun y hy hs => ?_⟩
    refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le (low _ (iso.2.2.2 y hy)) m)
    refine (mul_le_mul_of_nonneg_left (h2 y hs).2 (by positivity)).trans ((mul_le_mul_of_nonneg_right w475049 (by positivity)).trans ?_)
    rw [← mul_assoc, div_mul_cancel₀ _ p2.ne', ← Real.exp_add, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have a := mul_le_mul_of_nonneg_left (hB y hs) (by positivity : 0 ≤ m * C)
    have b : (m + 1) * C * (((m + 1) * C * C₂)⁻¹ * ‖y‖) = ‖y‖ / C₂ := by field_simp
    have d : 0 ≤ C * (((m + 1) * C * C₂)⁻¹ * ‖y‖) := by positivity
    change _ ≤ m * -(C * (1 + ‖v481252 D α y‖))
    generalize ((m + 1) * C * C₂)⁻¹ * ‖y‖ = w at a b d
    linarith
  obtain ⟨k, hk⟩ := k.exists
  refine ⟨k.factorial, 1 / ((k : ℝ) + 1), k.factorial_pos, by positivity, fun y hy => ?_⟩
  obtain ⟨γ, hγ, c, hc, hs⟩ := w511153 y hy
  obtain ⟨α, a, b⟩ := hk c hc
  refine ⟨α * w430843 γ, w834391 a (v783488.w851393.w206181 hγ), ?_⟩
  rw [w442933, ← w004847 hb hy hγ]
  exact b _ (v783488.w851393.w893910 (v783488.w851393.w206181 hγ) hy) hs

end w581521.Z.w384949
