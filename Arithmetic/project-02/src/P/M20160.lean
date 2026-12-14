import P.M08416

open scoped BigOperators
noncomputable section
namespace w439130.Flat
open w357961 w357961.w560388.w846893 MvPolynomial NumberField v896959 w439130.w906888 Module IsDedekindDomain

theorem w552769 : w085304 := by
  intro hFE w001722 w647901 F _ _ ι κ Φ Ψ _ n k c hn hΦ
  obtain ⟨Δ, w647932, w344744, w103094, w560937⟩ := hFE F n hn
  have w855981 : 40 ≤ c.θ := w560937.trans c.size.1
  have w663229 : 4 * (w168457 Δ + Real.log (3 * w640820 F)) ≤ c.θ := w103094.trans c.size.1
  obtain ⟨y, hy, w220495, w850081, w423507, w893703, w390139⟩ := w001722 F ι κ Φ Ψ n k c Δ hΦ w647932 w663229 w855981
  have w157548 : ∏ g, aeval c.z (c.Λ g) ∣ ∑ f, y f * aeval c.z (c.Λ f) :=
    Finset.dvd_sum fun f _ => dvd_mul_of_dvd_left ((dvd_mul_left _ _).trans (hy f)) _
  obtain ⟨U, M, w416294, w646646, w617831, w779513, hM, w848529, w930454, w543861, w417285⟩ :=
    w647901 F ι κ Φ Ψ n k c Δ _ w647932 w423507 w663229 w157548
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · exfalso
      have hcard : Fintype.card Φ = 0 := Nat.le_zero.mp (h0 ▸ hΦ)
      haveI : IsEmpty Φ := Fintype.card_eq_zero_iff.mp hcard
      exact w423507 (by simp)
    · exact h0
  have w809222 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hk)
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have w328243 := c.w938749
  refine ⟨⟨Δ, y, U, M, ⟨w647932, w416294, w646646, w423507⟩, ⟨w344744, w617831, w779513, fun f => (dvd_mul_right _ _).trans (hy f)⟩,
    ⟨w103094, w855981, hM, ?_, w893703⟩, w220495, w850081, ⟨w848529, ?_⟩, w417285⟩⟩
  · have h1 : c.θ ≤ (k : ℝ) ^ 3 * c.θ := le_mul_of_one_le_left (by linarith) w809222
    nlinarith
  · have h2 : finrank ℚ F * ((10 * (k : ℝ) ^ 3 + 3) * c.θ) ≤ finrank ℚ F * w370835 U := by
      have h3 : 0 ≤ (finrank ℚ F : ℝ) * (c.θ - 2) := mul_nonneg hd.le (by linarith)
      nlinarith
    exact le_of_mul_le_mul_left h2 hd

end w439130.Flat
