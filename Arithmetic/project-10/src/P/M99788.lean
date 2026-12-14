module
public import P.M58766

@[expose] public section

namespace w387988.w007212

open WeierstrassCurve

private lemma w341648 {p : ℕ} [Fact p.Prime] (n : ℕ) (y : ℤ_[p]) :
    (p : ℤ_[p]) ^ (n + 1) ∣ (p : ℤ_[p]) ^ n * y ↔ (p : ℤ_[p]) ∣ y := by
  rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero n PadicInt.prime_p.ne_zero)]

theorem w890009 : w587004 := by
  intro hq hc p _ W
  unfold w411796 w022120
  refine ⟨fun ⟨⟨δ, h₁⟩, ⟨α, h₂⟩, ⟨ε, h₃⟩, ⟨β, h₄⟩, ⟨γ, h₆⟩⟩ hD => ?_,
    fun ⟨⟨δ, h₁⟩, ⟨η, h₂⟩, ⟨α, h₃⟩, ⟨β, h₄⟩, ⟨γ, h₆⟩⟩ hb => ?_⟩
  · have hD' : (p : ℤ_[p]) ^ (6 + 1) ∣ (p : ℤ_[p]) ^ 6 *
        (α ^ 2 * β ^ 2 - 4 * β ^ 3 - 4 * α ^ 3 * γ + 18 * α * β * γ - 27 * γ ^ 2) := by
      convert hD using 1
      rw [w416330, h₂, h₄, h₆]
      ring
    obtain ⟨x, ⟨k, hk⟩, ⟨l, hl⟩⟩ := hc p α β γ ((w341648 6 _).1 hD')
    refine ⟨(⟨1, p * x, 0, 0⟩ : VariableChange ℤ_[p]) • W, ⟨_, _, _, rfl⟩,
      ⟨δ, ?_⟩, ⟨α + 3 * x, ?_⟩, ⟨ε + x * δ, ?_⟩, ⟨k, ?_⟩, ⟨l, ?_⟩⟩ <;>
    simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
      variableChange_a₆, inv_one, Units.val_one, one_pow, one_mul]
    · linear_combination h₁
    · linear_combination h₂
    · linear_combination h₃ + p * x * h₁
    · linear_combination h₄ + 2 * p * x * h₂ + p ^ 2 * hk
    · linear_combination h₆ + p * x * h₄ + p ^ 2 * x ^ 2 * h₂ + p ^ 3 * hl
  · have hb' : (p : ℤ_[p]) ^ (4 + 1) ∣ (p : ℤ_[p]) ^ 4 * (α ^ 2 - 4 * 1 * -γ) := by
      convert hb using 1
      rw [b₆, h₃, h₆]
      ring
    obtain ⟨x, ⟨k, hk⟩, ⟨l, hl⟩⟩ :=
      hq p 1 α (-γ) PadicInt.prime_p.not_dvd_one ((w341648 4 _).1 hb')
    refine ⟨(⟨1, 0, 0, p ^ 2 * x⟩ : VariableChange ℤ_[p]) • W, ⟨_, _, _, rfl⟩,
      ⟨δ, ?_⟩, ⟨η, ?_⟩, ⟨k, ?_⟩, ⟨β - x * δ, ?_⟩, ⟨-l, ?_⟩⟩ <;>
    simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
      variableChange_a₆, inv_one, Units.val_one, one_pow, one_mul]
    · linear_combination h₁
    · linear_combination h₂
    · linear_combination h₃ + p ^ 2 * hk
    · linear_combination h₄ - p ^ 2 * x * h₁
    · linear_combination h₆ - p ^ 2 * x * h₃ - p ^ 4 * hl

end w387988.w007212
