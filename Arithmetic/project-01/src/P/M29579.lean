import P.M18148
import P.M08631
import P.M07708
set_option autoImplicit false

namespace w675311
open NumberField w341306

theorem w556288 : v119115 → w099156 → w878110 := by
  intro o w302158 N r
  obtain ⟨c₀, h⟩ := w302158 r
  refine ⟨c₀ ^ N + c₀ * N + c₀ + 2, fun K _ _ hr M D g w109557 hg => ?_⟩
  generalize hc : c₀ ^ N + c₀ * N + c₀ + 2 = c
  have d := w812874.v560712 K
  have q := Nat.zero_le (c₀ ^ N)
  have q' := Nat.zero_le (c₀ * N)
  have D1 : (1 : ℝ) ≤ D := by exact_mod_cast w109557
  obtain ⟨h1, h2⟩ := h K hr (D ^ 2) (Nat.pow_pos w109557)
  obtain ⟨γ, t, t0, t1, a, b⟩ := w206172.v044035 o.w927024 g w109557 (v489348 (c₀ * (D ^ 2 : ℕ) * |(discr K : ℝ)| ^ c₀))
    ⟨isIntegral_zero, fun ι => by rw [map_zero, norm_zero]; positivity⟩ h1 h2 hg
  refine ⟨γ, t, t0, t1.trans ?_, fun O v i j => by simpa only [Nat.cast_one, one_mul] using a O v i j, fun i j => ⟨(b i j).1, fun ι => ((b i j).2 ι).trans ?_⟩⟩
  · rw [mul_pow, ← pow_mul, ← Nat.cast_pow]
    exact w812874.up d (by omega) (by omega)
  · rw [mul_pow, ← mul_assoc, Nat.cast_pow]
    exact mul_le_mul (w812874.up D1 (by omega) (by omega)) (pow_le_pow_right₀ d (by omega)) (by positivity) (by positivity)

end w675311
