import P.M45289
import P.M08631
import P.M07708
set_option autoImplicit false

namespace w675311.E
open NumberField Module w341306 w341306.w618655

theorem w239372 : v119115 → w990209 → w424664 → w136643 := by
  rintro o e ⟨c, h⟩
  refine ⟨fun σ => σ + (c + 3), ((e.w382273 id fun _ => c + 3).2 .id (.const _)).1, fun σ N hN K _ _ M D g w109557 hg => ?_⟩
  have d := w812874.v560712 K
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  have D1 : (1 : ℝ) ≤ D := by exact_mod_cast w109557
  obtain ⟨h1, h2⟩ := h K (D ^ 2) (Nat.pow_pos w109557)
  generalize |(discr K : ℝ)| = x at d h1 h2 ⊢
  generalize finrank ℚ K = r at r1 h1 h2 ⊢
  have p : 0 ≤ w236842 c r x := (zero_le_one.trans d).trans (e.w848280 c 0 r 0 0 x 0 r1 d).1
  have w396367 := one_le_mul_of_one_le_of_one_le D1 d
  obtain ⟨γ, t, t0, t1, a, b⟩ := w206172.v044035 o.w927024 g w109557 (v489348 ((D ^ 2 : ℕ) * w236842 c r x))
    ⟨isIntegral_zero, fun ι => by rw [map_zero, norm_zero]; positivity⟩ h1 h2 hg
  refine ⟨γ, t, t0, t1.trans ((e.w848280 c 0 r 0 N x 0 r1 d).2.2.2.2.1.trans ((e.w848280 (c + N) (σ + (c + 3)) r r 0 x x r1 d).2.2.1 (by omega) le_rfl le_rfl)),
    fun O v i j => by simpa only [Nat.cast_one, one_mul] using a O v i j, fun i j => ⟨(b i j).1, fun ι => ((b i j).2 ι).trans ?_⟩⟩
  have k := e.w848280 0 0 r 0 2 (D * x) 0 r1 w396367
  have w456038 : (D : ℝ) ^ 2 ≤ w236842 (0 + 2) r (D * x) := (pow_le_pow_left₀ (by positivity) ((le_mul_of_one_le_right (by positivity) d).trans k.1) 2).trans k.2.2.2.2.1
  have w475049 := (e.w848280 c c r r 0 x (D * x) r1 d).2.2.1 le_rfl le_rfl (le_mul_of_one_le_left (by linarith) D1)
  rw [Nat.cast_pow]
  exact (mul_le_mul w456038 w475049 p ((sq_nonneg _).trans w456038)).trans ((e.w848280 (0 + 2) c r 0 0 (D * x) 0 r1 w396367).2.2.2.1.trans
    ((e.w848280 (0 + 2 + c + 1) (σ + (c + 3)) r r 0 (D * x) (D * x) r1 w396367).2.2.1 (by omega) le_rfl le_rfl))

end w675311.E
