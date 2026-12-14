import P.M36065
import P.M85140

noncomputable section

namespace w439130.w902588.w281130

open Module
open scoped NNReal Classical

theorem w141413 : w341219 := by
  intro G K L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ
  obtain ⟨c0, w196225, w986290, hxy⟩ := (hM.par β).2.2 hβ
  have v2 : M.v (S.w224517 β).1 (M.par β) = b.1 c0 := by
    rw [← hM.ext (S.w224517 β).1, ← hxy, map_mul, (K.coord L Ω F t hB X b S M hM _).2.2.1, mul_one]
  have nz : ∀ {c : Ω}, c ≠ 0 → b.1 c ≠ 0 := fun h => (map_ne_zero _).mpr h
  have sq : ∀ c, c ≠ 0 → 2 * w553964 (b.1 c) = M.v725453 β → b.1 c ^ 2 = b.1 c0 := fun c hc h => by
    rw [w289150.v725453, v2, ← Nat.cast_two, ← w814998] at h
    exact le_antisymm ((w240364 (nz w196225) (pow_ne_zero _ (nz hc))).mp h.ge)
      ((w240364 (pow_ne_zero _ (nz hc)) (nz w196225)).mp h.le)
  have mid : ∀ c, c ≠ 0 → 2 * w553964 (b.1 c) = M.v725453 β → M.w698470 b.1 β c := fun c hc h => by
    have c1 : b.1 c < 1 := by rwa [← sq c hc h, pow_lt_one_iff two_ne_zero] at w986290
    refine ⟨c1, fun _ => ?_⟩
    rw [v2, ← sq c hc h, pow_two]
    exact mul_lt_of_lt_one_left (pos_iff_ne_zero.mpr (nz hc)) c1
  refine ⟨?_, mid, ?_, ?_⟩
  · obtain ⟨c, rfl⟩ := hB.v263823 c0 two_pos
    exact ⟨c, fun h => w196225 (by simp [h]), by rw [w289150.v725453, v2, map_pow, w814998, Nat.cast_two]⟩
  · rintro m m' ⟨c, hc, h1, h2⟩ ⟨c', hc', w860464, h2'⟩
    obtain ⟨m₀, -, hu⟩ := K.middle L Ω F t hB X b S M hM β c hc (mid c hc h1)
    exact (hu c m rfl h2).trans (hu c' m' ((pow_left_inj₀ zero_le zero_le two_ne_zero).mp
      ((sq c' hc' w860464).trans (sq c hc h1).symm)) h2').symm
  · rintro m ⟨c, hc, h1, h2, h3⟩
    refine ⟨c, hc, h1.trans ((K.coord L Ω F t hB X b S M hM β).2.2.2 hβ).2.symm, ?_, M.w873980 β ▸ h3⟩
    have cF : algebraMap Ω F c ≠ 0 := (map_ne_zero _).mpr hc
    have x0 : M.par β ≠ 0 := fun h => h2.v915263 (by rw [h, zero_div])
    rw [show M.par (S.w224517 β) / algebraMap Ω F c = (c0 / c ^ 2) • (M.par β / algebraMap Ω F c)⁻¹ by
      rw [Algebra.smul_def, map_div₀, ← hxy, map_pow]
      field_simp]
    exact h2.v308409.v106221 (by rw [map_div₀, map_pow, sq c hc h1, div_self (nz w196225)])

end w439130.w902588.w281130
