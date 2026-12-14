import P.M73727

noncomputable section

open NumberField Module Polynomial

namespace w439130.w705092.w564828
open v746865

theorem w428199 : w596245 := by
  rintro w887369 d hd ⟨e, rfl⟩
  obtain ⟨B, hB, h⟩ := w887369 e (by omega)
  have hB0 : 0 < B := by linarith
  refine ⟨B * (B * 2), fun M => ?_⟩
  obtain ⟨t, f, ht, hm, w795580, -, -, w800715, w974735, α, hα, β, hβ, w382978, hβα⟩ := h (B * M)
  refine ⟨f, hm, w795580, le_of_mul_le_mul_left (ht.trans w800715) hB0, α, hα, β, hβ, w974735.trans ?_⟩
  have h1 : ‖α‖ ≤ 2 * ‖α - β‖ := by linarith [norm_sub_norm_le α β]
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (w382978.trans (mul_le_mul_of_nonneg_left h1 hB0.le)) hB0.le

end w439130.w705092.w564828
