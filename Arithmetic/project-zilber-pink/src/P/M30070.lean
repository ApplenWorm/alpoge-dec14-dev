import Mathlib
import P.M98769

namespace v648205

namespace w507089

namespace w413431

variable {A : Type*} [AddCommGroup A]

theorem w798051 (σ : AddMonoid.End A) (n : ℕ) : w917488 σ n * σ = σ * w917488 σ n := by
  unfold w917488
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (pow_mul_comm' σ i)

theorem w293858 (σ : AddMonoid.End A) (n : ℕ) : (1 - σ) * w917488 σ n = 1 - σ ^ n := by
  unfold w917488
  exact mul_neg_geom_sum σ n

theorem w179303 (σ : AddMonoid.End A) (n : ℕ) (hσ : σ ^ n = 1) :
    (w917488 σ n).range ≤ (1 - σ).ker := by
  rintro _ ⟨a, rfl⟩
  change ((1 - σ) * w917488 σ n) a = 0
  rw [w293858, hσ, sub_self]
  rfl

theorem w391202 (σ : AddMonoid.End A) (n : ℕ) (hσ : σ ^ n = 1) :
    (1 - σ).range ≤ (w917488 σ n).ker := by
  rintro _ ⟨a, rfl⟩
  change (w917488 σ n * (1 - σ)) a = 0
  have h : w917488 σ n * (1 - σ) = (1 - σ) * w917488 σ n := by
    rw [mul_sub, sub_mul, mul_one, one_mul, w798051]
  rw [h, w293858, hσ, sub_self]
  rfl

end w413431

end w507089

end v648205
