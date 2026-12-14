module
public import P.M63914

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
namespace w883580
open w357961 w357961.w080701

theorem v298554.w242036 {g : w566519} {L : ℕ} (t : v298554 g L) : (t.trunc t.n).w321324 = t.w114037 g.K := by
  funext m μ
  simp only [v088177.w321324, v298554.trunc, v298554.w114037, v298554.w721853, v298554.n, one_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [min_eq_left (t.anti (Nat.zero_le i)), min_eq_left (t.anti (Nat.zero_le (i + L)))]
  by_cases h : m < t.w785716 i - t.w785716 (i + L) <;> simp [h]

end w883580
