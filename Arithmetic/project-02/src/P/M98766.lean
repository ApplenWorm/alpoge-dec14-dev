import P.M55303

namespace w439130.w285463.v296206
open CategoryTheory AlgebraicGeometry v861911 w919280 Filter

namespace w273237
variable {X : Scheme.{0}} [IsIntegral X] {y : X} {f g : X.functionField}

theorem v964276 (h : w784698 y f) (h' : w784698 y g) : w784698 y (f / g) :=
  ⟨div_ne_zero h.1 h'.1, by rw [div_eq_mul_inv]; exact mul_mem h.2.1 h'.2.2,
    by rw [inv_div, div_eq_mul_inv]; exact mul_mem h'.2.1 h.2.2⟩

theorem mul (h : w784698 y f) (h' : w784698 y g) : w784698 y (f * g) :=
  ⟨mul_ne_zero h.1 h'.1, mul_mem h.2.1 h'.2.1, by rw [mul_inv]; exact mul_mem h.2.2 h'.2.2⟩

end w273237
open w273237

theorem w273237 : w222915 := by
  intro b Φ
  have l := b.w546907 Φ.X
  have co : w538774 Φ.f := fun y => by
    obtain ⟨U, h, a, m, -, u⟩ := Φ.w399135 y
    filter_upwards [U.1.2.mem_nhds m, (l.1 _).2.1.mem_nhds (u y m)] with z hz e
    have := v964276 (u z hz) e
    rwa [div_div_div_cancel_left' _ _ (div_ne_zero_iff.1 (u y m).1).1] at this
  refine ⟨co, fun y => ?_, fun y => ?_⟩
  · filter_upwards [co y, (b.w859975 Φ.tow919280 y).2.1] with z e e'
    have := v964276 e' e
    rwa [div_div_div_comm] at this
  obtain ⟨U, h, a, m, k, u⟩ := Φ.w399135 y
  obtain ⟨n, n'⟩ := div_ne_zero_iff.1 (u y m).1
  obtain ⟨r, r'⟩ := l.2.2 U h a y m
  refine ⟨?_, ?_⟩
  · have := mul_mem r (u y m).2.2
    rwa [← div_eq_mul_inv, div_div_cancel₀ n] at this
  · have s : y ∈ Set.range Φ.z ↔ y ∉ Φ.X.basicOpen a := by
      rw [← Φ.z.isClosedEmbedding.isClosed_range.closure_eq, ← Φ.z.support_ker, SetLike.mem_coe,
        Scheme.IdealSheafData.mem_support_iff_of_mem m, k, Scheme.zeroLocus_span, Scheme.zeroLocus_singleton]
      rfl
    rw [s, not_not, ← r']
    refine ⟨fun e => ?_, fun e => ?_⟩
    · have := mul (u y m) e
      rwa [div_mul_cancel₀ _ n'] at this
    · have := v964276 e (u y m)
      rwa [div_div_cancel₀ n] at this

end w439130.w285463.v296206
