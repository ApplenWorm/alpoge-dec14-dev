module

public import P.M12242
public import P.M76774
public import P.M83020
public import P.M25410

@[expose] public section

namespace w883580

open Real MeasureTheory Filter Topology

theorem w817822 :
    ∃ L : NNReal, LipschitzOnWith L w254366 (Set.Ici 0) := by
  refine ⟨1, LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_⟩
  have hc := w114188
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, w254366, w254366,
    intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x) (C := 1)
    (f := fun u : ℝ => w943886 (exp u) * exp (-u) - 1)
    fun u _ => by rw [Real.norm_eq_abs]; exact w387951 u
  rw [Real.norm_eq_abs, one_mul] at hb
  exact hb

theorem w763139 {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Set.Ioi (0 : ℝ), (w254366 t : ℂ) * Complex.exp (-s * t) =
      1 / s * (((s + 1) ^ 2)⁻¹ * ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-(s + 1))
        - 1 / s) := by
  rw [w254616 hs, w595085 hs,
    w904816 (w := s + 1) (by simp only [Complex.add_re, Complex.one_re]; linarith)]

end w883580
