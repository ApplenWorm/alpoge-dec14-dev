module

public import P.M51952
public import P.M10547
public import P.M47444

@[expose] public section

noncomputable section
namespace w883580.v602443
open w357961 w357961.v746865

variable {A : v746865} (d : v622112 A)

theorem w503909 (R : ℕ) : 0 ≤ (R : ℝ) ^ 2 * Real.log (2 * R) := by
  apply mul_nonneg (by positivity)
  have h : (2 * (R : ℝ)) = ((2 * R : ℕ) : ℝ) := by push_cast; ring
  rw [h]; exact Real.log_natCast_nonneg _

theorem w744163 {C : ℝ} (hC : 200 ≤ C) : d.w719626 C := by
  intro k E p ν 𝔓 hc hp hd hν
  have hm : 200 * (E.w492462 : ℝ) ^ 2 * Real.log (2 * E.w492462) ≤ C * E.w492462 ^ 2 * Real.log (2 * E.w492462) := by
    have := w503909 E.w492462
    nlinarith
  refine ⟨?_, fun v₀ hv₀ hlt => ?_⟩
  · have h := w668174.v812981 d E ν hc hp hd hν (fun _ => 0)
      (fun j hj => w668174.w565553 d E hc hp hj)
    simp only [Finset.sum_const_zero, add_zero] at h
    unfold w945367
    linarith
  · have h := w668174.v812981 d E ν hc hp hd hν
      (fun j => d.w592511 (w258429 (E.z v₀) (E.R v₀)) (w872344 (p.2 / p.1) (E.R v₀))
          ((E.v892529 (v385319 p)).step (E.w492462 - j)) -
        w322504.w553964 ((E.v892529 (v385319 p)).step (E.w492462 - j)) * (E.R v₀ * Real.log |((p.2 / p.1 : ℚ) : ℝ)|))
      (fun j hj => w668174.w921741 d E hp hv₀ hlt hj)
    have hs := w668174.w819661 d (w668174.w093978 E hp) (E.z v₀) (E.R v₀) (p.2 / p.1)
    rw [hs] at h
    unfold w945367
    nlinarith

end w883580.v602443
