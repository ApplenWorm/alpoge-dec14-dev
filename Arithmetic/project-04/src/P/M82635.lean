module
public import P.M39924
public import P.M80836
public import P.M78356

@[expose] public section

namespace w387988.v622112


open Polynomial UpperHalfPlane

theorem w302526 {E : Type*} [Field E] (ι : E →+* ℂ) (c : E[X]) (τ : ℍ)
    (x : E) (hx : ι x = w949631 τ) (h0 : w949631 τ ≠ 0) (h1728 : w949631 τ ≠ 1728) (m : ℕ)
    (hm : (m : ℕ∞) ≤ analyticOrderAt (fun z : ℂ => (c.map ι).eval (w949631 (ofComplex z))) (τ : ℂ)) :
    (X - C x) ^ m ∣ c := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact dvd_zero _
  obtain ⟨q, w173639, hq⟩ := c.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hc x
  have w255491 : q.eval x ≠ 0 := fun h => hq (dvd_iff_isRoot.mpr h)
  have w112085 := w800508 w327330 τ
  have w001524 : analyticOrderAt (fun z : ℂ => w949631 (ofComplex z) - w949631 τ) (τ : ℂ) = 1 := by
    rw [w660283 w327330 τ]
    simp [w210149, h0, h1728]
  have hj : AnalyticAt ℂ (fun z : ℂ => w949631 (ofComplex z)) (τ : ℂ) := by
    convert w112085.add (analyticAt_const (v := w949631 τ)) using 1
    funext z
    simp
  have hQa : AnalyticAt ℂ (fun z : ℂ => (q.map ι).eval (w949631 (ofComplex z))) (τ : ℂ) := by
    simpa [coe_aeval_eq_eval] using hj.aeval_polynomial (q.map ι)
  have w070215 : analyticOrderAt (fun z : ℂ => (q.map ι).eval (w949631 (ofComplex z))) (τ : ℂ) = 0 := by
    rw [analyticOrderAt_eq_zero]
    right
    rw [ofComplex_apply, eval_map, ← hx, eval₂_at_apply]
    exact (map_ne_zero ι).mpr w255491
  have hsplit : (fun z : ℂ => (c.map ι).eval (w949631 (ofComplex z))) =
      (fun z : ℂ => w949631 (ofComplex z) - w949631 τ) ^ c.rootMultiplicity x *
        fun z : ℂ => (q.map ι).eval (w949631 (ofComplex z)) := by
    funext z
    conv_lhs => rw [w173639]
    simp [Polynomial.map_mul, Polynomial.map_pow, hx]
  rw [hsplit, analyticOrderAt_mul (w112085.pow _) hQa, analyticOrderAt_pow w112085, w001524, w070215] at hm
  have hle : m ≤ c.rootMultiplicity x := by simpa using hm
  exact (pow_dvd_pow _ hle).trans (pow_rootMultiplicity_dvd c x)

end w387988.v622112
