import P.M24923
import P.M31771
import P.M12911
import P.M04026

noncomputable section

open Set Filter Topology
open scoped LaurentSeries

namespace w439130.w705092.w303889
open w742786

variable {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ a : A} {b : Fin k → A}

theorem w268496 (hb : v359387 φ b) (hk : 0 < k)
    (w000881 : ∀ᶠ T in cofinite, (w715738 φ T).ncard = k) {β : ℂ}
    (h : ∀ y, Tendsto (fun T => ∑ᶠ x ∈ w715738 φ T, x y * x a) (𝓝[≠] β) (𝓝 0)) : ∀ x ∈ w715738 φ β, x a = 0 := by
  intro x hx
  by_contra hxa
  have hβ := hb.w181864 β
  obtain ⟨y, hy, hy'⟩ := w898936 (hβ.subset (sdiff_subset (t := {x}))) (x := x) (by simp)
  set v : A := algebraMap ℂ A (x a)⁻¹ * y with w573381
  have h₁ : x (v * a) = 1 := by simp [w573381, hy, hxa]
  have h₀ : ∀ q ∈ w715738 φ β, 0 ≤ (q (v * a)).re := fun q hq => by
    rcases eq_or_ne q x with rfl | w713276
    · simp [h₁]
    · simp [w573381, hy' q ⟨hq, w713276⟩]
  have hε : (0 : ℝ) < 1 / (2 * k) := by positivity
  have w795422 : ∀ w q : A →ₐ[ℂ] ℂ, ‖w (v * a) - q (v * a)‖ < 1 / (2 * k) →
      (q (v * a)).re ≤ (w v * w a).re + 1 / (2 * k) := fun w q hw => by
    have := (abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt hw)).1
    rw [Complex.sub_re, map_mul w] at this
    linarith
  obtain ⟨T, hT, hcard, w264725, hex⟩ := ((((Complex.continuous_re.tendsto 0).comp (h v)).eventually
    (eventually_lt_nhds (show (0 : ℂ).re < 1 / 2 by simp))).and ((w000881.filter_mono (nhdsNE_le_cofinite β)).and
      (((hb.w732273 β (fun _ : Unit => v * a) hε).and
        (hb.w835179 hk hβ hx (fun _ : Unit => v * a) hε)).filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨w₀, hw₀, w752278⟩ := hex hcard
  have hfin := hb.w181864 T
  rw [Function.comp_apply, finsum_mem_eq_finite_toFinset_sum _ hfin, Complex.re_sum] at hT
  have hsum := Finset.single_le_sum (f := fun w : A →ₐ[ℂ] ℂ => (w v * w a).re + 1 / (2 * k)) (fun w hw => by
    obtain ⟨q, hq, hq'⟩ := w264725 w (hfin.mem_toFinset.1 hw)
    exact (h₀ q hq).trans (w795422 w q (hq' ()))) (hfin.mem_toFinset.2 hw₀)
  have w313712 := w795422 w₀ x (w752278 ())
  rw [Finset.sum_add_distrib, Finset.sum_const, ← ncard_eq_toFinset_card _ hfin, hcard, nsmul_eq_mul,
    show (k : ℝ) * (1 / (2 * k)) = 1 / 2 by field_simp] at hsum
  rw [h₁, Complex.one_re] at w313712
  linarith

theorem w202372 (hb : v359387 φ b) {β : ℂ} (h : ∀ x ∈ w715738 φ β, x a = 0) :
    a ∈ (Ideal.span {φ - algebraMap ℂ A β}).radical := by
  rw [Ideal.radical_eq_sInf]
  refine Ideal.mem_sInf.2 fun {P} hP => ?_
  obtain ⟨x, hx, rfl⟩ := hb.w814046 β P hP.2 (hP.1 (Ideal.mem_span_singleton_self _))
  exact h x hx

end w439130.w705092.w303889
