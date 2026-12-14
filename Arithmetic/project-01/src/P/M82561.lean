import P.M39739
import P.M58861
import P.M93986
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open w341306 w341306.w776185
namespace w675311.w776185
namespace w222120
theorem v479243 {Ψ w306442 : ℂ → ℝ} {t₀ : ℂ} {κ : ℝ} (h : v788731 Ψ t₀ κ) (e : ∀ᶠ t in 𝓝 t₀, Ψ t = w306442 t) : v788731 w306442 t₀ κ := by
  obtain ⟨g, C, a, b, c⟩ := h
  exact ⟨g, C, a, b.trans e.self_of_nhds, (c.and e).mono fun _ h => h.1.trans_eq h.2⟩
theorem w113447 {k m : ℕ} (ι : EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] w807669) (u : Fin m → EuclideanSpace ℂ (Fin k)) :
    w923969 (fun a => ι (u a)) = w923969 u :=
  congrArg (fun M : Matrix (Fin m) (Fin m) ℂ => M.det.re) (Matrix.ext fun _ _ => ι.inner_map_map _ _)
end w222120

open w341589 w222120 in
theorem w738027 : w248145 → w334738 fun _ J _ _ _ D => w056596.v761359 J D.ϑ ∧ w056596.first J D.ϑ := by
  intro o σ J J' _ _ D hD
  refine ⟨fun p U G G' P hc y hy j m v z pos w => ?_, fun p U G G' P hc y hy n0 w => ?_⟩
  all_goals
    obtain ⟨k, O, θ, x, w983405, hi, h⟩ := o.w284653 σ J J' D hD p U G G' P hc y hy
    obtain ⟨-, -, ι, hι⟩ := h y w983405
  · have e0 : y + (0 : ℂ) • w = y := by simp
    simp only [hι, w113447] at pos
    refine v479243 (o.w171972 _ _ k O θ _ (o.C1 _ _ k O θ _ hi).1 m (fun t => y + t • w) 0
      (fun a t => (List.ofFn fun i => θ t (v a i)).prod *ᵥ x t) (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
      (by simpa only [e0] using w983405) (fun a => ⟨w341589.gen θ x _ j (v a), fun v₀ => ?_⟩) (by simpa only [e0] using pos))
      ((w502780.w305471 hi.isOpen w983405 w).mono fun t ht => ?_)
    · have q := z a v₀
      rw [hι, v639272] at q
      simp only [e0]
      exact congrArg WithLp.ofLp (ι.injective (q.trans (map_zero ι).symm))
    · obtain ⟨-, -, ι, hι⟩ := h _ ht
      simp only [hι, w113447]
  · have x0 : x y ≠ 0 := fun e => n0 (by
      rw [hι, v665726, e]
      exact map_zero ι)
    have s := o.w805104 _ _ k O θ _ hi y w983405 x rfl x0 w
    rw [hι, hι, v639272, v665726, v665726, LinearIsometry.norm_map, LinearIsometry.norm_map, ← w770535, ← w770535]
    refine v479243 s ((w502780.w305471 hi.isOpen w983405 w).mono fun t ht => ?_)
    obtain ⟨-, -, ι, hι⟩ := h _ ht
    simp only [hι, v665726, LinearIsometry.norm_map, w770535]

end w675311.w776185
