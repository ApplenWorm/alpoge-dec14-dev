import P.M85516

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857
open w772194 (v506607 w142498)

namespace w866033
variable {X : Type} [TopologicalSpace X] {n : ℕ} {U V : w166840 X n} {J : X → ℂ}

theorem w545128 (sh : w742713) (hU : U.w712291) : U.Indep (fun i x => U.p x i) fun _ => 1 := by
  intro Q hQ
  obtain ⟨ξ, hξ⟩ := w060488 (mul_ne_zero hU.1.1 hQ)
  rw [map_mul] at hξ
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  have hcard := (sh n X U hU.1).2.1
  have hpos : 0 < (U.v288850 ξ).ncard := by
    rw [hcard ξ (left_ne_zero_of_mul hξ), ← hcard _ (hU.1.2.1 x₀ hx₀)]
    exact (ncard_pos (hU.1.2.2.2 _)).2 ⟨x₀, hx₀, rfl⟩
  obtain ⟨x, hx, hp⟩ := nonempty_of_ncard_ne_zero hpos.ne'
  refine ⟨x, hx, one_ne_zero, ?_⟩
  simp only [div_one]
  exact (show U.p x = ξ from hp) ▸ right_ne_zero_of_mul hξ

theorem w849830 (h : U.w575226 V J) (hp : V.p = U.p) : U.w575226 V 1 := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, w268897 1, fun _ _ => one_ne_zero, fun O σ hσ ξ hξ _ => ?_⟩
  have : V.p ∘ σ =ᶠ[𝓝 ξ] id := by
    filter_upwards [hσ.1.mem_nhds hξ] with ζ hζ
    rw [hp]
    exact (hσ.2.2 ζ hζ).2
  rw [this.fderiv_eq, fderiv_id]
  exact LinearMap.det_id

end w866033

theorem w497661 : w324589 := by
  intro k sh w097175 al pa n X _ U g hU hg g₀
  refine ⟨?_, fun f h hf hh hi => ?_⟩
  · obtain ⟨V, J, hV, hp, w713276⟩ := w866033.w469986 k.w357069 sh w097175 al pa hU hg g₀
      (fun i => by simpa only [MvPolynomial.eval_X] using w113339 (U := U) (MvPolynomial.X i))
      (w268897 1) (w866033.w545128 sh hU)
    have hp' : V.p = U.p := by simpa only [div_one] using hp
    exact ⟨V, w866033.w849830 hV hp', hp', fun x hx => (w713276 x hx).1⟩
  · obtain ⟨V, J, hV, hp, w713276⟩ := w866033.w469986 k.w357069 sh w097175 al pa hU hg g₀ hf hh hi
    exact ⟨V, J, hV, fun x hx => ⟨(w713276 x hx).1, (w713276 x hx).2, fun i => by rw [hp]⟩⟩

end w439130.w705092.v776857
