import P.M18942

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857
open w772194 (v506607 w142498)

namespace w445731

variable {X ι : Type} [TopologicalSpace X] [Fintype ι] {n : ℕ} {U : w166840 X n} {f : ι → X → ℂ}

theorem w827818 {Δ : MvPolynomial (Fin n) ℂ} {ξ : v506607 n} (hξ : MvPolynomial.eval ξ Δ ≠ 0) (v : v506607 n) :
    {s : ℂ | MvPolynomial.eval (ξ + s • v) Δ = 0}.Finite := by
  let P : Polynomial ℂ := MvPolynomial.aeval (fun i => Polynomial.C (ξ i) + Polynomial.C (v i) * Polynomial.X) Δ
  have hP : ∀ s : ℂ, P.eval s = MvPolynomial.eval (ξ + s • v) Δ := fun s => by
    simp only [P]
    clear hξ P
    induction Δ using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp, mul_comm s]
  have h0 : P ≠ 0 := fun h => hξ (by simpa [h] using (hP 0).symm)
  simpa only [Polynomial.IsRoot, hP] using Polynomial.finite_setOfPred_isRoot h0

theorem w674333 (sh : w742713) (hU : U.w169128) (hf : ∀ i, U.w750543 (f i)) (ξ v : v506607 n) {s : ℂ}
    (hs : MvPolynomial.eval (ξ + s • v) U.Δ ≠ 0) : ∃ (k : ℕ) (g : Fin k → ℂ → ℂ), (∀ i, AnalyticAt ℂ (g i) s) ∧
      ∀ᶠ z in 𝓝 s, ∑ᶠ x ∈ U.v288850 (ξ + z • v), v728589 f x = v728589 g z := by
  obtain ⟨r, hr, σ, -, h1, h2⟩ := w653116 sh hU hs
  have hl : Differentiable ℂ fun z : ℂ => ξ + z • v := by fun_prop
  have ho : IsOpen ((fun z : ℂ => ξ + z • v) ⁻¹' ball (ξ + s • v) r) := isOpen_ball.preimage hl.continuous
  have hm := ho.mem_nhds (show s ∈ _ from mem_ball_self hr)
  let e := Fintype.equivFin (Fin U.v957260 × ι)
  refine ⟨_, fun j z => f (e.symm j).2 (σ (e.symm j).1 (ξ + z • v)), fun j => ?_, ?_⟩
  · exact ((hf _ _ _ (h1 _)).comp hl.differentiableOn fun _ hz => hz).analyticAt hm
  · filter_upwards [hm] with z hz
    rw [w583274 (h2 _ hz)]
    simp only [v728589, w772194.w142498]
    rw [e.symm.sum_comp fun j => ‖f j.2 (σ j.1 (ξ + z • v))‖ ^ 2, Fintype.sum_prod_type]

theorem w886382 (sh : w742713) (hU : U.w169128) {m : ℕ} (hf : ∀ i, f i ∈ U.v832321 ((m : ℝ) • U.α))
    (ξ v : v506607 n) : ∃ C : ℝ, ∀ s : ℂ, ∑ᶠ x ∈ U.v288850 (ξ + s • v), v728589 f x ≤ C * (1 + ‖s‖ ^ 2) ^ m := by
  choose C hC using fun i => (hf i).2.2
  have hK : ∀ s : ℂ, 1 + w142498 (ξ + s • v) ≤ (1 + 2 * w142498 ξ + 2 * w142498 v) * (1 + ‖s‖ ^ 2) := fun s => by
    have h := w785054 ξ (s • v)
    rw [w124187] at h
    nlinarith [w584610 v, mul_nonneg (w584610 ξ) (sq_nonneg ‖s‖), sq_nonneg ‖s‖]
  have hK₀ : 0 ≤ 1 + 2 * w142498 ξ + 2 * w142498 v := by linarith [w584610 ξ, w584610 v]
  refine ⟨U.v957260 * ((∑ i, |C i|) * (1 + 2 * w142498 ξ + 2 * w142498 v) ^ m), fun s => ?_⟩
  by_cases hs : MvPolynomial.eval (ξ + s • v) U.Δ = 0
  · rw [w266021 hU hs, finsum_mem_empty]
    positivity
  obtain ⟨r, hr, σ, -, h1, h2⟩ := w653116 sh hU hs
  have hm := mem_ball_self (x := ξ + s • v) hr
  rw [w583274 (h2 _ hm), mul_assoc, mul_assoc, ← mul_pow, Finset.sum_mul]
  refine (Finset.sum_le_card_nsmul _ _ (∑ i, |C i| * ((1 + 2 * w142498 ξ + 2 * w142498 v) * (1 + ‖s‖ ^ 2)) ^ m)
    fun j _ => Finset.sum_le_sum fun i _ => ?_).trans_eq (by simp)
  have h := hC i _ ((h1 j).2.2 _ hm).1
  rw [Pi.smul_apply, smul_eq_mul, w313124, ((h1 j).2.2 _ hm).2] at h
  have h0 := w754003 (ξ + s • v)
  exact h.trans (mul_le_mul (le_abs_self _) (pow_le_pow_left₀ h0.le (hK s) m) (by positivity) (abs_nonneg _))

end w445731

end w439130.w705092.v776857
