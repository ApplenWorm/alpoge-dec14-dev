module

public import P.M55670
import P.M90869
import Mathlib.RingTheory.WittVector.DiscreteValuationRing

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial w357961 w357961.w560388.w846893

private theorem w873217 (x y : ℤ) : w439130.v023688 (x * y) ≤ w439130.v023688 x + w439130.v023688 y := by
  unfold w439130.v023688
  have h1 : (1 : ℝ) ≤ max 1 |(x : ℝ)| := le_max_left _ _
  have h2 : (1 : ℝ) ≤ max 1 |(y : ℝ)| := le_max_left _ _
  have h3 : |(x : ℝ)| ≤ max 1 |(x : ℝ)| := le_max_right _ _
  have h4 : |(y : ℝ)| ≤ max 1 |(y : ℝ)| := le_max_right _ _
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  push_cast
  rw [abs_mul]
  exact max_le (by nlinarith) (mul_le_mul h3 h4 (abs_nonneg _) (by linarith))

private theorem w891194 {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : v897773 ι} {s s' : ℕ} (h : V.w016848 s) (hs : s ≤ s') : V.w016848 s' := by
  have hz : (s : ℤ) ≤ s' := by exact_mod_cast hs
  exact ⟨h.1.trans hs, fun i => ⟨(h.2.1 i).1.trans hs, fun a => ((h.2.1 i).2 a).trans hz⟩,
    h.2.2.1.trans hs, fun a => (h.2.2.2 a).trans hz⟩

theorem w349717 : w630442 := by
  intro w517287 J₀ hT hL ι κ _ _ _ ρ D N k n hρ w797783 w995715 hk w844260 J z τ u γ M w513829 hz w970267 hzu hγ hM
    w696391 w840199 H
  have hDz : eval z D ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at w696391
    exact hM w696391
  obtain ⟨V, hVs, w833412, w335354, w770294⟩ := hT ι κ ρ D N hρ w797783 w995715 z w970267 hDz
  set s := w517287 N with hs
  have w580271 : V.w016848 (s + N + 1) := w891194 hVs (by omega)
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have w285666 : (w102716 w517287 J₀ N n : ℝ) = J₀ (s + N + 1) n + 8 * ((s : ℝ) + 1) ^ 2 := by
    simp [w102716, hs]
  have w924275 : (0 : ℝ) ≤ J₀ (s + N + 1) n := Nat.cast_nonneg _
  have hJ₀ : (J₀ (s + N + 1) n : ℝ) ≤ J := by
    have : (0 : ℝ) ≤ 8 * ((s : ℝ) + 1) ^ 2 := by positivity
    linarith
  have w011952 : 8 * ((s : ℝ) + 1) ^ 2 ≤ J := by linarith
  have w632629 : 0 ≤ J := le_trans (by positivity) w011952
  have hzJ : ∀ l, w439130.v023688 (z l) ≤ J / 8 := fun l => by
    have := mul_le_mul_of_nonneg_right (hz l).2.2 w632629
    linarith [(hz l).1]
  have w714124 : w439130.v023688 (eval z V.Δ) ≤ s * J := by
    have h := w401295.w591950 V.Δ z (J / 8) (by linarith) hzJ
    have w463900 := w401295.w182720 V.Δ s hVs.1 hVs.2.2.1 hVs.2.2.2
    have w795580 : (V.Δ.totalDegree : ℝ) ≤ s := by exact_mod_cast hVs.2.2.1
    have e1 : (V.Δ.totalDegree : ℝ) * (J / 8) ≤ s * (J / 8) :=
      mul_le_mul_of_nonneg_right w795580 (by linarith)
    have e2 : (s : ℝ) * (s + 1) ≤ s * (J / 8) := by
      apply mul_le_mul_of_nonneg_left _ hs0
      nlinarith
    nlinarith
  set k' := k + s with hk'
  set M' := M * eval z V.Δ with hM'
  have w655933 : (k' : ℝ) = k + s := by rw [hk']; push_cast; ring
  have w951294 : w439130.v023688 M' ≤ (k' : ℝ) * J := by
    have := w873217 M (eval z V.Δ)
    rw [w655933]
    nlinarith
  have hτ : ∀ l, w439130.v023688 (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l =>
    ⟨(hz l).1, (hz l).2.1, (hz l).2.2.trans (by norm_num)⟩
  refine hL ι V (s + N + 1) k' n w580271 (by omega) (by omega) J z τ u γ M' hJ₀ hτ w833412 hzu hγ
    (mul_ne_zero hM w335354) (dvd_mul_left _ _) w951294 ?_
  intro p _ hp w625033
  have hkp : k < p := lt_of_le_of_lt (by omega) hp
  have w729626 : ¬ (p : ℤ) ∣ M := fun h => w625033 (Dvd.dvd.mul_right h _)
  obtain ⟨P, R, hP1, hR1, w261715, hPz, hPR⟩ := H p hkp w729626
  have w058584 : (k : ℝ) ≤ k' := by exact_mod_cast (show k ≤ k' by omega)
  refine ⟨P, R, w401295.w579604 w058584 hP1, w401295.w579604 w058584 hR1, w261715, hPz,
    ?_⟩
  intro S _ _ x hx
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (w080701.w702044 p) S).injective p
  obtain ⟨w964064, hxu⟩ := hx
  have w818384 : IsUnit (aeval x V.Δ) := WittVector.isUnit_of_coeff_zero_ne_zero _ hxu.ne_zero
  obtain ⟨w992962, w252782⟩ := w770294 (WittVector p S) x w964064 w818384
  exact hPR S x w992962 (w252782.map (WittVector.constantCoeff (p := p) (R := S)))

end w439130.w611278
