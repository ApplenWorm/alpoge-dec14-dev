import P.M10377

noncomputable section

namespace w439130.w705092.v651840

open w772194 (w566298 w316825 w095509 w823998)

section
open w772194
open scoped ContDiff

theorem w935206 (m : ℕ) {k : WithTop ℕ∞} : ContDiff ℝ k (w142498 : v506607 m → ℝ) := by
  have h : (w142498 : v506607 m → ℝ) = fun z => ∑ i, ‖z i‖ ^ 2 := rfl
  rw [h]
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

theorem w933700 {m : ℕ} (w : v506607 m) : 0 ≤ w142498 w :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem w617247 (δ : ℝ) :
    deriv (fun t : ℝ => Real.log (δ + t)) = fun t => (δ + t)⁻¹ := by
  funext t
  rw [deriv_comp_const_add Real.log δ t, Real.deriv_log]

theorem w927755 (δ t : ℝ) (h : δ + t ≠ 0) :
    deriv (deriv (fun t : ℝ => Real.log (δ + t))) t = -((δ + t) ^ 2)⁻¹ := by
  rw [w617247]
  have h2 : HasDerivAt (fun s : ℝ => (δ + s)⁻¹) (-1 / (δ + t) ^ 2) t :=
    ((hasDerivAt_id' t).const_add δ).inv h
  rw [h2.deriv]
  ring

theorem w913379 {m : ℕ} (w u : v506607 m) :
    ‖star w ⬝ᵥ u‖ ^ 2 ≤ w142498 w * w142498 u := by
  have h1 : ‖star w ⬝ᵥ u‖ ≤ ∑ i, ‖w i‖ * ‖u i‖ := by
    unfold dotProduct
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp
  calc ‖star w ⬝ᵥ u‖ ^ 2 ≤ (∑ i, ‖w i‖ * ‖u i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑ i, ‖w i‖ ^ 2) * ∑ i, ‖u i‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem w789527 (hL : w566298) {n m : ℕ} (δ : ℝ) (hδ : 0 < δ) (g : v506607 n → v506607 m)
    (y : v506607 n) (hg : AnalyticAt ℂ g y) :
    ContDiffAt ℝ ∞ (fun z => Real.log (δ + w142498 (g z))) y ∧ ∀ v,
      w292380 (fun z => Real.log (δ + w142498 (g z))) y v =
        w142498 (fderiv ℂ g y v) / (δ + w142498 (g y)) -
          ‖star (g y) ⬝ᵥ fderiv ℂ g y v‖ ^ 2 / (δ + w142498 (g y)) ^ 2 := by
  have hpos : ∀ w : v506607 m, δ + w142498 w ≠ 0 := fun w => by
    have := w933700 w
    exact ne_of_gt (by linarith)
  have w613870 : ∀ (k : WithTop ℕ∞) (s : ℝ), δ + s ≠ 0 →
      ContDiffAt ℝ k (fun t : ℝ => Real.log (δ + t)) s := fun k s hs =>
    (contDiffAt_const.add contDiffAt_id).log hs
  have hF : ∀ (k : WithTop ℕ∞) (w : v506607 m),
      ContDiffAt ℝ k (fun w : v506607 m => Real.log (δ + w142498 w)) w := fun k w =>
    (contDiffAt_const.add (w935206 m).contDiffAt).log (hpos w)
  have hcomp : (fun z => Real.log (δ + w142498 (g z))) =
      (fun w : v506607 m => Real.log (δ + w142498 w)) ∘ g := rfl
  constructor
  · have w939040 : ContDiffAt ℝ ∞ g y := hg.contDiffAt.restrict_scalars ℝ
    exact (hF ∞ (g y)).comp y w939040
  · intro v
    rw [hcomp, hL.2.1 (v506607 n) (v506607 m) _ g y v (hF 2 (g y)) hg]
    have h3 := hL.2.2.1 (v506607 m) (fun t : ℝ => Real.log (δ + t)) w142498 (g y) (fderiv ℂ g y v)
      ((w935206 m).contDiffAt) (w613870 2 _ (hpos (g y)))
    have h4 := hL.2.2.2 m (g y) (fderiv ℂ g y v)
    have h5 : (fun w : v506607 m => Real.log (δ + w142498 w)) =
        (fun t : ℝ => Real.log (δ + t)) ∘ w142498 := rfl
    rw [h5, h3, w927755 δ _ (hpos (g y)), w617247, h4.1, h4.2]
    ring

theorem w041294 (hL : w566298) {n : ℕ} (δ : ℝ) (hδ : 0 < δ) {ι : Type} [Fintype ι]
    (G : v506607 n → ι → ℂ) (y : v506607 n) (hG : ∀ i, AnalyticAt ℂ (fun z => G z i) y) :
    ContDiffAt ℝ ∞ (fun z => Real.log (δ + w142498 (G z))) y ∧
      ∀ v, 0 ≤ w292380 (fun z => Real.log (δ + w142498 (G z))) y v := by
  set e := Fintype.equivFin ι
  set g : v506607 n → v506607 (Fintype.card ι) := fun z k => G z (e.symm k) with w799495
  have hg : AnalyticAt ℂ g y := AnalyticAt.pi fun k => hG (e.symm k)
  have hsum : (fun z => Real.log (δ + w142498 (G z))) = fun z => Real.log (δ + w142498 (g z)) := by
    funext z
    congr 2
    exact Fintype.sum_equiv e _ _ fun i => by simp [w799495]
  rw [hsum]
  obtain ⟨h1, h2⟩ := w789527 hL δ hδ g y hg
  refine ⟨h1, fun v => ?_⟩
  rw [h2 v]
  have hN := w933700 (g y)
  have hU := w933700 (fderiv ℂ g y v)
  have hcs := w913379 (g y) (fderiv ℂ g y v)
  have hD : 0 < δ + w142498 (g y) := by linarith
  rw [sub_nonneg, div_le_div_iff₀ (by positivity) hD]
  have hs : ‖star (g y) ⬝ᵥ fderiv ℂ g y v‖ ^ 2 ≤ (δ + w142498 (g y)) * w142498 (fderiv ℂ g y v) := by
    nlinarith
  calc ‖star (g y) ⬝ᵥ fderiv ℂ g y v‖ ^ 2 * (δ + w142498 (g y))
      ≤ (δ + w142498 (g y)) * w142498 (fderiv ℂ g y v) * (δ + w142498 (g y)) :=
        mul_le_mul_of_nonneg_right hs hD.le
    _ = w142498 (fderiv ℂ g y v) * (δ + w142498 (g y)) ^ 2 := by ring

theorem w861815 (hL : w566298) {n : ℕ} (δ : ℝ) (hδ : 0 < δ) (l : v506607 n → ℂ)
    (y : v506607 n) (hl : AnalyticAt ℂ l y) :
    ContDiffAt ℝ ∞ (fun z => Real.log (δ + ‖l z‖ ^ 2)) y ∧ ∀ v,
      w292380 (fun z => Real.log (δ + ‖l z‖ ^ 2)) y v =
        δ * ‖fderiv ℂ l y v‖ ^ 2 / (δ + ‖l y‖ ^ 2) ^ 2 := by
  set g : v506607 n → v506607 1 := fun z _ => l z with w799495
  have hg : AnalyticAt ℂ g y := AnalyticAt.pi fun _ => hl
  have hn : ∀ z, w142498 (g z) = ‖l z‖ ^ 2 := fun z => by simp [w142498, w799495]
  have hsum : (fun z => Real.log (δ + ‖l z‖ ^ 2)) = fun z => Real.log (δ + w142498 (g z)) := by
    funext z
    rw [hn]
  have hd : fderiv ℂ g y = ContinuousLinearMap.pi fun _ => fderiv ℂ l y :=
    fderiv_pi fun _ => hl.differentiableAt
  rw [hsum]
  obtain ⟨h1, h2⟩ := w789527 hL δ hδ g y hg
  refine ⟨h1, fun v => ?_⟩
  rw [h2 v, hn, hd]
  have hD : 0 < δ + ‖l y‖ ^ 2 := by positivity
  simp only [w142498, dotProduct, Fin.sum_univ_one, ContinuousLinearMap.pi_apply, Pi.star_apply,
    w799495, norm_mul, norm_star, mul_pow]
  field_simp
  ring

end

theorem w343420 : w665948 := by
  intro K n y δ hδ
  exact ⟨fun ι _ G hG => w041294 K.w292380 δ hδ G y hG,
    fun l hl => w861815 K.w292380 δ hδ l y hl⟩

end w439130.w705092.v651840
