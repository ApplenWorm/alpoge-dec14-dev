module
public import P.M96793
public import P.M94570
public import P.M76276
public import P.M76535
public import P.M98046
public import P.M10733
public import P.M65203
import P.M71365

@[expose] public section


noncomputable section
namespace w387988.w607049
open NumberField Height Module MvPolynomial

theorem w772743 {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k}
    {r : ℕ} {w316707 : Type} [Fintype w316707] {ρ : w316707 → MvPolynomial (Fin (r + 1)) k} (ω : w352902 ρ)
    (hD : w605312 g θ ρ ω) {F : Type} [Field F] [Algebra k F] (o : Fin (r + 1)) {ι : Type}
    [Fintype ι] (T : Finset ι)
    (w528699 : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : w439130.V.w618655.w991101 T w528699 x) (m : ℕ)
    (hm : ∀ i ∉ T, w439130.V.w618655.v992012 m (w528699 i)) (hcard : Fintype.card ι ≤ m) (hgm : g ≤ m)
    (w972207 : Fin (r + 1) → ι) (w178794 : ι) (w272242 : x w178794 = algebraMap k F θ) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (w738511 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (w528699 i) = 0) (w162378 : w w178794 = algebraMap F (MvPowerSeries T F) (x w178794))
    (hnew : ∀ h : MvPolynomial ι ℤ, w439130.V.w618655.v992012 (w618655.w673006 m) h →
      aeval (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) h ≠ 0 →
        aeval x h ≠ 0)
    {n : ℕ} (ν : Fin n ≃ T) (I : Fin n → Fin ω.g) (hI : w030988 ω o w w972207 ν I ≠ 0) :
    MvPowerSeries.constantCoeff (w030988 ω o w w972207 ν I) ≠ 0 := by
  classical
  obtain ⟨J, A, w513829, hA, hJx, w817069⟩ :=
    w782690.w859712 T w528699 x hx m hm hcard w w738511 hw
  have hn : n ≤ m := by
    rw [← Fintype.card_fin n, Fintype.card_congr ν, Fintype.card_coe]
    exact T.card_le_univ.trans hcard
  have hm1 : 1 ≤ m := by have := hD.w849612; omega
  have hs := w726380.w810789 (w601201 := A) hD hgm o w972207 w178794 w272242 w162378 hA w817069 ν I
  exact hs.w339244 hw0 hJx hI fun P hP =>
    hnew P (hP.mono (w726380.w656786 hm1 hn))

theorem w240330 {g : ℕ} {k : Type} [Field k]
    [NumberField k] {θ : k} {r : ℕ} {w316707 : Type} [Fintype w316707]
    {ρ : w316707 → MvPolynomial (Fin (r + 1)) k} (ω : w352902 ρ) (hD : w605312 g θ ρ ω)
    {F : Type} [Field F] [Algebra k F] (o : Fin (r + 1)) {ι : Type} [Fintype ι] (T : Finset ι)
    (w528699 : ι → MvPolynomial ι ℤ) (x : ι → F)
    (hx : w439130.V.w618655.w991101 T w528699 x) (m : ℕ) (hm : ∀ i ∉ T, w439130.V.w618655.v992012 m (w528699 i))
    (hcard : Fintype.card ι ≤ m) (hgm : g ≤ m) (w972207 : Fin (r + 1) → ι) (w178794 : ι)
    (w272242 : x w178794 = algebraMap k F θ) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (w738511 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (w528699 i) = 0) (w162378 : w w178794 = algebraMap F (MvPowerSeries T F) (x w178794))
    (hnew : ∀ h : MvPolynomial ι ℤ, w439130.V.w618655.v992012 (w618655.w673006 m) h →
      aeval (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) h ≠ 0 →
        aeval x h ≠ 0)
    {n : ℕ} (ν : Fin n ≃ T) (I₀ : Fin n → Fin ω.g)
    (h₀ : MvPowerSeries.constantCoeff (w030988 ω o w w972207 ν I₀) ≠ 0) {c : ℕ}
    (R : Fin c → Fin n → Fin ω.g) (C : Fin c → T)
    (hR : (Matrix.of fun i j =>
      MvPowerSeries.pderiv (C j) (w094978 ω o w w972207 ν I₀ (R i))).det ≠ 0) :
    MvPowerSeries.constantCoeff (Matrix.of fun i j =>
      MvPowerSeries.pderiv (C j) (w094978 ω o w w972207 ν I₀ (R i))).det ≠ 0 := by
  classical
  obtain ⟨J, A, w513829, hA, hJx, w817069⟩ :=
    w782690.w859712 T w528699 x hx m hm hcard w w738511 hw
  have hTm : T.card ≤ m := T.card_le_univ.trans hcard
  have hn : n ≤ m := by
    rw [← Fintype.card_fin n, Fintype.card_congr ν, Fintype.card_coe]
    exact hTm
  have hm1 : 1 ≤ m := by have := hD.w849612; omega
  have hC : Function.Injective C := by
    intro i j hij
    by_contra w713276
    exact hR (Matrix.det_zero_of_column_eq w713276 fun l => by simp [hij])
  have hc : c ≤ m := by
    have h := Fintype.card_le_of_injective C hC
    rw [Fintype.card_fin, Fintype.card_coe] at h
    exact h.trans hTm
  set μ := w030988 ω o w w972207 ν
  have hs := fun I => w726380.w810789 (w601201 := A) hD hgm o w972207 w178794 w272242 w162378 hA w817069 ν I
  have w557112 := w726380.v686540.det (M := Matrix.of fun i j =>
      μ I₀ * MvPowerSeries.pderiv (C j) (μ (R i)) - μ (R i) * MvPowerSeries.pderiv (C j) (μ I₀))
    fun i j => ((hs I₀).mul ((hs (R i)).v282541 hcard w513829 hA w817069 (C j))).v121055
      ((hs (R i)).mul ((hs I₀).v282541 hcard w513829 hA w817069 (C j)))
  have heq : (Matrix.of fun i j =>
      μ I₀ * MvPowerSeries.pderiv (C j) (μ (R i)) - μ (R i) * MvPowerSeries.pderiv (C j) (μ I₀)) =
      (μ I₀ ^ 2) • Matrix.of fun i j =>
        MvPowerSeries.pderiv (C j) (w094978 ω o w w972207 ν I₀ (R i)) := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, w094978]
    rw [w726380.w423179 h₀]
  rw [heq, Matrix.det_smul, Fintype.card_fin] at w557112
  have hu : IsUnit ((μ I₀ ^ 2) ^ c) :=
    ((MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h₀)).pow 2).pow c
  have hcc := w557112.w339244 hw0 hJx (fun h0 => hR (hu.mul_right_eq_zero.mp h0))
    fun P hP =>
      hnew P (hP.mono (w726380.w030335 hm1 hn hc))
  rw [map_mul] at hcc
  exact right_ne_zero_of_mul hcc

end w387988.w607049
