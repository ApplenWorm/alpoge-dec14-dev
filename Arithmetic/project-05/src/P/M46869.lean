module
public import P.M02563
public import P.M89840

@[expose] public section

noncomputable section
namespace w439130.w966260.w930355
open NumberField IsDedekindDomain w439130.w966260.Core w439130.w966260.w738162

variable {L : Type} [Field L] [NumberField L]

theorem w300063 (w : w682678 L) : v121985 w (1 : L) = 0 := by
  unfold v121985
  rw [map_one, WithZero.log_one, neg_zero]

theorem w097276 (w : w682678 L) {y : L} (hy : y ≠ 0) : v121985 w y⁻¹ = -v121985 w y := by
  have h := w326852 w hy (inv_ne_zero hy)
  rw [mul_inv_cancel₀ hy, w300063] at h
  omega

theorem w262839 {w : w682678 L} {γ : L ≃ₐ[ℚ] L} (hγ : w827422 w γ) {y : L}
    (hy : w.valuation L y ≤ 1) : w.valuation L (γ y) ≤ 1 := by
  rw [← sub_add_cancel (γ y) y]
  exact Valuation.map_add_le _ (hγ y hy).le hy

theorem w573417 {w : w682678 L} {γ : L ≃ₐ[ℚ] L} (hγ : w827422 w γ) {y : L}
    (hy : w.valuation L y < 1) : w.valuation L (γ y) < 1 := by
  rw [← sub_add_cancel (γ y) y]
  exact Valuation.map_add_lt _ (hγ y hy.le) hy

theorem w474127 {w : w682678 L} {γ : L ≃ₐ[ℚ] L} (hγ : w827422 w γ) {y : L} (hy : y ≠ 0)
    (h : 0 ≤ v121985 w y) : 0 ≤ v121985 w (γ y) :=
  (w536308 w ((map_ne_zero γ).2 hy)).1.1
    (w262839 hγ ((w536308 w hy).1.2 h))

theorem w774425 {w : w682678 L} {γ : L ≃ₐ[ℚ] L} (hγ : w827422 w γ) {y : L} (hy : y ≠ 0)
    (h : 0 < v121985 w y) : 0 < v121985 w (γ y) := by
  have w584796 : γ y ≠ 0 := (map_ne_zero γ).2 hy
  have w573381 : w.valuation L y < 1 := lt_of_le_of_ne ((w536308 w hy).1.2 h.le)
    fun he => by
      have := (w536308 w hy).2.1 he
      omega
  have hv' := w573417 hγ w573381
  have h1 := (w536308 w w584796).1.1 hv'.le
  have h2 : v121985 w (γ y) ≠ 0 := fun h0 => hv'.ne ((w536308 w w584796).2.2 h0)
  omega

theorem w593460 {w : w682678 L} {γ : L ≃ₐ[ℚ] L} (hγ : w827422 w γ) {y z : L} (hy : y ≠ 0) (hz : z ≠ 0)
    (h : v121985 w y = v121985 w z) : v121985 w (γ y) = v121985 w (γ z) := by
  have w584796 : γ y ≠ 0 := (map_ne_zero γ).2 hy
  have w633954 : γ z ≠ 0 := (map_ne_zero γ).2 hz
  have a := w474127 hγ (div_ne_zero hy hz) (by rw [w380887 w hy hz]; omega)
  have b := w474127 hγ (div_ne_zero hz hy) (by rw [w380887 w hz hy]; omega)
  rw [map_div₀, w380887 w w584796 w633954] at a
  rw [map_div₀, w380887 w w633954 w584796] at b
  omega

theorem w023161 {w : w682678 L} {γ : L ≃ₐ[ℚ] L} (hγ : w827422 w γ) {π : L} (hπ : v121985 w π = 1)
    {y : L} (hy : y ≠ 0) : v121985 w (γ y) = v121985 w y * v121985 w (γ π) := by
  have w452736 : π ≠ 0 := by
    intro h
    rw [h] at hπ
    simp [v121985] at hπ
  obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg (v121985 w y)
  · have h1 : v121985 w y = v121985 w (π ^ n) := by rw [w997219, hπ, hn, mul_one]
    rw [w593460 hγ hy (pow_ne_zero                   n w452736) h1, map_pow, w997219, hn]
  · have h1 : v121985 w y⁻¹ = v121985 w (π ^ n) := by rw [w097276 w hy, w997219, hπ, hn, mul_one, neg_neg]
    have h2 := w593460 hγ (inv_ne_zero                 hy) (pow_ne_zero n w452736) h1
    rw [map_inv₀, w097276 w ((map_ne_zero              γ).2 hy), map_pow, w997219] at h2
    rw [hn]
    linear_combination -h2

end w439130.w966260.w930355

theorem w439130.w966260.w930355.w430566 : w439130.w966260.w930355.w767042 := by
  intro L _ _ w γ hγ y
  obtain ⟨π, w026012⟩ := w.valuation_exists_uniformizer L
  have hπ : w439130.w966260.Core.v121985 w π = 1 := by
    unfold w439130.w966260.Core.v121985
    rw [w026012]
    simp
  have w452736 : π ≠ 0 := by
    intro h
    rw [h] at hπ
    simp [w439130.w966260.Core.v121985] at hπ
  have hk : 0 < w439130.w966260.Core.v121985 w (γ π) :=
    w439130.w966260.w930355.w774425 hγ w452736 (by rw [hπ]; exact one_pos)
  have h1 := w439130.w966260.w930355.w023161 hγ hπ ((map_ne_zero γ.symm).2 w452736)
  rw [AlgEquiv.apply_symm_apply, hπ] at h1
  have w578897 : w439130.w966260.Core.v121985 w (γ π) = 1 := by
    have ha : 1 ≤ w439130.w966260.Core.v121985 w (γ.symm π) := by
      by_contra hc
      have hc' : w439130.w966260.Core.v121985 w (γ.symm π) ≤ 0 := by omega
      nlinarith [mul_le_mul_of_nonneg_right hc' hk.le]
    have hk' : 1 ≤ w439130.w966260.Core.v121985 w (γ π) := by omega
    nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hk')]
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · have h2 := w439130.w966260.w930355.w023161 hγ hπ hy
    rw [w578897, mul_one] at h2
    unfold w439130.w966260.Core.v121985 at h2
    rw [← WithZero.exp_log ((Valuation.ne_zero_iff (w.valuation L)).2 ((map_ne_zero γ).2 hy)),
      ← WithZero.exp_log ((Valuation.ne_zero_iff (w.valuation L)).2 hy)]
    congr 1
    omega
