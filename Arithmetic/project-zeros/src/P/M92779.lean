module
public import P.M97111

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace w920300.v705012
open w357961 w357961.w080701 w903466 w904492 w883580.Field.w993584

variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

set_option maxHeartbeats 800000 in
theorem w419993 (V : Finset (OnePoint K)) (hV : (OnePoint.infty : OnePoint K) ∉ V) (hq : 1 ≤ V.card)
    (w174256 HI δ a₀ : ℝ≥0) (w820497 : 0 < w174256) (w521087 : 0 < HI) (w636060 : (HI : ℝ) ≤ V.card * w174256 / 2) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (ha₀ : 0 < a₀) (w886135 : a₀ ≤ w174256)
    {o o₁ : ℝ} (ho : 0 ≤ o) (ho₁ : 0 ≤ o₁) {T T' w781969 : M.F} (hT : w560912.w880964 T T') (Fs Φ u : OnePoint K → M.F)
    (hFs : ∀ v ∈ V, w781969 ⊞₂ Fs v = T) (w125775 w117776 mX' mY' N U e : ℝ)
    (hΦ : ∀ v ∈ V, w225675 (Φ v) ^ 2 = N) (hu : ∀ v ∈ V, w225675 (u v) ^ 2 = U) (he : ∀ v ∈ V, e ≤ w530770 (Φ v) (u v))
    {ξ η : w250134 p M} (hξ : ξ.w106031) (hη : η.w106031) (w270489 : w225675 ξ ^ 2 ≤ N + o₁) (w428883 : w225675 η ^ 2 ≤ U + o₁)
    (w577667 : HI * w117776 - o ≤ w628217.v748064 OnePoint.infty (HI • w781969) ξ - ξ.v201174)
    (w265527 : HI * mY' - o ≤ w628217.v748064 OnePoint.infty (HI • w781969) η - η.v201174)
    (w978833 : ∀ v ∈ V, w174256 * w125775 - o ≤ w628217.v748064 v (w174256 • Fs v) ξ)
    (w999319 : ∀ v ∈ V, w174256 * mX' - o ≤ w628217.v748064 v (w174256 • Fs v) η)
    (w852373 : ∀ v ∈ V, (δ * a₀ : ℝ≥0) * N - o ≤ w628217.v748064 v ((δ * a₀) • Φ v) ξ)
    (w194434 : ∀ v ∈ V, a₀ * U - o ≤ w628217.v748064 v (a₀ • u v) η)
    (w752458 : -HI * (w125775 + w117776) - o ≤ HI * w530770 ξ (w628217.w220534 _ T'))
    (w773094 : -HI * (mX' + mY') - o ≤ HI * w530770 η (w628217.w220534 _ T')) :
    e ≤ w530770 ξ η + δ * (N + U) / 2 + 12 * o / (δ ^ 2 * a₀) + 2 * o₁ / δ := by
  classical
  have hL : (0 : ℝ) < w174256 := by exact_mod_cast w820497
  have hH : (0 : ℝ) < HI := by exact_mod_cast w521087
  have hd : (0 : ℝ) < δ := by exact_mod_cast hδ
  have w110546 : (δ : ℝ) ≤ 1 := by exact_mod_cast hδ1
  have w671926 : (0 : ℝ) < a₀ := by exact_mod_cast ha₀
  obtain ⟨χ, w153302⟩ : ∃ χ : w250134 p M, χ = ξ ⊞₂ δ • η := ⟨_, rfl⟩
  have hχ : χ.w106031 := w153302 ▸ hξ.box (hη.smul δ)
  obtain ⟨g, hg⟩ : ∃ g : OnePoint K → M.F → ℝ,
      ∀ v z, g v z = w628217.v748064 v z ξ + δ * w628217.v748064 v z η - w628217.v748064 v z χ := ⟨_, fun _ _ => rfl⟩
  obtain ⟨w476996, w808970⟩ : ∃ w476996 : OnePoint K → M.F, ∀ v,
      g v (w174256 • Fs v) ≤ g v (w476996 v) ∧ g v ((δ * a₀) • Φ v) ≤ g v (w476996 v) :=
    ⟨fun v => if g v (w174256 • Fs v) ≤ g v ((δ * a₀) • Φ v) then (δ * a₀) • Φ v else w174256 • Fs v, fun v => by
      dsimp only
      split_ifs with h
      exacts [⟨h, le_rfl⟩, ⟨le_rfl, (not_le.mp h).le⟩]⟩
  have w713276 : V.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨w, hw, w159613⟩ := V.exists_min_image (fun v => g v (w476996 v)) w713276
  have hqc : (V.card : ℝ) * g w (w476996 w) ≤ ∑ v ∈ V, g v (w476996 v) := by
    have := Finset.card_nsmul_le_sum V (fun v => g v (w476996 v)) (g w (w476996 w)) w159613
    rwa [nsmul_eq_mul] at this
  have hsum : ∑ v ∈ V, g v (w476996 v) = ∑ v ∈ V, w628217.v748064 v (w476996 v) ξ + δ * ∑ v ∈ V, w628217.v748064 v (w476996 v) η -
      ∑ v ∈ V, w628217.v748064 v (w476996 v) χ := by
    simp only [hg, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  have hb := w628217.w661804 (insert OnePoint.infty V) (Function.update w476996 OnePoint.infty (HI • w781969)) hξ (hη.smul δ)
  rw [← w153302, w628217.w443476] at hb
  simp only [w355315 hV] at hb
  unfold w628217.w943908 at hb
  have h1 := w846721 p OnePoint.infty w (HI • w781969) hχ
  rw [w659468] at h1
  have w776534 := mul_le_mul_of_nonneg_left w265527 hd.le
  have hG : ∑ v ∈ V, g v (w476996 v) ≤ HI * w530770 (χ.v892529 w) w781969 - HI * w117776 - δ * (HI * mY') + o + δ * o := by
    rw [hsum]
    linarith
  have hA := w903466.w828581 (χ.v892529 w) w781969 (Fs w)
  rw [hFs w hw] at hA
  have hC := hT.w572674 (χ.v892529 w)
  have hD := w628217.w024730 χ (w628217.w220534 _ T') w
  rw [w628217.w714518] at hD
  have hE := w903466.w828581 (w628217.w220534 _ T') ξ (δ • η)
  rw [← w153302, w659468, w044525 (w628217.w220534 _ T') ξ, w044525 (w628217.w220534 _ T') η, w044525 (w628217.w220534 _ T') χ] at hE
  have hB := w628217.w863831 χ w (w174256 • Fs w)
  rw [w126598, w044525 (Fs w)] at hB
  have w731111 := (w808970 w).1
  rw [hg] at w731111
  have w367541 := mul_le_mul_of_nonneg_left (w999319 w hw) hd.le
  have w573568 : w174256 * w125775 - o + δ * (w174256 * mX' - o) - g w (w476996 w) ≤ w174256 * w530770 (χ.v892529 w) (Fs w) := by
    linarith [w978833 w hw]
  have w088162 : w530770 (χ.v892529 w) w781969 ≤ -w530770 ξ (w628217.w220534 _ T') - δ * w530770 η (w628217.w220534 _ T') - w530770 (χ.v892529 w) (Fs w) := by
    linarith
  have w087246 := mul_le_mul_of_nonneg_left hG hL.le
  have w105579 := mul_le_mul_of_nonneg_left w088162 (mul_pos hL hH).le
  have w358612 := mul_le_mul_of_nonneg_left w752458 hL.le
  have w862949 := mul_le_mul_of_nonneg_left w773094 (mul_pos hL hd).le
  have w343697 := mul_le_mul_of_nonneg_left w573568 hH.le
  have w036682 : (w174256 : ℝ) * ∑ v ∈ V, g v (w476996 v) ≤
      2 * (1 + δ) * o * w174256 + HI * ((1 + δ) * o + g w (w476996 w)) := by
    linarith
  have w351557 : g w (w476996 w) ≤ 10 * o :=
    w795468 hL (by exact_mod_cast hq) w636060 hd.le w110546 ho hqc w036682
  have hgt := (w808970 w).2
  rw [hg] at hgt
  have ha := w852373 w hw
  push_cast at ha
  have hlip := w628217.w887848 η w (a₀ • u w) ((δ * a₀) • Φ w)
  have w469865 : dist (a₀ • u w) ((δ * a₀) • Φ w) ^ 2 ≤ (a₀ : ℝ) ^ 2 * U + ((δ : ℝ) * a₀) ^ 2 * N -
      2 * a₀ * (δ * a₀) * e := by
    rw [v758105, w889675, w889675, w335579, mul_pow, mul_pow, hu w hw, hΦ w hw, w044525 (u w)]
    push_cast
    have := he w hw
    have h0 : (0 : ℝ) ≤ a₀ * (δ * a₀) := by positivity
    linarith [mul_le_mul_of_nonneg_left (he w hw) h0]
  have w033926 := sq_nonneg (dist (a₀ • u w) ((δ * a₀) • Φ w) - a₀ * w225675 η)
  have r1 := mul_le_mul_of_nonneg_left hlip w671926.le
  have r2 := mul_le_mul_of_nonneg_left (w194434 w hw) w671926.le
  have w080042 := mul_le_mul_of_nonneg_left w428883 (sq_nonneg (a₀ : ℝ))
  have w868870 : a₀ * (δ * a₀) * e - (δ * a₀) ^ 2 * N / 2 - a₀ * o - a₀ ^ 2 * o₁ / 2 ≤
      (a₀ : ℝ) * w628217.v748064 w ((δ * a₀) • Φ w) η := by
    linarith
  have hcf := w628217.w863831 χ w ((δ * a₀) • Φ w)
  rw [w126598] at hcf
  have hcs := (le_abs_self _).trans (w248048 (Φ w) (χ.v892529 w))
  rw [w628217.w528274] at hcs
  have hQ : w225675 χ ^ 2 = w225675 ξ ^ 2 + (δ : ℝ) ^ 2 * w225675 η ^ 2 + 2 * δ * w530770 ξ η := by
    rw [w153302, w903466.w909958, w889675, w659468]
    ring
  have w846707 : (0 : ℝ) ≤ δ * a₀ := by positivity
  have hmul := mul_le_mul_of_nonneg_left hcs w846707
  have ham := mul_le_mul_of_nonneg_left (two_mul_le_add_sq (w225675 (Φ w)) (w225675 χ)) w846707
  have w667461 : w628217.v748064 w ((δ * a₀) • Φ w) χ ≤
      δ * a₀ * (N + (w225675 ξ ^ 2 + δ ^ 2 * w225675 η ^ 2 + 2 * δ * w530770 ξ η)) / 2 := by
    push_cast at hcf
    rw [hQ, hΦ w hw] at ham
    linarith
  exact w453339 w671926 hd w110546 ho ho₁ ha w868870 w667461 (by linarith) w270489 w428883

end w920300.v705012
