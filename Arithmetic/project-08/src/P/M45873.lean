module
public import P.M57563

@[expose] public section

namespace w387988

open PowerSeries Complex Filter Topology

private lemma w154496 {f g : ℂ → ℂ} {z : ℂ} (hg : ∀ᶠ w in 𝓝 z, AnalyticAt ℂ g w)
    (hf : ∀ᶠ w in 𝓝 z, AnalyticAt ℂ f (g w)) :
    deriv (f ∘ g) z = deriv f (g z) * deriv g z ∧
    deriv (deriv (f ∘ g)) z =
      deriv (deriv f) (g z) * deriv g z ^ 2 + deriv f (g z) * deriv (deriv g) z ∧
    deriv (deriv (deriv (f ∘ g))) z =
      deriv (deriv (deriv f)) (g z) * deriv g z ^ 3 +
        3 * deriv (deriv f) (g z) * deriv g z * deriv (deriv g) z +
        deriv f (g z) * deriv (deriv (deriv g)) z := by
  have hfg := hg.and hf
  have h1 : deriv (f ∘ g) =ᶠ[𝓝 z] fun w ↦ deriv f (g w) * deriv g w := by
    filter_upwards [hfg] with w hw
    exact deriv_comp w hw.2.differentiableAt hw.1.differentiableAt
  have h2 : deriv (fun w ↦ deriv f (g w) * deriv g w) =ᶠ[𝓝 z] fun w ↦
      deriv (deriv f) (g w) * deriv g w ^ 2 + deriv f (g w) * deriv (deriv g) w := by
    filter_upwards [hfg] with w hw
    have e1 : HasDerivAt (fun w ↦ deriv f (g w)) (deriv (deriv f) (g w) * deriv g w) w :=
      hw.2.deriv.differentiableAt.hasDerivAt.comp w hw.1.differentiableAt.hasDerivAt
    have e2 : HasDerivAt (deriv g) (deriv (deriv g) w) w := hw.1.deriv.differentiableAt.hasDerivAt
    have w694113 : HasDerivAt (fun w ↦ deriv f (g w) * deriv g w)
        (deriv (deriv f) (g w) * deriv g w ^ 2 + deriv f (g w) * deriv (deriv g) w) w := by
      convert e1.mul e2 using 1
      ring
    exact w694113.deriv
  have h3 : deriv (fun w ↦ deriv (deriv f) (g w) * deriv g w ^ 2 +
      deriv f (g w) * deriv (deriv g) w) z =
      deriv (deriv (deriv f)) (g z) * deriv g z ^ 3 +
        3 * deriv (deriv f) (g z) * deriv g z * deriv (deriv g) z +
        deriv f (g z) * deriv (deriv (deriv g)) z := by
    obtain ⟨w101753, hfz⟩ := hfg.self_of_nhds
    have a1 : HasDerivAt (fun w ↦ deriv (deriv f) (g w))
        (deriv (deriv (deriv f)) (g z) * deriv g z) z :=
      hfz.deriv.deriv.differentiableAt.hasDerivAt.comp z w101753.differentiableAt.hasDerivAt
    have a2 : HasDerivAt (fun w ↦ deriv f (g w)) (deriv (deriv f) (g z) * deriv g z) z :=
      hfz.deriv.differentiableAt.hasDerivAt.comp z w101753.differentiableAt.hasDerivAt
    have a3 : HasDerivAt (deriv g) (deriv (deriv g) z) z := w101753.deriv.differentiableAt.hasDerivAt
    have w560602 : HasDerivAt (deriv (deriv g)) (deriv (deriv (deriv g)) z) z :=
      w101753.deriv.deriv.differentiableAt.hasDerivAt
    have w531508 : HasDerivAt (fun w ↦ deriv (deriv f) (g w) * deriv g w ^ 2 +
        deriv f (g w) * deriv (deriv g) w)
        (deriv (deriv (deriv f)) (g z) * deriv g z ^ 3 +
          3 * deriv (deriv f) (g z) * deriv g z * deriv (deriv g) z +
          deriv f (g z) * deriv (deriv (deriv g)) z) z := by
      convert (a1.mul (a3.pow 2)).add (a2.mul w560602) using 1
      simp only [Pi.pow_apply]
      push_cast
      ring
    exact w531508.deriv
  exact ⟨h1.eq_of_nhds, h1.deriv_eq.trans h2.eq_of_nhds, (h1.deriv.trans h2).deriv_eq.trans h3⟩

private lemma w787328 {a b c d : ℤ} {z : ℂ} (hz : (c : ℂ) * z + d ≠ 0) :
    2 * deriv (w295793 a b c d) z * deriv (deriv (deriv (w295793 a b c d))) z -
      3 * deriv (deriv (w295793 a b c d)) z ^ 2 = 0 := by
  obtain ⟨δ, hδ⟩ : ∃ δ : ℂ, δ = (a : ℂ) * d - b * c := ⟨_, rfl⟩
  have ev : ∀ᶠ w in 𝓝 z, (c : ℂ) * w + d ≠ 0 :=
    (by fun_prop : ContinuousAt (fun w : ℂ ↦ (c : ℂ) * w + d) z).eventually_ne hz
  have hl : ∀ w : ℂ, HasDerivAt (fun w : ℂ ↦ (c : ℂ) * w + d) c w := fun w ↦ by
    simpa using ((hasDerivAt_id' w).const_mul (c : ℂ)).add_const (d : ℂ)
  have h1 : ∀ w : ℂ, (c : ℂ) * w + d ≠ 0 →
      HasDerivAt (w295793 a b c d) (δ / ((c : ℂ) * w + d) ^ 2) w := fun w hw ↦ by
    have ha : HasDerivAt (fun w : ℂ ↦ (a : ℂ) * w + b) a w := by
      simpa using ((hasDerivAt_id' w).const_mul (a : ℂ)).add_const (b : ℂ)
    have := ha.div (hl w) hw
    convert this using 1
    · funext τ
      rfl
    · rw [hδ]
      ring
  have h2 : ∀ w : ℂ, (c : ℂ) * w + d ≠ 0 →
      HasDerivAt (fun w : ℂ ↦ δ / ((c : ℂ) * w + d) ^ 2)
        (-2 * c * δ / ((c : ℂ) * w + d) ^ 3) w := fun w hw ↦ by
    have := (hasDerivAt_const w δ).div ((hl w).pow 2) (pow_ne_zero 2 hw)
    convert this using 1
    simp only [Pi.pow_apply]
    field_simp
    push_cast
    ring
  have h3 : ∀ w : ℂ, (c : ℂ) * w + d ≠ 0 →
      HasDerivAt (fun w : ℂ ↦ -2 * c * δ / ((c : ℂ) * w + d) ^ 3)
        (6 * c ^ 2 * δ / ((c : ℂ) * w + d) ^ 4) w := fun w hw ↦ by
    have := (hasDerivAt_const w (-2 * c * δ)).div ((hl w).pow 3) (pow_ne_zero 3 hw)
    convert this using 1
    simp only [Pi.pow_apply]
    field_simp
    push_cast
    ring
  have w926895 : deriv (w295793 a b c d) =ᶠ[𝓝 z] fun w ↦ δ / ((c : ℂ) * w + d) ^ 2 := by
    filter_upwards [ev] with w hw using (h1 w hw).deriv
  have E2 : deriv (fun w : ℂ ↦ δ / ((c : ℂ) * w + d) ^ 2) =ᶠ[𝓝 z]
      fun w ↦ -2 * c * δ / ((c : ℂ) * w + d) ^ 3 := by
    filter_upwards [ev] with w hw using (h2 w hw).deriv
  rw [w926895.eq_of_nhds, w926895.deriv_eq, (h2 z hz).deriv, (w926895.deriv.trans E2).deriv_eq, (h3 z hz).deriv]
  field_simp
  ring

private lemma w908231 (a b c d : ℤ) (z : ℂ) :
    (w295793 a b c d z).im = ((a : ℝ) * d - b * c) * z.im / Complex.normSq (c * z + d) := by
  simp only [w295793, Complex.div_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.intCast_re, Complex.intCast_im]
  ring

private lemma w147936 {x y d1 d2 d3 e1 e2 w694113 m1 w066881 w894543 p1 p2 w042049 : ℂ}
    (r1 : p1 * d1 = e1 * m1) (r2 : p2 * d1 ^ 2 + p1 * d2 = e2 * m1 ^ 2 + e1 * w066881)
    (w080042 : w042049 * d1 ^ 3 + 3 * p2 * d1 * d2 + p1 * d3 =
      w694113 * m1 ^ 3 + 3 * e2 * m1 * w066881 + e1 * w894543)
    (s1 : (2 * d1 * d3 - 3 * d2 ^ 2) * (x ^ 2 * (x - 1728) ^ 2) +
      d1 ^ 4 * (x ^ 2 - 1968 * x + 2654208) = 0)
    (s2 : (2 * e1 * w694113 - 3 * e2 ^ 2) * (y ^ 2 * (y - 1728) ^ 2) +
      e1 ^ 4 * (y ^ 2 - 1968 * y + 2654208) = 0)
    (w841755 : 2 * m1 * w894543 - 3 * w066881 ^ 2 = 0) (hd : d1 ≠ 0) :
    (2 * p1 * w042049 - 3 * p2 ^ 2) * (x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) +
      p1 ^ 4 * (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2) -
      p1 ^ 2 * (x ^ 2 - 1968 * x + 2654208) * (y ^ 2 * (y - 1728) ^ 2) = 0 := by
  have key : ((2 * p1 * w042049 - 3 * p2 ^ 2) * (x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) +
      p1 ^ 4 * (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2) -
      p1 ^ 2 * (x ^ 2 - 1968 * x + 2654208) * (y ^ 2 * (y - 1728) ^ 2)) * d1 ^ 4 = 0 := by
    linear_combination (m1 ^ 4 * (x ^ 2 * (x - 1728) ^ 2)) * s2 +
      (e1 ^ 2 * (x ^ 2 * (x - 1728) ^ 2) * (y ^ 2 * (y - 1728) ^ 2)) * w841755 -
      (p1 ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) * s1 +
      (2 * (x ^ 2 * (x - 1728) ^ 2) * (y ^ 2 * (y - 1728) ^ 2) *
          (w042049 * d1 ^ 3 + 3 * p2 * d1 * d2 + p1 * d3) +
        (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2) *
          ((p1 * d1) ^ 3 + (p1 * d1) ^ 2 * (e1 * m1) + (p1 * d1) * (e1 * m1) ^ 2 +
            (e1 * m1) ^ 3)) * r1 +
      (2 * (x ^ 2 * (x - 1728) ^ 2) * (y ^ 2 * (y - 1728) ^ 2) * (e1 * m1)) * w080042 -
      (3 * (x ^ 2 * (x - 1728) ^ 2) * (y ^ 2 * (y - 1728) ^ 2) *
        ((p2 * d1 ^ 2 + p1 * d2) + (e2 * m1 ^ 2 + e1 * w066881))) * r2
  exact (mul_eq_zero.mp key).resolve_right (pow_ne_zero 4 hd)

theorem w800782 {j₀ : ℂ} {ψ : ℂ → ℂ} {τ₀ : ℂ} {a b c d : ℤ}
    (w242663 : 0 < τ₀.im) (w557112 : 0 < a * d - b * c) (hj : w645424 τ₀ = j₀)
    (hψ : AnalyticAt ℂ ψ 0)
    (hrel : ∀ᶠ τ in 𝓝 τ₀, w645424 (w295793 a b c d τ) = j₀ + ψ (w645424 τ - j₀))
    (hnc : ∀ᶠ τ in 𝓝[≠] τ₀, w645424 τ ≠ j₀) :
    ∀ᶠ s in 𝓝 0, w657784 j₀ ψ s = 0 := by
  have w305320 : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hcd : (c : ℂ) * τ₀ + d ≠ 0 := by
    intro h
    have w588651 := congrArg Complex.im h
    have w795422 := congrArg Complex.re h
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      Complex.add_re, Complex.mul_re, Complex.zero_im, Complex.zero_re] at w588651 w795422
    have hc : (c : ℝ) = 0 := by
      have : (c : ℝ) * τ₀.im = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right w242663.ne'
    have hd : (d : ℝ) = 0 := by rw [hc] at w795422; linarith
    have hc' : c = 0 := by exact_mod_cast hc
    have hd' : d = 0 := by exact_mod_cast hd
    simp [hc', hd'] at w557112
  have w199797 : 0 < (w295793 a b c d τ₀).im := by
    rw [w908231]
    have hdet' : (0 : ℝ) < (a : ℝ) * d - b * c := by exact_mod_cast w557112
    exact div_pos (mul_pos hdet' w242663) (Complex.normSq_pos.mpr hcd)
  have w979861 : ∀ w : ℂ, (c : ℂ) * w + d ≠ 0 → AnalyticAt ℂ (w295793 a b c d) w := fun w hw ↦ by
    unfold w295793
    exact (by fun_prop : AnalyticAt ℂ (fun τ : ℂ ↦ (a : ℂ) * τ + b) w).div (by fun_prop) hw
  have w661613 : ContinuousAt (w295793 a b c d) τ₀ := (w979861 τ₀ hcd).continuousAt
  have w400209 : ∀ᶠ w in 𝓝 τ₀, 0 < w.im := w305320.mem_nhds w242663
  have w238992 : ∀ᶠ w in 𝓝 τ₀, 0 < (w295793 a b c d w).im := w661613.eventually (w305320.mem_nhds w199797)
  have w303042 : ∀ᶠ w in 𝓝 τ₀, (c : ℂ) * w + d ≠ 0 :=
    (by fun_prop : ContinuousAt (fun w : ℂ ↦ (c : ℂ) * w + d) τ₀).eventually_ne hcd
  have w346843 := w652984 w242663
  have w214064 : Tendsto (fun w ↦ w645424 w - j₀) (𝓝 τ₀) (𝓝 0) := by
    have : ContinuousAt (fun w ↦ w645424 w - j₀) τ₀ :=
      w346843.continuousAt.sub continuousAt_const
    simpa [hj] using this.tendsto
  have w370334 : ∀ᶠ w in 𝓝 τ₀, AnalyticAt ℂ ψ (w645424 w - j₀) :=
    w214064.eventually hψ.eventually_analyticAt
  have w110546 : ∀ᶠ w in 𝓝[≠] τ₀, deriv w645424 w ≠ 0 := by
    rcases w346843.deriv.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp (h.and w400209)
      have hconst : ∀ x ∈ Metric.ball τ₀ ε, w645424 x = j₀ := fun x hx ↦ by
        rw [← hj]
        exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball τ₀ ε).isPreconnected
          (fun w hw ↦ (w652984 (hball w hw).2).differentiableAt
            |>.differentiableWithinAt) (fun w hw ↦ (hball w hw).1) hx (Metric.mem_ball_self hε)
      obtain ⟨x, hx1, hx2⟩ :=
        (hnc.and (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds τ₀ hε))).exists
      exact hx1 (hconst x hx2)
    · exact h
  have w137697 : ∀ᶠ τ in 𝓝[≠] τ₀, w657784 j₀ ψ (w645424 τ - j₀) = 0 := by
    have w000881 := (w400209.and (w238992.and (w303042.and (w370334.and hrel)))).eventually_nhds
    filter_upwards [nhdsWithin_le_nhds w000881, w110546] with τ hτ hd
    obtain ⟨w827820, w083570, w512329, -, w065057⟩ := hτ.self_of_nhds
    have hgs : ∀ᶠ w in 𝓝 τ, AnalyticAt ℂ (fun w ↦ w645424 w - j₀) w :=
      hτ.mono fun w hw ↦ (w652984 hw.1).sub analyticAt_const
    have w596599 : ∀ᶠ w in 𝓝 τ, AnalyticAt ℂ ψ ((fun w ↦ w645424 w - j₀) w) :=
      hτ.mono fun w hw ↦ hw.2.2.2.1
    have w998494 : ∀ᶠ w in 𝓝 τ, AnalyticAt ℂ (w295793 a b c d) w :=
      hτ.mono fun w hw ↦ w979861 w hw.2.2.1
    have hfM : ∀ᶠ w in 𝓝 τ, AnalyticAt ℂ w645424 (w295793 a b c d w) :=
      hτ.mono fun w hw ↦ w652984 hw.2.1
    obtain ⟨c1, c2, w915672⟩ := w154496 hgs w596599
    obtain ⟨w456038, w475049, w303567⟩ := w154496 w998494 hfM
    have w361782 : deriv (fun w ↦ w645424 w - j₀) = deriv w645424 :=
      funext fun x ↦ deriv_sub_const j₀
    have hD : deriv (fun w ↦ (w645424 ∘ w295793 a b c d) w - j₀) =
        deriv (w645424 ∘ w295793 a b c d) := funext fun x ↦ deriv_sub_const j₀
    have hE : (ψ ∘ fun w ↦ w645424 w - j₀) =ᶠ[𝓝 τ]
        fun w ↦ (w645424 ∘ w295793 a b c d) w - j₀ :=
      hτ.mono fun w hw ↦ by
        simp only [Function.comp_apply, hw.2.2.2.2]
        ring
    have w087246 := hE.deriv_eq
    have w105579 := hE.deriv.deriv_eq
    have w358612 := hE.deriv.deriv.deriv_eq
    rw [hD] at w087246 w105579 w358612
    rw [w361782] at c1 c2 w915672
    have hx : j₀ + (w645424 τ - j₀) = w645424 τ := by ring
    have S1 := w704347 w827820
    have w649985 := w704347 w083570
    have w841755 := w787328 (a := a) (b := b) w512329
    unfold w657784
    rw [hx, ← w065057]
    exact w147936 (c1.symm.trans (w087246.trans w456038)) (c2.symm.trans (w105579.trans w475049))
      (w915672.symm.trans (w358612.trans w303567)) S1 w649985 w841755 hd
  have han : AnalyticAt ℂ (w657784 j₀ ψ) 0 := by
    have h1 := hψ.deriv
    have h2 := h1.deriv
    have h3 := h2.deriv
    unfold w657784
    fun_prop
  rcases han.eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact h
  · exfalso
    have ht : Tendsto (fun w ↦ w645424 w - j₀) (𝓝[≠] τ₀) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (w214064.mono_left nhdsWithin_le_nhds)
        (hnc.mono fun w hw ↦ sub_ne_zero.mpr hw)
    obtain ⟨τ, h1, h2⟩ := ((ht.eventually h).and w137697).exists
    exact h1 h2

end w387988
