import P.M87253

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {u : w209440 k d}

theorem w702341 (hF : w443776) (hD : w042939) (hA : w060579 A γ) (hk : 0 < k) (hu : w486150 φ f u)
    {b e : Fin k → A} (hb : v359387 φ b) {M : Matrix (Fin k) (Fin k) ℂ[X]}
    (he : ∀ a, e a = ∑ a', aeval φ (M a a') * b a') {c c' : ℂ} {χ D : ℂ[X]} (hχ : χ.Monic) (hD' : D.Monic)
    (hM : M.det = C c' * χ) (hg : ∀ T, (w715738 φ T).ncard = k → v376252 φ e T = c * D.eval T) {T : ℂ}
    (hT : (u.F T).Separable) : c' ^ 2 * v376252 φ b T = c * (v730958 u.2).eval T := by
  obtain ⟨b₀, x, H⟩ := w490146 hF hA hk hu.1 hu.2.1 hu.2.2.1
  obtain ⟨-, w118699, hbasis, -⟩ := hD A γ k φ f hA hk hu.1 hu.2.1
  obtain ⟨c'', -, w120835⟩ := hbasis _ b hu.2.2.2 hb
  have h₁ : C (c' ^ 2 * c'') * (χ ^ 2 * v730958 u.2) = C c * D :=
    eq_of_infinite_eval_eq _ _ <| infinite_of_finite_compl <| H.cofinite.mono fun T hT => by
      have h := w118699 b e M T he
      rw [hg T (H.w567692 hT), w120835 T (H.w567692 hT), hM] at h
      simp only [eval_mul, eval_C, eval_pow] at h ⊢
      linear_combination -h
  have h₂ : c' ^ 2 * c'' = c := by
    have h := congrArg leadingCoeff h₁
    rwa [leadingCoeff_mul_monic ((hχ.pow 2).mul (w714236 _)), leadingCoeff_mul_monic hD', leadingCoeff_C,
      leadingCoeff_C] at h
  rw [w120835 T (H.w567692 hT), ← mul_assoc, h₂]

theorem w172522 (hF : w443776) (hA : w060579 A γ) (hk : 0 < k) (hu : w486150 φ f u) {b : Fin k → A}
    {N : Matrix (Fin k) (Fin k) ℂ[X]} (hN : ∀ a : Fin k, f ^ (a : ℕ) = ∑ a', aeval φ (N a a') * b a') {T : ℂ}
    (hT : (u.F T).Separable) : N.det.eval T ≠ 0 := by
  obtain ⟨b₀, x, H⟩ := w490146 hF hA hk hu.1 hu.2.1 hu.2.2.1
  obtain ⟨w, hw, hr⟩ := w311384 hk (H.w567692 hT)
  have hm : ∀ i, w i ∈ w715738 φ T := fun i => hr ▸ mem_range_self i
  have hd : (Matrix.vandermonde fun i => w i f).det = _ :=
    Eq.trans (congrArg Matrix.det (Matrix.ext fun i a => (map_pow (w i) f a).symm)) (v937275 hm hN)
  exact left_ne_zero_of_mul <| hd ▸ Matrix.det_vandermonde_ne_zero_iff.2
    fun i j hij => hw ((H.bijOn T hT).injOn (hm i) (hm j) hij)

end w439130.w705092.w742786
