import P.M17190

noncomputable section

open MeasureTheory Metric Set Filter Topology

namespace w439130.w705092.v262492
open w772194 (v506607 w142498)

private theorem w626389 {n : ℕ} (Q : MvPolynomial (Fin n) ℂ) (w545084 : v506607 n) {ε : ℝ}
    (hε : 0 < ε) (h : ∀ ζ ∈ ball w545084 ε, MvPolynomial.eval ζ Q = 0) : Q = 0 := by
  set N := Q.totalDegree + 1 with w902749
  have hN : (0 : ℝ) < N := by positivity
  set δ : ℝ := ε / (2 * N) with w930953
  have hδ : 0 < δ := by positivity
  have w168020 : (N : ℝ) * δ = ε / 2 := by rw [w930953]; field_simp
  have w472162 : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset Q
    (fun i => (Finset.range N).image fun k : ℕ => w545084 i + (k : ℂ) * (δ : ℂ)) (fun i => ?_) (fun x hx => h x ?_)
  · rw [Finset.card_image_of_injective, Finset.card_range]
    · exact Nat.lt_succ_of_le (MvPolynomial.degreeOf_le_totalDegree Q i)
    · intro k l w794563
      have w171090 : (k : ℂ) * δ = l * δ := add_left_cancel w794563
      exact_mod_cast mul_right_cancel₀ w472162 w171090
  · rw [mem_ball, dist_eq_norm]
    refine (pi_norm_lt_iff hε).2 fun i => ?_
    obtain ⟨k, hk, hxk⟩ := Finset.mem_image.1 (hx i)
    rw [Pi.sub_apply, ← hxk, add_sub_cancel_left, norm_mul, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg hδ.le]
    have hk' : (k : ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.1 hk).le
    nlinarith

theorem w106866 : w640339 := by
  intro hl n r X _ U φ W hU hφ hW w547309
  have hS := hU.1
  have w291618 := hl.w793227 n X U hS
  have w245098 := hl.w998366 n X U hS
  have w232779 : ∀ i, U.w418478 (W i) := fun i => ((hl.w329465 n X U hS).2 φ hφ).2.2.1 (W i) (Or.inr (hW i))
  have w654061 : ∀ {m : ℕ} (v : v506607 m), 0 ≤ w142498 v := fun v => Finset.sum_nonneg fun i _ => by positivity
  obtain ⟨i₀, x₀, hx₀⟩ : ∃ i₀ x₀, W i₀ x₀ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact w547309 (funext fun i => funext fun x => hcon i x)
  have w123348 : x₀ ∈ U.Ω := by
    by_contra hx
    exact hx₀ ((hW i₀).2.1 x₀ hx)
  let q : X → Fin (n + 1) → ℂ := fun x => Fin.cons 1 (U.p x)
  let W' : Fin r × Fin (n + 1) → X → ℂ := fun k x => W k.1 x * q x k.2
  have hq : ∀ j, U.w418478 fun x => q x j := by
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact w245098.2.2.1 _ _ (w245098.1 (MvPolynomial.C 1)) (fun x _ => by simp [q])
    · exact w245098.2.2.1 _ _ (w245098.1 (MvPolynomial.X j)) (fun x _ => by simp [q])
  have w960257 : ∀ k, U.w418478 (W' k) := fun k => (w245098.2.1 _ _ (w232779 k.1) (hq k.2)).2
  have w256277 : ∀ x, v728589 W' x = v728589 W x * (1 + w142498 (U.p x)) := by
    intro x
    simp only [w705092.v728589, w142498, W', q, Fintype.sum_prod_type, norm_mul, mul_pow, ← Finset.mul_sum,
      Finset.sum_mul, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, norm_one, one_pow]
  have hind : U.Indep (W' ∘ fun j : Fin n => (i₀, j.succ)) (W' (i₀, 0)) := by
    intro Q hQ
    by_contra hcon
    push Not at hcon
    obtain ⟨O, σ, hσ, w538510, w507174, hdiff⟩ := (w291618.2.2.2.2.1 (W i₀)).1 (hW i₀).1 x₀ w123348
    have w267754 : O ∈ 𝓝 (U.p x₀) := hσ.1.mem_nhds w538510
    have hcont : ContinuousAt (W i₀ ∘ σ) (U.p x₀) := hdiff.continuousOn.continuousAt w267754
    have w047240 : ∀ᶠ ζ in 𝓝 (U.p x₀), ζ ∈ O := w267754
    have w713276 : ∀ᶠ ζ in 𝓝 (U.p x₀), ζ ∈ O ∧ W i₀ (σ ζ) ≠ 0 :=
      w047240.and (hcont.eventually_ne (by simpa [w507174] using hx₀))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 w713276
    apply hQ
    refine w626389 Q (U.p x₀) hε fun ζ hζ => ?_
    obtain ⟨w826106, w128415⟩ := hball ζ hζ
    have w107972 := hcon (σ ζ) (hσ.2.2 ζ w826106).1 (by simpa [W', q] using w128415)
    convert w107972 using 2
    congr 1
    funext j
    simp [W', q, (hσ.2.2 ζ w826106).2, w128415]
  obtain ⟨V, J, h, C, hV, hh, hbound⟩ :=
    hl.w265628 n X U (Fin r × Fin (n + 1)) W' (i₀, 0) (fun j => (i₀, j.succ)) hU w960257 hind
  have hVU : V.Ω ⊆ U.Ω := by
    obtain ⟨g, _, w833412, _⟩ := hV.2.2.1
    intro x hx
    rw [w833412] at hx
    exact hx.1
  choose w351293 w524708 using fun i => (hW i).2.2
  have w405181 : ∀ x ∈ U.Ω, v728589 W x ≤ (∑ i, w351293 i) * Real.exp (φ x) := by
    intro x hx
    rw [Finset.sum_mul]
    show ∑ i, ‖W i x‖ ^ 2 ≤ _
    exact Finset.sum_le_sum fun i _ => w524708 i x hx
  refine ⟨V, h, C, ⟨⟨J, hV⟩, V.Ω.indicator h, ⟨fun O σ hσ => ?_, fun x hx => indicator_of_notMem hx h,
    C * ∑ i, w351293 i, fun x hx => ?_⟩, ?_⟩, hh, fun x hx => ⟨(hbound x hx).1, w256277 x ▸ (hbound x hx).2.1⟩⟩
  · refine ((hV.2.2.2.1 h hh).1 O σ hσ).congr fun ξ hξ => ?_
    simp [indicator_of_mem (hσ.2.2 ξ hξ).1]
  · rw [indicator_of_mem hx]
    obtain ⟨hhx, -, w974735⟩ := hbound x hx
    rw [w256277 x] at w974735
    have hu : 0 < 1 + w142498 (U.p x) := by linarith [w654061 (U.p x)]
    have ha : 0 < 1 + w142498 (V.p x) := by linarith [w654061 (V.p x)]
    have w494859 : 0 ≤ v728589 W x := w654061 _
    have hlhs : 0 < ‖h x‖ ^ 2 * (1 + w142498 (V.p x)) := by positivity
    have hC : 0 ≤ C := by
      by_contra hc
      push Not at hc
      have := mul_nonpos_of_nonpos_of_nonneg hc.le (mul_nonneg w494859 hu.le)
      linarith
    have key : ‖h x‖ ^ 2 * (1 + w142498 (V.p x)) ≤ C * (∑ i, w351293 i) * (Real.exp (φ x) * (1 + w142498 (U.p x))) := by
      calc ‖h x‖ ^ 2 * (1 + w142498 (V.p x)) ≤ C * (v728589 W x * (1 + w142498 (U.p x))) := w974735
        _ ≤ C * ((∑ i, w351293 i) * Real.exp (φ x) * (1 + w142498 (U.p x))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (w405181 x (hVU hx)) hu.le) hC
        _ = _ := by ring
    have w354342 : Real.exp ((φ + U.α - V.α) x) = Real.exp (φ x) * (1 + w142498 (U.p x)) / (1 + w142498 (V.p x)) := by
      simp only [Pi.add_apply, Pi.sub_apply, w166840.α, Real.exp_sub, Real.exp_add, Real.exp_log hu, Real.exp_log ha]
    rw [w354342, mul_div_assoc', le_div_iff₀ ha]
    exact key
  · obtain ⟨x, hx⟩ := hV.2.1
    intro heq
    have hx0 := congrFun heq x
    rw [indicator_of_mem hx] at hx0
    exact (hbound x hx).1 hx0

end w439130.w705092.v262492
