import P.M51216

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.w057328
open w772194 (v506607 w142498)
open v746865

variable {X : Type} {n : ℕ}

private lemma w106973 (w183258 : v506607 n) (ρ : Fin n → ℝ) :
    v185148 w183258 ρ = univ.pi fun i => ball (w183258 i) (ρ i) := by
  ext ζ
  simp [v185148, dist_eq_norm]

private lemma w223882 (w183258 : v506607 n) (ρ : Fin n → ℝ) : IsOpen (v185148 w183258 ρ) := by
  rw [w106973]
  exact isOpen_set_pi finite_univ fun i _ => isOpen_ball

private lemma w561590 (w183258 : v506607 n) (ρ : Fin n → ℝ) : Convex ℝ (v185148 w183258 ρ) := by
  rw [w106973]
  exact convex_pi fun i _ => convex_ball _ _

private lemma w343001 {w183258 c : v506607 n} {ρ : Fin n → ℝ} {r : ℝ} (hr : 0 < r) (h₀ : w183258 ∈ ball c r)
    (hρ : ∀ i, ρ i ≤ r) : v185148 w183258 ρ ⊆ ball c (2 * r) := by
  intro ζ hζ
  rw [mem_ball, dist_pi_lt_iff (by linarith)]
  rw [mem_ball, dist_pi_lt_iff hr] at h₀
  intro i
  have h1 := hζ i
  have h2 := h₀ i
  rw [dist_eq_norm] at h2 ⊢
  calc ‖ζ i - c i‖ = ‖(ζ i - w183258 i) + (w183258 i - c i)‖ := by congr 1; ring
    _ ≤ ‖ζ i - w183258 i‖ + ‖w183258 i - c i‖ := norm_add_le _ _
    _ < ρ i + r := add_lt_add h1 h2
    _ ≤ 2 * r := by linarith [hρ i]

private lemma w483163 (a : Fin n → ℕ) (ζ : v506607 n) :
    ‖v516291 a ζ‖ = ∏ i, if 0 < a i then ‖ζ i‖ else 1 := by
  rw [v516291, norm_prod, Finset.prod_filter]

private lemma w434091 {a : Fin n → ℕ} {ζ : v506607 n} (h : v516291 a ζ ≠ 0) {i : Fin n}
    (hi : 0 < a i) : ζ i ≠ 0 := fun h0 =>
  h (Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩) h0)

private lemma w247572 (P : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ fun ζ : v506607 n => MvPolynomial.eval ζ P := fun ζ =>
  ((AnalyticOnNhd.eval_continuousLinearMap (ContinuousLinearMap.id ℂ (v506607 n)) P) ζ
    (mem_univ _)).differentiableAt

private lemma w248688 (T : v930162 X n) : IsOpen T.v202846 :=
  isOpen_ball.inter (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const)

private lemma w920391 [TopologicalSpace X] (w938648 : w930367) (w142551 : w442268)
    {U : w166840 X n} {A : v298554 X} {T : v930162 X n} {θ : X → ℝ} {a : Fin n → ℕ} (hU : U.w712291) (hT : T.w892331 U)
    (hθ : T.v472058 θ fun ζ => (∏ i, ζ i ^ a i)⁻¹) (w557112 : A.w768802 U θ) {w183258 : v506607 n} {ρ : Fin n → ℝ}
    (hsub : v185148 w183258 ρ ⊆ ball T.c (2 * T.r)) (hO : ∀ ζ ∈ v185148 w183258 ρ, ∀ i, 0 < a i → ζ i ≠ 0)
    (j : ℕ) (z : A.v752461 j) (hz : A.proj j z = T.ι w183258) :
    ∃ τ, (T.V.pull (A.proj j)).w166675 (v185148 w183258 ρ ∩ T.v202846) τ ∧ τ w183258 = z ∧
      ∀ ζ ∈ v185148 w183258 ρ ∩ T.v202846, A.proj j (τ ζ) = T.ι ζ := by
  have w291618 := hT.2.2
  have hmono : ∀ ζ ∈ v185148 w183258 ρ, ∀ v, (∀ᶠ s in 𝓝[≠] (0 : ℂ), MvPolynomial.eval (ζ + s • v) T.V.Δ ≠ 0) →
      w218170 A.G A.π (fun s => T.ι (ζ + s • v)) (· = 1) := by
    intro ζ hζ v hΔ
    have w706694 : Continuous fun s : ℂ => ζ + s • v := continuous_const.add (continuous_id.smul continuous_const)
    have hball : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ζ + s • v ∈ ball T.c (2 * T.r) := by
      refine nhdsWithin_le_nhds (w706694.continuousAt.preimage_mem_nhds ?_)
      simpa using isOpen_ball.mem_nhds (hsub hζ)
    have hdisc : w889499 T fun s => ζ + s • v :=
      ⟨analyticAt_const.add (analyticAt_id.smul analyticAt_const), by simpa using hsub hζ,
        (hball.and hΔ).mono fun s hs => ⟨hs.1, hs.2⟩⟩
    obtain ⟨w691869, w472461⟩ := w938648 n X U T θ a _ hU hT hθ hdisc
    have w579418 : ∑ i, a i * analyticOrderNatAt (fun s : ℂ => (ζ + s • v) i) 0 = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rcases Nat.eq_zero_or_pos (a i) with hi | hi
      · rw [hi, zero_mul]
      · have h0 : analyticOrderNatAt (fun s : ℂ => (ζ + s • v) i) 0 = 0 := by
          by_contra h
          exact hO ζ hζ i hi (by simpa using apply_eq_zero_of_analyticOrderNatAt_ne_zero h)
        rw [h0, mul_zero]
    have h := w557112 _ _ w691869 w472461
    filter_upwards [h] with r hr γ hγ hπ g hg
    exact (hr γ hγ hπ g hg).2 (by rw [w579418]; simp)
  obtain ⟨-, hlift⟩ := w142551 n X A.Z A.G A.π T.ι (v185148 w183258 ρ) (fun ζ => MvPolynomial.eval ζ T.V.Δ)
    A.principal (w223882 w183258 ρ) (w561590 w183258 ρ) (w247572 T.V.Δ).differentiableOn
    (w291618.2.1.mono fun ζ hζ => ⟨hsub hζ.1, hζ.2⟩) hmono
  obtain ⟨w, rfl⟩ := Quotient.exists_rep z
  obtain ⟨τ, w242877, w242663, w330331⟩ := hlift w183258 w hz
  refine ⟨fun ζ => (Quotient.mk'' (τ ζ) : A.v752461 j), ⟨w223882 w183258 ρ |>.inter (w248688 T), ?_, ?_⟩,
    by simp [w242663], fun ζ _ => w330331 ζ⟩
  · exact continuous_quotient_mk'.comp_continuousOn (w242877.mono fun ζ hζ => ⟨hζ.1, hζ.2.2⟩)
  · intro ζ hζ
    have hπ : A.proj j (Quotient.mk'' (τ ζ)) = T.ι ζ := w330331 ζ
    exact ⟨show A.proj j _ ∈ T.V.Ω by rw [hπ]; exact (w291618.2.2 ζ hζ.2).1,
      show T.V.p (A.proj j _) = ζ by rw [hπ]; exact (w291618.2.2 ζ hζ.2).2⟩

private lemma w212627 [TopologicalSpace X] (w938648 : w930367) (w142551 : w442268)
    {U : w166840 X n} {A : v298554 X} {T : v930162 X n} {θ κ φ : X → ℝ} {a : Fin n → ℕ} (hU : U.w712291)
    (hT : T.w892331 U) (hθ : T.v472058 θ fun ζ => (∏ i, ζ i ^ a i)⁻¹) (w557112 : A.w768802 U θ) {j : ℕ}
    {f : A.v752461 j → ℂ} {M C w464890 : ℝ}
    (hcan : ∀ ζ ∈ T.v202846, T.J (T.ι ζ) / v516291 a ζ ≠ 0 ∧
      |κ (T.ι ζ) - Real.log (‖T.J (T.ι ζ) / v516291 a ζ‖ ^ 2)| ≤ w464890) (hC : 0 ≤ C * M)
    (hbound : ∀ (w183258 : v506607 n) (ρ : Fin n → ℝ) (τ : v506607 n → A.v752461 j), (∀ i, 0 < ρ i) → w183258 ∈ T.v202846 →
      v185148 w183258 ρ ⊆ ball T.c (2 * T.r) → (T.V.pull (A.proj j)).w166675 (v185148 w183258 ρ ∩ T.v202846) τ →
      (∀ ζ ∈ v185148 w183258 ρ ∩ T.v202846, A.proj j (τ ζ) = T.ι ζ) →
        ‖f (τ w183258)‖ ^ 2 * ∏ i, ρ i ^ 2 ≤ C * M * Real.exp (φ (T.ι w183258)) * ‖T.J (T.ι w183258)‖ ^ 2)
    {z : A.v752461 j} (hz : A.proj j z ∈ T.V.Ω) (hball : T.V.p (A.proj j z) ∈ ball T.c T.r)
    (hι : T.ι (T.V.p (A.proj j z)) = A.proj j z) :
    ‖f z‖ ^ 2 ≤ C * M * Real.exp w464890 * ((‖T.c‖ + T.r + 1) / T.r) ^ (2 * n) *
      Real.exp (κ (A.proj j z) + φ (A.proj j z)) := by
  have w660042 := hT.1.1
  have hr := hT.2.1
  set x := A.proj j z with w099048
  set w183258 := T.V.p x
  set R := ‖T.c‖ + T.r + 1
  have hc0 := norm_nonneg T.c
  have hR1 : 1 ≤ R := by linarith
  have w599816 : T.r ≤ R := by linarith
  set s := T.r / R with w039754
  have hs0 : 0 < s := div_pos hr (by linarith)
  have hs1 : s ≤ 1 := (div_le_one (by linarith)).2 w599816
  have hsr : s ≤ T.r := div_le_self hr.le hR1
  have hdom : w183258 ∈ T.v202846 := ⟨ball_subset_ball (by linarith) hball, w660042.2.1 _ hz⟩
  obtain ⟨hl, hκ⟩ := hcan w183258 hdom
  have w138407 : v516291 a w183258 ≠ 0 := fun h => hl (by rw [h, div_zero])
  have hnorm : ∀ i, ‖w183258 i‖ ≤ R := by
    intro i
    have h1 : ‖w183258 i - T.c i‖ < T.r := by
      rw [mem_ball, dist_pi_lt_iff hr] at hball
      simpa [dist_eq_norm] using hball i
    have h2 : ‖T.c i‖ ≤ ‖T.c‖ := norm_le_pi_norm T.c i
    calc ‖w183258 i‖ = ‖(w183258 i - T.c i) + T.c i‖ := by congr 1; ring
      _ ≤ ‖w183258 i - T.c i‖ + ‖T.c i‖ := norm_add_le      _ _
      _ ≤ R := by linarith
  set w : Fin n → ℝ := fun i => if 0 < a i then ‖w183258 i‖ else 1 with hw
  set ρ : Fin n → ℝ := fun i => s * w i with hρ
  have w083854 : ∀ i, 0 < ρ i := by
    intro i
    refine mul_pos hs0 ?_
    simp only [hw]
    split_ifs with h
    · exact norm_pos_iff.2 (w434091 w138407 h)
    · exact one_pos
  have w123418 : ∀ i, ρ i ≤ T.r := by
    intro i
    simp only [hρ, hw]
    split_ifs with h
    · calc s * ‖w183258 i‖ ≤ s * R := mul_le_mul_of_nonneg_left (hnorm i) hs0.le
        _ = T.r := by rw [w039754]; field_simp
    · linarith
  have w046632 : ∀ i, 0 < a i → ρ i ≤ ‖w183258 i‖ := by
    intro i hi
    simp only [hρ, hw, hi, ite_true]
    exact mul_le_of_le_one_left (norm_nonneg _) hs1
  have hsub : v185148 w183258 ρ ⊆ ball T.c (2 * T.r) := w343001 hr hball w123418
  have hO : ∀ ζ ∈ v185148 w183258 ρ, ∀ i, 0 < a i → ζ i ≠ 0 := by
    intro ζ hζ i hi h0
    have h1 := hζ i
    rw [h0, zero_sub, norm_neg] at h1
    linarith [w046632 i hi]
  obtain ⟨τ, hτ, w242663, w330331⟩ := w920391 w938648 w142551 hU hT hθ w557112 hsub hO j z hι.symm
  have hB := hbound w183258 ρ τ w083854 hdom hsub hτ w330331
  rw [w242663, hι] at hB
  rw [hι] at hκ hl
  have w728137 : ∏ i, ρ i ^ 2 = s ^ (2 * n) * ‖v516291 a w183258‖ ^ 2 := by
    rw [w483163, ← Finset.prod_pow]
    simp only [hρ, mul_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, hw]
  have w607588 : ‖T.J x‖ ^ 2 ≤ Real.exp (κ x + w464890) * ‖v516291 a w183258‖ ^ 2 := by
    have hpos : 0 < ‖T.J x / v516291 a w183258‖ ^ 2 := by positivity
    have w463900 : Real.log (‖T.J x / v516291 a w183258‖ ^ 2) ≤ κ x + w464890 := by linarith [(abs_le.1 hκ).1]
    have h := (Real.log_le_iff_le_exp hpos).1 w463900
    rw [norm_div, div_pow, div_le_iff₀ (by positivity)] at h
    exact h
  have hW : 0 < ‖v516291 a w183258‖ ^ 2 := by positivity
  have w036682 : ‖f z‖ ^ 2 * s ^ (2 * n) ≤ C * M * Real.exp w464890 * Real.exp (κ x + φ x) := by
    have h2 : ‖f z‖ ^ 2 * s ^ (2 * n) * ‖v516291 a w183258‖ ^ 2 ≤
        C * M * Real.exp w464890 * Real.exp (κ x + φ x) * ‖v516291 a w183258‖ ^ 2 := by
      calc ‖f z‖ ^ 2 * s ^ (2 * n) * ‖v516291 a w183258‖ ^ 2 = ‖f z‖ ^ 2 * ∏ i, ρ i ^ 2 := by rw [w728137]; ring
        _ ≤ C * M * Real.exp (φ x) * ‖T.J x‖ ^ 2 := hB
        _ ≤ C * M * Real.exp (φ x) * (Real.exp (κ x + w464890) * ‖v516291 a w183258‖ ^ 2) :=
          mul_le_mul_of_nonneg_left w607588 (mul_nonneg hC (Real.exp_pos _).le)
        _ = C * M * Real.exp w464890 * Real.exp (κ x + φ x) * ‖v516291 a w183258‖ ^ 2 := by
          rw [show κ x + φ x = φ x + κ x by ring, Real.exp_add, Real.exp_add]; ring
    exact le_of_mul_le_mul_right h2 hW
  have w048101 : (R / T.r) ^ (2 * n) = (s ^ (2 * n))⁻¹ := by rw [w039754, ← inv_pow, inv_div]
  rw [w048101, mul_assoc (C * M * Real.exp w464890), mul_comm ((s ^ (2 * n))⁻¹), ← mul_assoc, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  exact w036682

theorem w093442 : w142500 := by
  intro w727006 common bound w539082 w142551 w938648 n N X _ U A T θ κ Λ a hU hcov w827205 w646187 hT w557112 j f hf
  obtain ⟨hfhol, hfzero, w974765⟩ := hf
  refine ⟨hfhol, hfzero, ?_⟩
  set π := A.proj j
  have hπ : U.v372544 π (A.N j).index := (w539082 X A j).2.1 n U
  set M : ℝ≥0 := ((U.pull π).v296260 fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Λ (π z)))).toNNReal
    with w357003
  have hM : ((U.pull π).v296260 fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Λ (π z)))) ≤ M := by
    rw [w357003]
    exact (ENNReal.coe_toNNReal w974765.ne).ge
  have hSB := fun γ => bound n X U (T γ) Λ hU (hcov.1 γ) w646187 (hT γ).2.1
  choose w058913 w109400 w033900 using hSB
  choose w464890 w330655 using fun γ => (hT γ).2.2
  set K : Fin N → ℝ := fun γ => w058913 γ * M * Real.exp (w464890 γ) *
    ((‖(T γ).c‖ + (T γ).r + 1) / (T γ).r) ^ (2 * n) with w423438
  have hK0 : ∀ γ, 0 ≤ K γ := by
    intro γ
    have hr := (hcov.1 γ).2.1
    have := w109400 γ
    positivity
  have w036682 : ∀ z, π z ∈ U.Ω → (∀ γ, π z ∈ (T γ).V.Ω) →
      ‖f z‖ ^ 2 ≤ (∑ γ, K γ) * Real.exp (κ (π z) + Λ (π z)) := by
    intro z hz w264725
    obtain ⟨γ, hb, hι⟩ := hcov.2 (π z) hz w264725
    have h := w212627 w938648 w142551 hU (hcov.1 γ) (hT γ).1 w557112 (w330655 γ)
      (mul_nonneg (w109400 γ) M.2)
      (fun w183258 ρ τ h1 h2 h3 h4 h5 => w033900 γ _ π _ f M w183258 ρ τ hπ hfhol hM h1 h2 h3 h4 h5) (w264725 γ) hb hι
    exact h.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun γ _ => hK0 γ) (Finset.mem_univ γ))
      (Real.exp_pos _).le)
  have w660042 := (w727006.cover n X _ U π _ hU.1 hπ).1
  have hfc : ContinuousOn f (π ⁻¹' U.Ω) := (w727006.w793227 n _ (U.pull π) w660042).2.2.2.2.2.1 f hfhol
  have w684597 : ContinuousOn π (π ⁻¹' U.Ω) := hπ.1.continuousOn
  have w783857 : ContinuousOn (fun z => (∑ γ, K γ) * Real.exp (κ (π z) + Λ (π z))) (π ⁻¹' U.Ω) :=
    continuousOn_const.mul ((w827205.comp w684597 fun _ hz => hz).add (w646187.comp w684597 fun _ hz => hz)).rexp
  have w692779 := (common n N X U (fun γ => (T γ).V) (fun γ => (T γ).J) hU fun γ => (hcov.1 γ).1).2.2 _ π _ hπ
  refine ⟨∑ γ, K γ, fun z hz => ?_⟩
  have hsub : π ⁻¹' {x ∈ U.Ω | ∀ γ, x ∈ (T γ).V.Ω} ⊆ π ⁻¹' U.Ω := fun _ h => h.1
  exact ContinuousWithinAt.closure_le (w692779 hz) (((hfc.norm.pow 2) z hz).mono hsub) ((w783857 z hz).mono hsub)
    fun z' hz' => w036682 z' hz'.1 hz'.2

end w439130.w705092.w057328
