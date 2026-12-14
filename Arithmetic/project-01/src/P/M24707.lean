import P.M21129

noncomputable section

open MvPolynomial Filter Topology Metric UniformSpace
open Matrix hiding vec
open scoped InnerProductSpace
open w341306 w341306.w776185

namespace w675311.w776185

namespace w887316
variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]

theorem w113447 {p r : ℕ} {x : Fin p → V} {y : Fin p → W} (h : ∀ i j, ⟪x i, x j⟫_ℂ = (r : ℂ)⁻¹ * ⟪y i, y j⟫_ℂ) :
    w923969 x = (r : ℝ)⁻¹ ^ p * w923969 y := by
  have e : Matrix.gram ℂ x = (r : ℂ)⁻¹ • Matrix.gram ℂ y := Matrix.ext h
  rw [w923969, e, det_smul, Fintype.card_fin, w923969, ← Complex.re_ofReal_mul]
  push_cast
  rfl

theorem w142498 {r : ℕ} {x : V} {y : W} (h : ⟪x, x⟫_ℂ = (r : ℂ)⁻¹ * ⟪y, y⟫_ℂ) : ‖x‖ ^ 2 = ‖y‖ ^ 2 / r := by
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  refine Complex.ofReal_injective ?_
  push_cast
  exact h.trans (div_eq_inv_mul _ _).symm

theorem v479243 {Ψ w306442 : ℂ → ℝ} {t₀ : ℂ} {κ l : ℝ} (h : v788731 Ψ t₀ κ) (p : 0 < l) (e : ∀ᶠ t in 𝓝 t₀, w306442 t = l * Ψ t) :
    v788731 w306442 t₀ κ := by
  obtain ⟨g, C, a, b, c⟩ := h
  refine ⟨fun t => (Real.log l : ℂ) + g t, C, analyticAt_const.add a, ?_, (c.and e).mono fun t u => ?_⟩
  · rw [Complex.add_re, Complex.ofReal_re, Real.exp_add, Real.exp_log p, b, e.self_of_nhds]
  · rw [Complex.add_re, Complex.ofReal_re, add_assoc, add_sub_assoc, Real.exp_add, Real.exp_log p, u.2]
    exact mul_le_mul_of_nonneg_left u.1 p.le

theorem w022064 {r x y : ℝ} (p : 0 ≤ r) (q : 0 ≤ y) (h : x ^ 2 ≤ r * y ^ 2) : (√r)⁻¹ * x ≤ y :=
  inv_mul_le_of_le_mul₀ (Real.sqrt_nonneg r) q ((abs_le_of_sq_le_sq' (by rwa [mul_pow, Real.sq_sqrt p]) (by positivity)).2)
end w887316
open w887316

theorem w808332 : w012867 → w775204 → w590136 → w223993 → w938512 → w605949 → w731581 → w604607 → w604217 → w668057 := by
  intro of w354858 hg w592866 w855738 w161593 w136914 vb tg n N d J _ θ hθ a b
  have tg := fun k => tg n N d J θ hθ k a b
  obtain ⟨m, Γ, Z, ε, K, h⟩ := hθ
  have pj : ∀ {k : ℕ} {U : Set (E k)} {G}, w675311.w505523 n d a b U G → ∀ t ∈ U, v547096 d (G t) (Z (G t)) (ε (G t)) := fun F t ht =>
    (h _ (w855738 n N _ d a b J _ _ F t ht)).1
  have key : ∀ {k : ℕ} {U : Set (E k)} {G}, w675311.w505523 n d a b U G → ∀ t ∈ U, ∀ v, ∃ μ, w473805 d (G t) (w219778 d G t v) (ε (G t)) μ ∧ w645109 μ ∧
      ∃ β : Fin (K (G t)).v857391 → Completion (K (G t)).S, (K (G t)).P.w012146 β ∧
        ‖w456816 d θ G t v‖ = (√((K (G t)).v857391 : ℝ))⁻¹ * ‖v821038 (w718061 β ((K (G t)).w076561 μ))‖ := fun {k U G} F t ht v => by
    obtain ⟨μ, hμ⟩ := (w161593.2 n N k d a b J U G (fun t => Z (G t)) (fun t => ε (G t)) F (pj F) t ht v).1
    obtain ⟨β, ι, f, e⟩ := (h _ (w855738 n N _ d a b J _ _ F t ht)).2 _ rfl
    refine ⟨μ, hμ, ((w161593.1 n N d J _ _ _ _ (pj F t ht)).2.2 μ hμ).1, β, f, ?_⟩
    rw [w456816, e _ μ hμ, norm_smul, ι.norm_map, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine ⟨4 / ((n : ℝ) + 1) ^ 2, by positivity, fun k U G F v w s hs => ?_, fun k U G F y hy p v => ?_, fun k U G G' g F F' g1 g2 y hy v => ?_, ?_⟩
  · obtain ⟨r, O, θ', 𝓗, o, H, e⟩ := tg k U G F s hs
    exact ((continuousAt_const.mul (((hg _ n r O θ' 𝓗 H).2 s o).1 v w)).congr
      (eventually_of_mem (H.isOpen.mem_nhds o) fun t ht => (e t ht v w).symm)).continuousWithinAt
  · obtain ⟨r, O, θ', 𝓗, o, H, e⟩ := tg k U G F y hy
    have e1 : ∀ t ∈ O, w907786 d θ G t = (r : ℝ)⁻¹ ^ k * w923969 fun i => v821038 (θ' t (Pi.single i 1)) := fun t ht => w113447 fun i j => e t ht _ _
    have w464246 : AnalyticAt ℂ (fun s : ℂ => y + s • v) 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    have e2 : deriv (fun s : ℂ => y + s • v) 0 = v := (((hasDerivAt_id (0 : ℂ)).smul_const v).const_add y).deriv.trans (one_smul _ _)
    have w694113 : y + (0 : ℂ) • v = y := by rw [zero_smul, add_zero]
    rw [e1 y o] at p
    have p1 := (mul_pos_iff.1 p).resolve_right fun u => u.1.not_ge (by positivity)
    have := w592866 _ n r O θ' 𝓗 H k (fun s : ℂ => y + s • v) (fun i _ => Pi.single i 1) 0 w464246
    simp only [e2, w694113] at this
    rw [w142498 (e y o v v)]
    refine v479243 ((this o (fun _ => analyticAt_const) p1.2).2 ?_) p1.1
      ((w464246.continuousAt.eventually (H.isOpen.mem_nhds (show y + (0 : ℂ) • v ∈ O by rwa [w694113]))).mono fun t ht => e1 _ ht)
    rw [pi_eq_sum_univ' v, map_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · obtain ⟨μ, v1, -, β, f, e⟩ := key F y hy v
    obtain ⟨μ', v1', k', β', f', e'⟩ := key F' y hy v
    obtain ⟨Φ, μ₀, w747348, w583709, w462446, w810668⟩ := w136914 n N k d a b J U G (fun t => Z (G t)) (fun t => ε (G t)) F (pj F) G' g y v _ _ μ μ' F' g1 g2 hy (pj F' y hy) v1 v1'
    obtain ⟨c1, c2⟩ := w354858 n _ Γ _ (K (G y)) _ (K (G' y)) Φ w747348 w583709
    rw [e, e', c2 _ _ β β' f f' μ μ₀ w462446, (of n _ Γ _ (K (G' y)) _ β' f' μ₀ μ' (fun x => (w462446 x).elim fun _ u => u.elim fun W u => ⟨_, W, u.2⟩) k').2.1 w810668]
    exact congrArg (fun r : ℕ => (√(r : ℝ))⁻¹ * _) c1.symm
  · obtain ⟨B, e, w858269, hB⟩ := vb n N d
    refine ⟨n * B, e, 2, fun k U G F y hy v R ρ w588463 w873201 h1 h2 => ?_⟩
    have w669257 : 0 ≤ R := zero_le_one.trans w588463
    rcases w873201.eq_or_lt with rfl | w288486
    · rw [zero_pow two_ne_zero, mul_zero]
      positivity
    obtain ⟨μ, v1, w456038, β, f, e⟩ := key F y hy v
    rw [← le_div_iff₀ (by positivity), e, mul_assoc, mul_div_assoc]
    exact w022064 (Nat.cast_nonneg _) (by positivity) ((of n _ Γ _ (K (G y)) _ β f μ μ w456038 w456038).2.2 _ (by positivity) (hB J _ _ _ _ μ R ρ (pj F y hy) v1 w588463 w288486 h1 h2))

end w675311.w776185
