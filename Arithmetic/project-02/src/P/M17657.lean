import P.M55273

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.w374723
open w772194 (v506607 w142498)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private theorem w557297 (U : w166840 X n) : U.v372544 id 1 := by
  refine ⟨fun x _ => ?_, fun x _ => by simp⟩
  have : Subsingleton ((id : X → X) ⁻¹' {x}) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  let H : (id : X → X) ⁻¹' univ ≃ₜ ↥(univ : Set X) × ↥((id : X → X) ⁻¹' {x}) :=
    { toFun := fun e => (⟨e.1, mem_univ _⟩, ⟨x, rfl⟩)
      invFun := fun p => ⟨p.1.1, mem_univ _⟩
      left_inv := fun _ => rfl
      right_inv := fun p => Prod.ext rfl (Subsingleton.elim _ _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ, H, fun _ => rfl⟩

omit [TopologicalSpace X] in
private theorem w854890 {V : w166840 X n} {r k : ℕ} (s : Fin r → X → ℂ) (σ F : X → ℂ) (φ φ₁ ψ : X → ℝ)
    {A P : ℝ} (hk : 0 < k) (hA : 0 < A) (hP : 0 ≤ P) (hφ₁ : ∀ x, φ₁ x = φ x + (n + 1 : ℝ) * ψ x)
    (hs : ∀ x ∈ V.Ω, v728589 s x ≤ A * Real.exp (k * φ x))
    (w216390 : ∀ x ∈ V.Ω, ‖σ x‖ ^ 2 * (1 + w142498 (V.p x)) ≤ P * Real.exp (ψ x)) :
    V.v296260 (fun x => ‖σ x ^ (n + 1) * F x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ₁ x))) ≤
      ENNReal.ofReal (P ^ (n + 1) * A ^ (k : ℝ)⁻¹) *
        V.v296260 (fun x => ‖F x‖ₑ ^ 2 * V.v434556 s (k : ℝ)⁻¹ (n + 1) x) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have w167635 : ∀ x ∈ V.Ω, ‖σ x ^ (n + 1) * F x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ₁ x)) ≤
      ENNReal.ofReal (P ^ (n + 1) * A ^ (k : ℝ)⁻¹) * (‖F x‖ₑ ^ 2 * V.v434556 s (k : ℝ)⁻¹ (n + 1) x) := by
    intro x hx
    have hN : 0 < 1 + w142498 (V.p x) := by unfold w142498; positivity
    set S := (‖σ x‖ ^ 2) ^ (n + 1) with w677583
    have hS : 0 ≤ S := by positivity
    have hL : ‖σ x ^ (n + 1) * F x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ₁ x)) =
        ENNReal.ofReal (S * ‖F x‖ ^ 2 * Real.exp (-φ₁ x)) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [w677583, norm_mul, norm_pow, mul_pow, ← pow_mul, ← pow_mul]
      ring_nf
    rw [hL]
    have w920755 : S * (1 + w142498 (V.p x)) ^ (n + 1) ≤ P ^ (n + 1) * Real.exp ((n + 1 : ℝ) * ψ x) := by
      rw [w677583, ← mul_pow]
      calc _ ≤ (P * Real.exp (ψ x)) ^ (n + 1) := pow_le_pow_left₀ (by positivity) (w216390 x hx) _
        _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
    by_cases w579418 : S * ‖F x‖ ^ 2 * Real.exp (-φ₁ x) = 0
    · rw [w579418, ENNReal.ofReal_zero]; exact zero_le
    have hP' : 0 < P := by
      rcases hP.eq_or_lt with h | h
      · exfalso; apply w579418
        have : S * (1 + w142498 (V.p x)) ^ (n + 1) ≤ 0 := by
          simpa [← h, zero_pow (Nat.succ_ne_zero n)] using w920755
        have hS0 : S = 0 := le_antisymm (nonpos_of_mul_nonpos_left this (by positivity)) hS
        rw [hS0]; ring
      · exact h
    have hK : 0 < P ^ (n + 1) * A ^ (k : ℝ)⁻¹ := by
      have := Real.rpow_pos_of_pos hA (k : ℝ)⁻¹
      positivity
    have hF : F x ≠ 0 := by
      intro h; apply w579418; rw [h]; simp
    unfold w166840.v434556
    set q := v728589 s x with w072005
    have w190203 : 0 ≤ q := by simp only [q, v728589, w142498]; positivity
    rcases w190203.eq_or_lt with hq | hq
    · rw [← hq, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by simpa using hk'),
        ENNReal.top_mul (by simp [ENNReal.ofReal_eq_zero, not_le]; positivity),
        ENNReal.mul_top (by simpa using hF), ENNReal.mul_top (by simpa [ENNReal.ofReal_eq_zero, not_le] using hK)]
      exact le_top
    rw [ENNReal.ofReal_rpow_of_pos hq, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hK.le]
    apply ENNReal.ofReal_le_ofReal
    have w354342 : Real.exp (-φ x) ≤ A ^ (k : ℝ)⁻¹ * q ^ (-(k : ℝ)⁻¹) := by
      have h1 : q ^ (k : ℝ)⁻¹ ≤ A ^ (k : ℝ)⁻¹ * Real.exp (φ x) := by
        calc q ^ (k : ℝ)⁻¹ ≤ (A * Real.exp (k * φ x)) ^ (k : ℝ)⁻¹ :=
              Real.rpow_le_rpow w190203 (hs x hx) (by positivity)
          _ = A ^ (k : ℝ)⁻¹ * Real.exp (φ x) := by
            rw [Real.mul_rpow hA.le (Real.exp_pos _).le, ← Real.exp_mul]
            congr 2; field_simp
      have hu : 0 < q ^ (k : ℝ)⁻¹ := Real.rpow_pos_of_pos hq _
      rw [Real.rpow_neg w190203, ← div_eq_mul_inv, le_div_iff₀ hu]
      calc Real.exp (-φ x) * q ^ (k : ℝ)⁻¹ ≤ Real.exp (-φ x) * (A ^ (k : ℝ)⁻¹ * Real.exp (φ x)) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = A ^ (k : ℝ)⁻¹ := by
          rw [mul_comm, mul_assoc, ← Real.exp_add]; simp
    have w801643 : S * Real.exp (-((n + 1 : ℝ) * ψ x)) ≤ P ^ (n + 1) * ((1 + w142498 (V.p x)) ^ (n + 1))⁻¹ := by
      have w291740 : 0 < (1 + w142498 (V.p x)) ^ (n + 1) := by positivity
      rw [← div_eq_mul_inv, le_div_iff₀ w291740, Real.exp_neg]
      calc S * (Real.exp ((n + 1 : ℝ) * ψ x))⁻¹ * (1 + w142498 (V.p x)) ^ (n + 1)
            = S * (1 + w142498 (V.p x)) ^ (n + 1) * (Real.exp ((n + 1 : ℝ) * ψ x))⁻¹ := by ring
        _ ≤ P ^ (n + 1) * Real.exp ((n + 1 : ℝ) * ψ x) * (Real.exp ((n + 1 : ℝ) * ψ x))⁻¹ :=
            mul_le_mul_of_nonneg_right w920755 (by positivity)
        _ = P ^ (n + 1) := by field_simp
    rw [hφ₁, neg_add, Real.exp_add]
    have hA' : 0 ≤ A ^ (k : ℝ)⁻¹ := by positivity
    calc S * ‖F x‖ ^ 2 * (Real.exp (-φ x) * Real.exp (-((n + 1 : ℝ) * ψ x)))
          = ‖F x‖ ^ 2 * (S * Real.exp (-((n + 1 : ℝ) * ψ x))) * Real.exp (-φ x) := by ring
      _ ≤ ‖F x‖ ^ 2 * (P ^ (n + 1) * ((1 + w142498 (V.p x)) ^ (n + 1))⁻¹) *
            (A ^ (k : ℝ)⁻¹ * q ^ (-(k : ℝ)⁻¹)) := by
          gcongr
      _ = _ := by ring
  unfold w166840.v296260
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ => ?_
  rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun x => w167635 x x.2.1

theorem w153509 : w192028 := by
  intro w727006 w167635 w032733 n d X _ U y b Λ hU hy hind hΛ w466425
  obtain ⟨k, hk, h, ⟨w938110, hoff, A₀, hA₀⟩, w713276⟩ := w466425
  have hN : ∀ x, 0 < w142498 (y x) := by
    intro x
    have h1 : ‖y x 1‖ ^ 2 ≤ w142498 (y x) :=
      Finset.single_le_sum (f := fun i => ‖y x i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ 1)
    rw [(hy.2.1 x).2.2, norm_one, one_pow] at h1
    linarith
  have w537358 : (fun x => y x 1) = (1 : X → ℂ) := funext fun x => (hy.2.1 x).2.2
  have w105903 : U.Indep ((fun i x => y x i) ∘ b) ((fun i x => y x i) 1) := by
    show U.Indep (fun i x => y x (b i)) (fun x => y x 1)
    rw [w537358]; exact hind
  obtain ⟨V, J, σ, P₀, hch, w153245, hσ⟩ := w727006.w265628 n X U (Fin (d + 2)) (fun i x => y x i) 1 b hU hy.2.2 w105903
  obtain ⟨hV, -, -, hcov⟩ := w727006.change n X U V J hU hch
  obtain ⟨-, w559685, -, -, hadj⟩ := hcov X id 1 (w557297 U)
  have hVU : V.Ω ⊆ U.Ω := by
    obtain ⟨g, -, hg, -⟩ := hch.2.2.1
    intro x hx; rw [hg] at hx; exact hx.1
  have w223575 : V.w750543 h := w559685 h w938110
  obtain ⟨x₁, hx₁⟩ : ∃ x, h x ≠ 0 := Function.ne_iff.1 w713276
  have w785401 : x₁ ∈ U.Ω := by
    by_contra hx; exact hx₁ (hoff x₁ hx)
  obtain ⟨x₀, w761201, w342418⟩ : ∃ x₀, h x₀ ≠ 0 ∧ x₀ ∈ V.Ω := by
    have w005232 := (w032733 n 1 X U (fun _ => V) (fun _ => J) hU fun _ => hch).2.2 X id 1 (w557297 U) w785401
    have hcont : ContinuousOn h U.Ω := (w727006.w793227 n X U hU.1).2.2.2.2.2.1 h w938110
    set S : Set X := id ⁻¹' {x ∈ U.Ω | ∀ γ : Fin 1, x ∈ V.Ω} with hS
    have hT : {z | h z ≠ 0} ∈ 𝓝[S] x₁ :=
      nhdsWithin_mono _ (fun z hz => hz.1) ((hcont x₁ w785401).preimage_mem_nhdsWithin (isOpen_ne.mem_nhds hx₁))
    have := mem_closure_iff_nhdsWithin_neBot.1 w005232
    obtain ⟨z, hz, w055033⟩ := Filter.nonempty_of_mem (Filter.inter_mem hT self_mem_nhdsWithin)
    exact ⟨z, hz, w055033.2 0⟩
  obtain ⟨C₂, hC₂⟩ := w167635 n
  have hsq : ∀ x, v728589 (fun _ : Fin 1 => h) x = ‖h x‖ ^ 2 := by
    intro x; simp [v728589, w142498]
  obtain ⟨F, hF, w203289, -, -⟩ := hC₂ X V (Fin 1) (fun _ => h) (k : ℝ)⁻¹ hV.1 (fun _ => w223575) (by positivity) x₀ w342418
    (by rw [hsq]; positivity)
  have w194465 : V.w750543 σ := (hch.2.2.2.1 σ w153245).1
  set φ : X → ℝ := Λ + (n + 1 : ℝ) • v034202 y with hφ
  have w082127 : (fun x => σ x ^ (n + 1) * F x) ∈ V.v179057 φ := by
    refine ⟨fun O τ hτ => ((w194465 O τ hτ).pow (n + 1)).mul (hF.1 O τ hτ), fun x hx => by simp [hF.2.1 x hx], ?_⟩
    refine lt_of_le_of_lt (w854890 (fun _ => h) σ F Λ φ (v034202 y) (A := max A₀ 1) (P := max P₀ 0) hk
      (by positivity) (le_max_right _ _) (fun x => by simp [hφ]) (fun x hx => ?_) (fun x hx => ?_))
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF.2.2)
    · rw [hsq]
      calc ‖h x‖ ^ 2 ≤ A₀ * Real.exp (((k : ℝ) • Λ) x) := hA₀ x (hVU hx)
        _ ≤ max A₀ 1 * Real.exp (k * Λ x) := by
          simp only [Pi.smul_apply, smul_eq_mul]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    · obtain ⟨-, -, h2⟩ := hσ x hx
      have w405181 : v728589 (fun i x => y x i) x = w142498 (y x) := rfl
      rw [w405181] at h2
      rw [v034202, Real.exp_log (hN x)]
      exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hN x).le)
  have hφc : ContinuousOn φ (id ⁻¹' U.Ω) := by
    have w061242 : Continuous (v034202 y) := by
      unfold v034202 w142498
      exact (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hy.1).norm.pow 2).log
        fun x => (hN x).ne'
    exact hΛ.add (w061242.continuousOn.const_smul _)
  obtain ⟨g, hg, w839725⟩ := (hadj φ hφc).1 _ w082127
  refine ⟨g, hg, fun h0 => ?_⟩
  have := w839725 x₀ w342418
  rw [h0] at this
  simp only [Pi.zero_apply, id, w203289, mul_one] at this
  exact mul_ne_zero (pow_ne_zero _ (hσ x₀ w342418).1) (hch.2.2.2.2.2.1 x₀ w342418) this.symm

end w439130.w705092.w374723
