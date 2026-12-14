import P.M17190

noncomputable section

open Set Filter Topology

namespace w439130.w705092.v262492
open w772194 (v506607 w142498)

variable {X : Type} {n : ℕ}

private lemma w140862 (v : v506607 n) : 1 ≤ 1 + w142498 v :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)

private lemma w014240 (v : v506607 n) (i : Fin n) : ‖v i‖ ≤ 1 + w142498 v := by
  have h : ‖v i‖ ^ 2 ≤ w142498 v :=
    Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)
  nlinarith [sq_nonneg (‖v i‖ - 1), norm_nonneg (v i)]

private lemma w644810 (Q : MvPolynomial (Fin n) ℂ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ξ : v506607 n, ‖MvPolynomial.eval ξ Q‖ ≤ K * (1 + w142498 ξ) ^ Q.totalDegree := by
  refine ⟨∑ m ∈ Q.support, ‖Q.coeff m‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun ξ => ?_⟩
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ∏ i, ‖ξ i ^ m i‖ ≤ ∏ i, (1 + w142498 ξ) ^ m i := by
        gcongr with i
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (w014240 ξ i) _
    _ = (1 + w142498 ξ) ^ ∑ i, m i := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (1 + w142498 ξ) ^ Q.totalDegree := by
        refine pow_le_pow_right₀ (w140862 ξ) ?_
        have h := MvPolynomial.le_totalDegree hm
        rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at h

private def w499515 (W : w166840 X n) (φ : X → ℝ) : Prop :=
  ∃ (a b : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x ∈ W.Ω,
    ‖MvPolynomial.eval (W.p x) W.Δ‖ ^ a * φ x ≤ C * (1 + w142498 (W.p x)) ^ b

private lemma w499515.mono {W : w166840 X n} {φ ψ : X → ℝ} (hφ : w499515 W φ)
    (h : ∀ x ∈ W.Ω, ψ x ≤ φ x) : w499515 W ψ := by
  obtain ⟨a, b, C, w819175, hC⟩ := hφ
  exact ⟨a, b, C, w819175, fun x hx =>
    (mul_le_mul_of_nonneg_left (h x hx) (pow_nonneg (norm_nonneg _) _)).trans (hC x hx)⟩

private lemma w499515.const (W : w166840 X n) {c : ℝ} (hc : 0 ≤ c) :
    w499515 W fun _ => c :=
  ⟨0, 0, c, hc, fun x _ => by simp⟩

private lemma w499515.mul {W : w166840 X n} {φ ψ : X → ℝ} (hφ : w499515 W φ)
    (hψ : w499515 W ψ) (w774950 : ∀ x ∈ W.Ω, 0 ≤ ψ x) : w499515 W fun x => φ x * ψ x := by
  obtain ⟨a, b, C, w819175, hC⟩ := hφ
  obtain ⟨a', b', C', w630840, hC'⟩ := hψ
  refine ⟨a + a', b + b', C * C', mul_nonneg w819175 w630840, fun x hx => ?_⟩
  have hs := zero_le_one.trans (w140862 (W.p x))
  calc ‖MvPolynomial.eval (W.p x) W.Δ‖ ^ (a + a') * (φ x * ψ x)
        = (‖MvPolynomial.eval (W.p x) W.Δ‖ ^ a * φ x) * (‖MvPolynomial.eval (W.p x) W.Δ‖ ^ a' * ψ x) := by
          ring
    _ ≤ (C * (1 + w142498 (W.p x)) ^ b) * (C' * (1 + w142498 (W.p x)) ^ b') :=
        mul_le_mul (hC x hx) (hC' x hx) (mul_nonneg (pow_nonneg (norm_nonneg _) _) (w774950 x hx))
          (mul_nonneg w819175 (pow_nonneg hs _))
    _ = C * C' * (1 + w142498 (W.p x)) ^ (b + b') := by ring

private lemma w499515.pow {W : w166840 X n} {φ : X → ℝ} (hφ : w499515 W φ)
    (w018247 : ∀ x ∈ W.Ω, 0 ≤ φ x) (k : ℕ) : w499515 W fun x => φ x ^ k := by
  induction k with
  | zero => exact w499515.mono (w499515.const W zero_le_one) fun x _ => by simp
  | succ k ih =>
    exact w499515.mono (w499515.mul ih hφ w018247) fun x _ => le_of_eq (pow_succ _ _)

private lemma w499515.add {W : w166840 X n} {φ ψ : X → ℝ} (hφ : w499515 W φ)
    (hψ : w499515 W ψ) : w499515 W fun x => φ x + ψ x := by
  obtain ⟨K, hK0, hK⟩ := w644810 W.Δ
  obtain ⟨a, b, C, w819175, hC⟩ := hφ
  obtain ⟨a', b', C', w630840, hC'⟩ := hψ
  refine ⟨a + a', W.Δ.totalDegree * (a + a') + b + b', K ^ a' * C + K ^ a * C', by positivity,
    fun x hx => ?_⟩
  have hs := w140862 (W.p x)
  have hs0 : 0 ≤ 1 + w142498 (W.p x) := zero_le_one.trans hs
  have hD := hK (W.p x)
  have hD0 := norm_nonneg (MvPolynomial.eval (W.p x) W.Δ)
  set D := ‖MvPolynomial.eval (W.p x) W.Δ‖
  set s := 1 + w142498 (W.p x)
  set d := W.Δ.totalDegree
  have e1 : D ^ a' * (D ^ a * φ x) ≤ K ^ a' * C * s ^ (d * (a + a') + b + b') :=
    calc D ^ a' * (D ^ a * φ x) ≤ D ^ a' * (C * s ^ b) :=
          mul_le_mul_of_nonneg_left (hC x hx) (pow_nonneg hD0 _)
      _ ≤ (K * s ^ d) ^ a' * (C * s ^ b) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hD0 hD _) (mul_nonneg w819175 (pow_nonneg hs0 _))
      _ = K ^ a' * C * s ^ (d * a' + b) := by ring
      _ ≤ K ^ a' * C * s ^ (d * (a + a') + b + b') :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by nlinarith))
            (mul_nonneg (pow_nonneg hK0 _) w819175)
  have e2 : D ^ a * (D ^ a' * ψ x) ≤ K ^ a * C' * s ^ (d * (a + a') + b + b') :=
    calc D ^ a * (D ^ a' * ψ x) ≤ D ^ a * (C' * s ^ b') :=
          mul_le_mul_of_nonneg_left (hC' x hx) (pow_nonneg hD0 _)
      _ ≤ (K * s ^ d) ^ a * (C' * s ^ b') :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hD0 hD _) (mul_nonneg w630840 (pow_nonneg hs0 _))
      _ = K ^ a * C' * s ^ (d * a + b') := by ring
      _ ≤ K ^ a * C' * s ^ (d * (a + a') + b + b') :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by nlinarith))
            (mul_nonneg (pow_nonneg hK0 _) w630840)
  calc D ^ (a + a') * (φ x + ψ x) = D ^ a' * (D ^ a * φ x) + D ^ a * (D ^ a' * ψ x) := by ring
    _ ≤ _ := by linarith

private lemma w499515.v078602 {W : w166840 X n} {ι : Type} (s : Finset ι) (φ : ι → X → ℝ)
    (h : ∀ i ∈ s, w499515 W (φ i)) : w499515 W fun x => ∑ i ∈ s, φ i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact w499515.mono (w499515.const W le_rfl) fun x _ => by simp
  | insert i s hi ih =>
    refine w499515.mono (w499515.add (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))) fun x _ => le_of_eq ?_
    rw [Finset.sum_insert hi]

variable [TopologicalSpace X]

private lemma w499515.w397807 {W : w166840 X n} {g : X → ℂ} (hg : W.w418478 g) :
    w499515 W fun x => ‖g x‖ := by
  obtain ⟨a, C, hC⟩ := hg.2
  refine ⟨a, a * (W.Δ.totalDegree + 1), max C 0, le_max_right _ _, fun x hx => (hC x hx).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _)
    (pow_nonneg (zero_le_one.trans (w140862 _)) _)

private lemma w499515.w998366 {W : w166840 X n} {f : X → ℂ} (hf : W.w750543 f)
    (hb : w499515 W fun x => ‖f x‖) : W.w418478 f := by
  obtain ⟨K, hK0, hK⟩ := w644810 W.Δ
  obtain ⟨a, b, C, w819175, hC⟩ := hb
  refine ⟨hf, a + b, K ^ b * C, fun x hx => ?_⟩
  have hs := w140862 (W.p x)
  have hs0 : 0 ≤ 1 + w142498 (W.p x) := zero_le_one.trans hs
  have hD := hK (W.p x)
  have hD0 := norm_nonneg (MvPolynomial.eval (W.p x) W.Δ)
  set D := ‖MvPolynomial.eval (W.p x) W.Δ‖
  set s := 1 + w142498 (W.p x)
  set d := W.Δ.totalDegree
  calc D ^ (a + b) * ‖f x‖ = D ^ b * (D ^ a * ‖f x‖) := by ring
    _ ≤ D ^ b * (C * s ^ b) := mul_le_mul_of_nonneg_left (hC x hx) (pow_nonneg hD0 _)
    _ ≤ (K * s ^ d) ^ b * (C * s ^ b) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hD0 hD _) (mul_nonneg w819175 (pow_nonneg hs0 _))
    _ = K ^ b * C * s ^ (b * (d + 1)) := by ring
    _ ≤ K ^ b * C * s ^ ((a + b) * (d + 1)) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by nlinarith))
          (mul_nonneg (pow_nonneg hK0 _) w819175)

private lemma w113339 (w727006 : v602443) {W : w166840 X n} (hW : W.w169128) {m : ℕ}
    (t : Fin m → X → ℂ) (ht : ∀ i, W.w418478 (t i)) (Q : MvPolynomial (Fin m) ℂ) :
    W.w418478 fun x => MvPolynomial.eval (fun i => t i x) Q := by
  have L := w727006.w998366 n X W hW
  induction Q using MvPolynomial.induction_on with
  | C c => exact L.2.2.1 _ _ (L.1 (MvPolynomial.C c)) fun x _ => by simp
  | add p q hp hq => exact L.2.2.1 _ _ (L.2.1 _ _ hp hq).1 fun x _ => by simp
  | mul_X p i hp => exact L.2.2.1 _ _ (L.2.1 _ _ hp (ht i)).2 fun x _ => by simp

private lemma w779348 (w727006 : v602443) {U V T : w166840 X n} {J : X → ℂ}
    (hU : U.w169128) (hV : U.w575226 V J) (hT : U.w575226 T 1) (w337249 : T.p = U.p)
    (w433252 : T.Ω ⊆ V.Ω) : V.w575226 T fun x => (J x)⁻¹ := by
  have hVs : V.w169128 := hV.1
  have hTs : T.w169128 := hT.1
  obtain ⟨h, hh, w691811, w721131⟩ := hV.2.2.1
  have hUV : ∀ f, U.w418478 f → V.w418478 f := hV.2.2.2.1
  have w632629 : ∀ x ∈ V.Ω, J x ≠ 0 := hV.2.2.2.2.2.1
  have w758730 := hV.2.2.2.2.2.2
  obtain ⟨g, hg, w678711, -⟩ := hT.2.2.1
  have hUT : ∀ f, U.w418478 f → T.w418478 f := hT.2.2.2.1
  have w412011 : ∀ x ∈ V.Ω, x ∈ U.Ω ∧ h x ≠ 0 := fun x hx => by rw [w691811] at hx; exact hx
  have hTU : ∀ x ∈ T.Ω, x ∈ U.Ω := fun x hx => (w412011 x (w433252 hx)).1
  have LU := w727006.w998366 n X U hU
  have LT := w727006.w998366 n X T hTs
  have w950166 := w727006.w793227 n X U hU
  have w729225 := w727006.w793227 n X V hVs
  have hpU : ∀ i, U.w418478 fun x => U.p x i := fun i =>
    LU.2.2.1 _ _ (LU.1 (MvPolynomial.X i)) fun x _ => by simp
  have w534393 : ∀ (O : Set (v506607 n)) (ρ : v506607 n → X), U.w166675 O ρ → ∀ η ∈ O, ρ η ∈ V.Ω →
      DifferentiableAt ℂ (V.p ∘ ρ) η := by
    intro O ρ hρ η hη w289930
    have w163326 : O ∈ 𝓝 η := hρ.1.mem_nhds hη
    have w061861 : DifferentiableAt ℂ (h ∘ ρ) η := (hh.1 O ρ hρ).differentiableAt w163326
    have w713276 : ∀ᶠ ζ in 𝓝 η, ρ ζ ∈ V.Ω := by
      filter_upwards [w163326, w061861.continuousAt.eventually_ne (w412011 _ w289930).2] with ζ hζ hζ'
      rw [w691811]
      exact ⟨(hρ.2.2 ζ hζ).1, hζ'⟩
    refine differentiableAt_pi.2 fun i => ?_
    obtain ⟨w379032, hfi, w109345⟩ := w721131 i
    have w160923 : DifferentiableAt ℂ (w379032 ∘ ρ) η := (hfi.1 O ρ hρ).differentiableAt w163326
    refine (w160923.mul (w061861.inv (w412011 _ w289930).2)).congr_of_eventuallyEq ?_
    filter_upwards [w713276] with ζ hζ
    show _ = w379032 (ρ ζ) * (h (ρ ζ))⁻¹
    rw [← div_eq_mul_inv]
    exact eq_div_of_mul_eq (w412011 _ hζ).2 (w109345 _ hζ)
  have hpT : ∀ i, T.w418478 fun x => V.p x i := by
    intro i
    obtain ⟨w379032, hfi, w109345⟩ := w721131 i
    have hinv : T.w418478 h⁻¹ := LT.2.2.2.2.1 h (hUT h hh) fun x hx => (w412011 x (w433252 hx)).2
    refine LT.2.2.1 _ _ (LT.2.1 _ _ (hUT w379032 hfi) hinv).2 fun x hx => ?_
    simp only [Pi.mul_apply, Pi.inv_apply]
    rw [← w109345 x (w433252 hx), mul_inv_cancel_right₀ (w412011 x (w433252 hx)).2]
  have w778637 : ∀ f, V.w418478 f → T.w418478 f := by
    intro f hf
    have w938110 : T.w750543 f := by
      intro O σ hσ ξ hξ
      have w372342 : U.w166675 O σ := ⟨hσ.1, hσ.2.1, fun ζ hζ =>
        ⟨hTU _ (hσ.2.2 ζ hζ).1, by rw [← w337249]; exact (hσ.2.2 ζ hζ).2⟩⟩
      have hx₀ : σ ξ ∈ V.Ω := w433252 (hσ.2.2 ξ hξ).1
      obtain ⟨O', τ, hτ, w976073, w040810, hfτ⟩ := (w729225.2.2.2.2.1 f).1 hf.1 (σ ξ) hx₀
      have w795788 : Tendsto σ (𝓝 ξ) (𝓝[V.Ω] (σ ξ)) :=
        tendsto_nhdsWithin_iff.2 ⟨hσ.2.1.continuousAt (hσ.1.mem_nhds hξ),
          eventually_of_mem (hσ.1.mem_nhds hξ) fun ζ hζ => w433252 (hσ.2.2 ζ hζ).1⟩
      have w000881 : ∀ᶠ ζ in 𝓝 ξ, τ (V.p (σ ζ)) = σ ζ := by
        have hl := w729225.2.2.2.1 O' τ hτ (V.p (σ ξ)) w976073
        rw [w040810] at hl
        exact w795788.eventually hl
      have hd : DifferentiableAt ℂ ((f ∘ τ) ∘ (V.p ∘ σ)) ξ :=
        (hfτ.differentiableAt (hτ.1.mem_nhds w976073)).comp ξ (w534393 O σ w372342 ξ hξ hx₀)
      refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [w000881] with ζ hζ
      simp only [Function.comp_apply, hζ]
    refine w499515.w998366 w938110 ?_
    obtain ⟨a, C, hC⟩ := hf.2
    have w647932 : ∀ x ∈ T.Ω, MvPolynomial.eval (V.p x) V.Δ ≠ 0 := fun x hx => hVs.2.1 x (w433252 hx)
    have hΔ : T.w418478 (fun x => MvPolynomial.eval (V.p x) V.Δ)⁻¹ :=
      LT.2.2.2.2.1 _ (w113339 w727006 hTs (fun i x => V.p x i) hpT V.Δ) w647932
    have hs : w499515 T fun x => 1 + w142498 (V.p x) :=
      w499515.add (w499515.const T zero_le_one)
        (w499515.v078602 Finset.univ (fun i x => ‖V.p x i‖ ^ 2) fun i _ =>
          w499515.pow (w499515.w397807 (hpT i)) (fun _ _ => norm_nonneg _) 2)
    have hb := w499515.mul
      (w499515.pow (w499515.w397807 hΔ) (fun _ _ => norm_nonneg _) a)
      (w499515.mul (w499515.const T (abs_nonneg C))
        (w499515.pow hs (fun x _ => zero_le_one.trans (w140862 _))
          (a * (V.Δ.totalDegree + 1)))
        fun x _ => pow_nonneg (zero_le_one.trans (w140862 _)) _)
      fun x _ => mul_nonneg (abs_nonneg C) (pow_nonneg (zero_le_one.trans (w140862 _)) _)
    refine w499515.mono hb fun x hx => ?_
    have hD := w647932 x hx
    have hx' := hC x (w433252 hx)
    set D := MvPolynomial.eval (V.p x) V.Δ
    simp only [Pi.inv_apply]
    calc ‖f x‖ = ‖D⁻¹‖ ^ a * (‖D‖ ^ a * ‖f x‖) := by
          rw [← mul_assoc, ← mul_pow, ← norm_mul, inv_mul_cancel₀ hD, norm_one, one_pow, one_mul]
      _ ≤ ‖D⁻¹‖ ^ a * (|C| * (1 + w142498 (V.p x)) ^ (a * (V.Δ.totalDegree + 1))) :=
          mul_le_mul_of_nonneg_left (hx'.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
            (pow_nonneg (zero_le_one.trans (w140862 _)) _))) (pow_nonneg (norm_nonneg _) _)
  refine ⟨hTs, hT.2.1, ⟨g, hUV g hg, ?_, fun i => ⟨fun x => U.p x i * g x,
    hUV _ (LU.2.1 _ _ (hpU i) hg).2, fun x _ => by rw [w337249]⟩⟩, w778637,
    LT.2.2.2.2.1 J (w778637 J hV.2.2.2.2.1) (fun x hx => w632629 x (w433252 hx)),
    fun x hx => inv_ne_zero (w632629 x (w433252 hx)), ?_⟩
  · ext x
    refine ⟨fun hx => ⟨w433252 hx, ?_⟩, fun hx => ?_⟩
    · rw [w678711] at hx
      exact hx.2
    · rw [w678711]
      exact ⟨(w412011 x hx.1).1, hx.2⟩
  · intro O σ hσ ξ hξ w940100
    have hxV : σ ξ ∈ V.Ω := w433252 w940100
    obtain ⟨O', ρ, hρ, w976073, w992962, -⟩ :=
      (w950166.2.2.2.2.1 0).1 (fun _ _ _ => differentiableOn_const 0) (σ ξ) (w412011 _ hxV).1
    have w883543 : ρ (U.p (σ ξ)) ∈ V.Ω := by rw [w992962]; exact hxV
    have w995398 : DifferentiableAt ℂ (V.p ∘ ρ) (U.p (σ ξ)) := w534393 O' ρ hρ _ w976073 w883543
    have w557112 : (fderiv ℂ (V.p ∘ ρ) (U.p (σ ξ))).det = J (σ ξ) := by
      have hj := w758730 O' ρ hρ _ w976073 w883543
      rwa [w992962] at hj
    have w779249 : DifferentiableAt ℂ (U.p ∘ σ) ξ := differentiableAt_pi.2 fun i =>
      ((hUV _ (hpU i)).1 O σ hσ).differentiableAt (hσ.1.mem_nhds hξ)
    have w795788 : Tendsto σ (𝓝 ξ) (𝓝[U.Ω] (σ ξ)) :=
      tendsto_nhdsWithin_iff.2 ⟨hσ.2.1.continuousAt (hσ.1.mem_nhds hξ),
        eventually_of_mem (hσ.1.mem_nhds hξ) fun ζ hζ => (w412011 _ (hσ.2.2 ζ hζ).1).1⟩
    have w000881 : (V.p ∘ ρ) ∘ (U.p ∘ σ) =ᶠ[𝓝 ξ] id := by
      have hl := w950166.2.2.2.1 O' ρ hρ (U.p (σ ξ)) w976073
      rw [w992962] at hl
      filter_upwards [w795788.eventually hl, hσ.1.mem_nhds hξ] with ζ hζ w826106
      simp only [Function.comp_apply, hζ, id_eq]
      exact (hσ.2.2 ζ w826106).2
    have w759487 := ((w995398.hasFDerivAt.comp ξ w779249.hasFDerivAt).congr_of_eventuallyEq w000881.symm).unique
      (hasFDerivAt_id ξ)
    have h1 : (fderiv ℂ (V.p ∘ ρ) (U.p (σ ξ))).det * (fderiv ℂ (U.p ∘ σ) ξ).det = 1 := by
      rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ← LinearMap.det_comp,
        ← ContinuousLinearMap.toLinearMap_comp, w759487, ContinuousLinearMap.coe_id, LinearMap.det_id]
    rw [w337249]
    show _ = (J (σ ξ))⁻¹
    rw [← w557112]
    exact eq_inv_of_mul_eq_one_right h1

theorem w045139 : w876451 := by
  intro w727006 n X _ U V V' J J' hU hV hV'
  obtain ⟨h, hh, w691811, -⟩ := hV.2.2.1
  obtain ⟨h', hh', w702747, -⟩ := hV'.2.2.1
  have LU := w727006.w998366 n X U hU.1
  have w950166 := w727006.w793227 n X U hU.1
  have w713276 : ∃ x ∈ U.Ω, (h * h') x ≠ 0 := by
    obtain ⟨x₀, hx₀⟩ := hV.2.1
    obtain ⟨x', hx'⟩ := hV'.2.1
    rw [w691811] at hx₀
    rw [w702747] at hx'
    have w692779 := (w950166.2.2.2.2.2.2.1 hU.2.isPreconnected h hh.1 ⟨x₀, hx₀.1, hx₀.2⟩).1
    have hnb := mem_closure_iff_nhdsWithin_neBot.1 (w692779 hx'.1)
    have h1 : ∀ᶠ y in 𝓝[U.Ω] x', h' y ≠ 0 :=
      (w950166.2.2.2.2.2.1 h' hh'.1 x' hx'.1).eventually_ne hx'.2
    have h2 := nhdsWithin_mono x' (fun y (hy : y ∈ {x ∈ U.Ω | h x ≠ 0}) => hy.1) h1
    have h3 : ∀ᶠ y in 𝓝[{x ∈ U.Ω | h x ≠ 0}] x', y ∈ {x ∈ U.Ω | h x ≠ 0} := self_mem_nhdsWithin
    obtain ⟨y, hy1, hy2⟩ := (h3.and h2).exists
    exact ⟨y, hy1.1, mul_ne_zero hy1.2 hy2⟩
  obtain ⟨⟨T, hT, w337249, w137398⟩, -⟩ := w727006.w456633 n X U (h * h') hU (LU.2.1 h h' hh hh').2 w713276
  obtain ⟨g, -, w678711, -⟩ := hT.2.2.1
  have hTU : ∀ x ∈ T.Ω, x ∈ U.Ω := fun x hx => by rw [w678711] at hx; exact hx.1
  refine ⟨T, fun x => (J x)⁻¹, fun x => (J' x)⁻¹, w337249,
    w779348 w727006 hU.1 hV hT w337249 fun x hx => ?_,
    w779348 w727006 hU.1 hV' hT w337249 fun x hx => ?_⟩
  · rw [w691811]; exact ⟨hTU x hx, left_ne_zero_of_mul (w137398 x hx)⟩
  · rw [w702747]; exact ⟨hTU x hx, right_ne_zero_of_mul (w137398 x hx)⟩

end w439130.w705092.v262492
