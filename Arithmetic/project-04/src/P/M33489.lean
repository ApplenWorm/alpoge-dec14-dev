import P.M51216

noncomputable section

open Set Filter Topology

namespace w439130.w705092.w057328.w524108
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

theorem w090946 (w727006 : v602443) {Y : Type} [TopologicalSpace Y] {k : ℕ} {U : w166840 X n}
    {V : w166840 Y k} {ι : Y → X} (hU : U.w169128) (hV : V.w169128) (hι : ContinuousOn ι V.Ω)
    (hmaps : MapsTo ι V.Ω U.Ω) (w721131 : ∀ i, V.w418478 fun y => U.p (ι y) i) {f : X → ℂ}
    (hf : U.w418478 f) : V.w418478 (f ∘ ι) := by
  have w950166 := w727006.w793227 n X U hU
  have w249175 := w727006.w998366 k Y V hV
  have w938110 : V.w750543 (f ∘ ι) := by
    intro O τ hτ ξ hξ
    have w179353 : O ∈ 𝓝 ξ := hτ.1.mem_nhds hξ
    have hx : ι (τ ξ) ∈ U.Ω := hmaps (hτ.2.2 ξ hξ).1
    obtain ⟨O', ρ, hρ, w695598, w992962, w475551⟩ := (w950166.2.2.2.2.1 f).1 hf.1 _ hx
    have hloc := w950166.2.2.2.1 O' ρ hρ _ w695598
    rw [w992962] at hloc
    have hcont : ContinuousAt (ι ∘ τ) ξ :=
      (hι.comp hτ.2.1 fun η hη => (hτ.2.2 η hη).1).continuousAt w179353
    have htend : Tendsto (ι ∘ τ) (𝓝 ξ) (𝓝[U.Ω] (ι (τ ξ))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hcont, ?_⟩
      filter_upwards [w179353] with η hη using hmaps (hτ.2.2 η hη).1
    have heq : ∀ᶠ η in 𝓝 ξ, ρ (U.p (ι (τ η))) = ι (τ η) := htend.eventually hloc
    have hpd : DifferentiableAt ℂ (fun η => U.p (ι (τ η))) ξ :=
      differentiableAt_pi.2 fun i => ((w721131 i).1 O τ hτ).differentiableAt w179353
    have hfd : DifferentiableAt ℂ (f ∘ ρ) (U.p (ι (τ ξ))) := w475551.differentiableAt (hρ.1.mem_nhds w695598)
    refine ((hfd.comp ξ hpd).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [heq] with η hη
    simp only [Function.comp_apply, hη]
  have hD : V.w418478 fun y => MvPolynomial.eval (U.p (ι y)) U.Δ :=
    w113339 w727006 hV (fun i y => U.p (ι y) i) w721131 U.Δ
  have w219030 : V.w418478 (fun y => MvPolynomial.eval (U.p (ι y)) U.Δ)⁻¹ :=
    w249175.2.2.2.2.1 _ hD fun y hy => hU.2.1 _ (hmaps hy)
  obtain ⟨b, C, hC⟩ := hf.2
  have w654061 : w499515 V fun y => 1 + w142498 (U.p (ι y)) :=
    (w499515.const V zero_le_one).add (w499515.v078602 Finset.univ _ fun i _ =>
      (w499515.w397807 (w721131 i)).pow (fun _ _ => norm_nonneg _) 2)
  have hB : w499515 V fun y => ‖(fun y => MvPolynomial.eval (U.p (ι y)) U.Δ)⁻¹ y‖ ^ b *
      (max C 0 * (1 + w142498 (U.p (ι y))) ^ (b * (U.Δ.totalDegree + 1))) :=
    ((w499515.w397807 w219030).pow (fun _ _ => norm_nonneg _) b).mul
      ((w499515.const V (le_max_right C 0)).mul
        (w654061.pow (fun y _ => zero_le_one.trans (w140862 _)) _)
        fun y _ => pow_nonneg (zero_le_one.trans (w140862 _)) _)
      fun y _ => mul_nonneg (le_max_right C 0) (pow_nonneg (zero_le_one.trans (w140862 _)) _)
  refine w499515.w998366 w938110 (hB.mono fun y hy => ?_)
  have hΔ : MvPolynomial.eval (U.p (ι y)) U.Δ ≠ 0 := hU.2.1 _ (hmaps hy)
  have h := hC (ι y) (hmaps hy)
  have hs0 : 0 ≤ (1 + w142498 (U.p (ι y))) ^ (b * (U.Δ.totalDegree + 1)) :=
    pow_nonneg (zero_le_one.trans (w140862 _)) _
  have hD0 : 0 < ‖MvPolynomial.eval (U.p (ι y)) U.Δ‖ := norm_pos_iff.2 hΔ
  simp only [Pi.inv_apply, norm_inv, Function.comp_apply]
  calc ‖f (ι y)‖ = (‖MvPolynomial.eval (U.p (ι y)) U.Δ‖⁻¹) ^ b *
        (‖MvPolynomial.eval (U.p (ι y)) U.Δ‖ ^ b * ‖f (ι y)‖) := by
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hD0.ne', one_pow, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs0))
          (pow_nonneg (inv_nonneg.2 (norm_nonneg _)) _)

end w439130.w705092.w057328.w524108
