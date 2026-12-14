import Mathlib
set_option autoImplicit false

namespace w249175.P.w621890
variable {Q V T D ι : Type} [Field Q] (e : Q →+* ℂ)
theorem v467982 {y y' : ι → Q} {s t : ℂ} (s0 : s ≠ 0) (t0 : t ≠ 0) (h : ∀ i, s * e (y i) = t * e (y' i)) : ∃ c : Q, c ≠ 0 ∧ y = c • y' := by
  by_cases z : y' = 0
  · exact ⟨1, one_ne_zero, funext fun i => by simpa [z, s0] using h i⟩
  obtain ⟨i, n⟩ := Function.ne_iff.1 z
  have k : s * e (y i / y' i) = t := by rw [map_div₀, ← mul_div_assoc, h, mul_div_cancel_right₀ _ ((map_ne_zero e).2 n)]
  refine ⟨y i / y' i, fun c => t0 (by rw [← k, c, map_zero, mul_zero]), funext fun j => e.injective (mul_left_cancel₀ s0 ?_)⟩
  rw [h, Pi.smul_apply, smul_eq_mul, map_mul, ← mul_assoc, k]
theorem w857491 (s : ℂ) (y : ι → Q) {n : ℕ} (w : Fin n → ι) : ∏ i, (s • (e ∘ y)) (w i) = s ^ n * e (∏ i, y (w i)) := by
  simp [Finset.prod_mul_distrib]
theorem v537254 [Fintype ι] [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [AddCommGroup T] [AddCommGroup D] {F : V → ι → ℂ} (cF : Continuous F)
    (ne : ∀ v, F v ≠ 0) {r : D → V} (w726233 : DenseRange r) (w425014 : ∀ a b, r (a + b) = r a + r b ∧ r (a - b) = r a - r b) (R : T → V → Prop) (w069986 : ∀ t, ∃ v, R t v)
    (add : ∀ a b v v', R a v → R b v' → R (a + b) (v + v') ∧ R (a - b) (v - v')) {x : T → ι → Q} (val : ∀ t v, R t v → ∃ c : ℂ, F v = c • (e ∘ x t))
    (inj : ∀ a b v v' (s : ℂ), R a v → R b v' → F v = s • F v' → a = b) {τ : D → T} (tor : ∀ a, R (τ a) (r a)) {ξ : D → ι → Q} {c : ℂ} (hξ : ∀ a, F (r a) = c • (e ∘ ξ a)) :
    (∀ a b, (∃ c : Q, c ≠ 0 ∧ x a = c • x b) → a = b) ∧ (∀ a, ∃ c : Q, c ≠ 0 ∧ ξ a = c • x (τ a)) ∧
      (∀ b n (p : (Fin n → ι) → Q), (∀ a, ∑ w, p w * ∏ i, x (τ a) (w i) = 0) → ∑ w, p w * ∏ i, x b (w i) = 0) ∧ (∀ a, x a ≠ 0) ∧
      ∀ L : ι × ι → (Fin 2 → ι) × (Fin 2 → ι) → Q, (∀ a b q, ∑ w, L q w * ((∏ i, ξ a (w.1 i)) * ∏ i, ξ b (w.2 i)) = ξ (a + b) q.1 * ξ (a - b) q.2) → ∀ a b,
        ∃ c : Q, c ≠ 0 ∧ (fun q => ∑ w, L q w * ((∏ i, x a (w.1 i)) * ∏ i, x b (w.2 i))) = c • fun q : ι × ι => x (a + b) q.1 * x (a - b) q.2 := by
  have nz : ∀ {v} {s : ℂ} {y : ι → ℂ}, F v = s • y → s ≠ 0 := fun h z => ne _ (by rw [h, z, zero_smul])
  refine ⟨fun a b ⟨k, _, h⟩ => ?_, fun a => ?_, fun b n p h => ?_, fun a z => ?_, fun L h a b => ?_⟩
  · obtain ⟨v, p⟩ := w069986 a
    obtain ⟨v', p'⟩ := w069986 b
    obtain ⟨s, q⟩ := val a v p
    obtain ⟨s', q'⟩ := val b v' p'
    refine inj a b v v' (s * e k / s') p p' (funext fun i => ?_)
    rw [q, q', h, smul_smul, div_mul_cancel₀ _ (nz q')]
    simp [mul_assoc]
  · obtain ⟨s, q⟩ := val _ _ (tor a)
    exact v467982 e (nz (hξ a)) (nz q) (congrFun ((hξ a).symm.trans q))
  · have k : ∀ {v s t}, F v = s • (e ∘ x t) → ∑ w, e (p w) * ∏ i, F v (w i) = s ^ n * e (∑ w, p w * ∏ i, x t (w i)) := fun q => by
      simp only [q, w857491, map_sum, map_mul, Finset.mul_sum, mul_left_comm]
    obtain ⟨v, u⟩ := w069986 b
    obtain ⟨s, q⟩ := val b v u
    have : ∑ w, e (p w) * ∏ i, F v (w i) = 0 := w726233.induction_on (p := fun v => ∑ w, e (p w) * ∏ i, F v (w i) = 0) v (isClosed_eq (by fun_prop) continuous_const) fun a => by
      obtain ⟨s, q⟩ := val _ _ (tor a)
      rw [k q, h, map_zero, mul_zero]
    exact (map_eq_zero e).1 ((mul_eq_zero.1 ((k q).symm.trans this)).resolve_left (pow_ne_zero n (nz q)))
  · obtain ⟨v, u⟩ := w069986 a
    obtain ⟨s, q⟩ := val a v u
    exact ne v (q.trans (funext fun i => by simp [z]))
  · have k : ∀ {v v' : V} {s s' : ℂ} {y y' : ι → Q} q, F v = s • (e ∘ y) → F v' = s' • (e ∘ y') → ∑ w, e (L q w) * ((∏ i, F v (w.1 i)) * ∏ i, F v' (w.2 i)) =
        s ^ 2 * s' ^ 2 * e (∑ w, L q w * ((∏ i, y (w.1 i)) * ∏ i, y' (w.2 i))) := fun q p p' => by
      simp only [p, p', w857491, map_sum, map_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => by ring
    obtain ⟨v, u⟩ := w069986 a
    obtain ⟨v', u'⟩ := w069986 b
    obtain ⟨s, p⟩ := val a v u
    obtain ⟨s', p'⟩ := val b v' u'
    obtain ⟨t, m⟩ := val _ _ (add a b v v' u u').1
    obtain ⟨t', m'⟩ := val _ _ (add a b v v' u u').2
    refine v467982 e (mul_ne_zero (pow_ne_zero 2 (nz p)) (pow_ne_zero 2 (nz p'))) (mul_ne_zero (pow_ne_zero 2 (nz (hξ 0))) (mul_ne_zero (nz m) (nz m'))) fun q => ?_
    have := w726233.induction_on₂ (p := fun v v' => ∑ w, e (L q w) * ((∏ i, F v (w.1 i)) * ∏ i, F v' (w.2 i)) = c ^ 2 * (F (v + v') q.1 * F (v - v') q.2))
      (isClosed_eq (by fun_prop) (by fun_prop)) (fun a b => by
        rw [k q (hξ a) (hξ b), h, ← (w425014 a b).1, ← (w425014 a b).2, hξ, hξ]
        simp only [map_mul, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
        ring) v v'
    rw [← k q p p', this, m, m']
    simp only [map_mul, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    ring
theorem den (n : Type) : DenseRange fun a : (n → ℚ) × (n → ℚ) => ((fun i => a.1 i, fun i => a.2 i) : (n → ℝ) × (n → ℝ)) :=
  (DenseRange.piMap fun _ : n => Rat.denseRange_cast (𝕜 := ℝ)).prodMap (DenseRange.piMap fun _ : n => Rat.denseRange_cast (𝕜 := ℝ))
end w249175.P.w621890
