module
public import P.M34677

@[expose] public section

noncomputable section
namespace w439130.w250134.w618655
open w357961 w357961.w560388.w846893 MvPolynomial
open w439130.w966260.v542217 (w007973)

namespace v754175

variable {ι κ : Type} [Fintype ι] [Fintype κ] {c p : ℕ} [Fact p.Prime] (S : v754175 ι κ c p)
  (K : Type) [Field K]

private def w745113 {R : Type} [CommRing R] (e i : ℕ) (q : R) : Polynomial (Polynomial R) :=
  Polynomial.C (Polynomial.C q * Polynomial.X ^ i) * Polynomial.X ^ e

private theorem w412353 {R : Type} [CommRing R] (e i e' i' : ℕ) (q q' : R) :
    w745113 e i q * w745113 e' i' q' = w745113 (e + e') (i + i') (q * q') := by
  simp only [w745113, pow_add, map_mul]
  ring

omit [Fact p.Prime] in
private theorem w513857 {ν : Type} {dep : ν → ℕ} {ω ω₁ ω₂ : ν → ℝ} (a b : ℝ)
    (h : ∀ l, ω l = a * ω₁ l + b * ω₂ l) (m : v174850 dep) :
    v957260 p ω m = a * v957260 p ω₁ m + b * v957260 p ω₂ m := by
  simp only [v957260, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, h, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring

omit [Fact p.Prime] in
private theorem w957474 {ν : Type} {dep : ν → ℕ} (ω : ν → ℝ) (v : v973332 dep) :
    v957260 p ω (Finsupp.single v 1) = ω v.1.1 * w269440 p v := by
  simp [v957260, Finsupp.weight_single]

omit [Fact p.Prime] in
private theorem w804728 {ν : Type} {dep : ν → ℕ} (m : v174850 dep) :
    v957260 p (0 : ν → ℝ) m = 0 := by
  simp [v957260, Finsupp.weight_apply]

private theorem w135669 {ν : Type} {dep : ν → ℕ} {ω : ν → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') :
    w271546 p dep K ω γ ≤ w271546 p dep K ω γ' :=
  fun _ hQ => w606670.2 fun a ha => (w606670.1 hQ a ha).trans h

private theorem w504994 {ν : Type} {dep : ν → ℕ} (ω : ν → ℝ) :
    (1 : v129527 K dep) ∈ w271546 p dep K ω 0 := by
  simpa using w539713 (Q := 0) (Submodule.zero_mem (w271546 p dep K ω 0)) 0

private def w153550 : ι ⊕ Option κ → ℝ := Sum.elim 0 fun e => e.elim 0 fun _ => 1

private def w735739 : ι ⊕ Option κ → ℝ := Sum.elim 0 fun e => e.elim 1 fun _ => 0

variable (p) in
private def w371732 (τ : ι → ℝ) (ω : ι ⊕ Option κ → ℝ)
    (F : Polynomial (Polynomial (w007973 K 2 ι))) (m : v174850 fun _ : ι ⊕ Option κ => 2) : Prop :=
  F = 0 ∨ ∃ (e i : ℕ) (q : w007973 K 2 ι), F = w745113 e i q ∧
    (e : ℝ) = p * v957260 p (w153550 (κ := κ)) m ∧ (i : ℝ) = p * v957260 p (w735739 (κ := κ)) m ∧
      q ∈ w271546 p _ K τ (v957260 p ω m)

omit [Fintype ι] [Fintype κ] in
private theorem w329384 (τ : ι → ℝ) (ω : ι ⊕ Option κ → ℝ) :
    w371732 p K τ ω 1 0 :=
  Or.inr ⟨0, 0, 1, by simp [w745113], by simp [v957260], by simp [v957260], by
    simpa [v957260] using w504994 K τ⟩

omit [Fintype ι] [Fintype κ] in
private theorem w371732.mul {τ : ι → ℝ} {ω : ι ⊕ Option κ → ℝ} {F F'} {m m'}
    (h : w371732 p K τ ω F m) (h' : w371732 p K τ ω F' m') :
    w371732 p K τ ω (F * F') (m + m') := by
  rcases h with rfl | ⟨e, i, q, rfl, he, hi, hq⟩
  · exact Or.inl (zero_mul _)
  rcases h' with rfl | ⟨e', i', q', rfl, w681963, hi', hq'⟩
  · exact Or.inl (mul_zero _)
  refine Or.inr ⟨e + e', i + i', q * q', w412353 .., ?_, ?_, ?_⟩
  · simp only [v957260, map_add] at he w681963 ⊢
    push_cast
    rw [he, w681963]
    ring
  · simp only [v957260, map_add] at hi hi' ⊢
    push_cast
    rw [hi, hi']
    ring
  · simpa only [v957260, map_add] using w294710 hq hq'

private theorem w678415 (τ : ι → ℝ) (t₀ : ℝ)
    (hρ : ∀ b, (w418905 p K (S.ρ b)).coeff 0 ∈ w271546 p _ K τ (c * t₀ / p))
    (v : v973332 fun _ : ι ⊕ Option κ => 2) :
    w371732 p K τ (Sum.elim τ fun e => e.elim 0 fun _ => c * t₀)
      (ev K _ (S.w467127 K) (X v)) (Finsupp.single v 1) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hj : v.1.2 < 2 := v.2
  rw [ev, aeval_X]
  rcases hl : v.1.1 with l | _ | b
  · refine Or.inr ⟨0, 0, X ⟨(l, v.1.2), hj⟩, ?_, ?_, ?_, ?_⟩
    · simp [w467127, w745113, w317477, WittVector.map_coeff, Nat.le_of_lt_succ hj]
    · simp [w957474, w153550, hl]
    · simp [w957474, w735739, hl]
    · refine w606670.2 fun a ha => ?_
      unfold X at ha
      rw [Finset.mem_singleton.1 (support_monomial_subset ha), w957474]
      simp only [hl, Sum.elim_inl]
      exact (w957474 (dep := fun _ : ι => 2) τ ⟨(l, v.1.2), hj⟩).le
  · rcases hj' : v.1.2 with _ | _ | j
    · refine Or.inr ⟨0, 1, 1, ?_, ?_, ?_, ?_⟩
      · simp [w467127, w745113, WittVector.teichmuller_coeff_zero]
      · simp [w957474, w153550, hl]
      · simp only [w957474, w735739, w269440, hl, hj']
        field_simp
        simp
      · simpa [w957474, hl] using w504994 K τ
    · refine Or.inl ?_
      simp only [w467127]
      exact WittVector.teichmuller_coeff_pos _ _ _ (by omega)
    · omega
  · rcases hj' : v.1.2 with _ | _ | j
    · refine Or.inr ⟨1, 0, (w418905 p K (S.ρ b)).coeff 0, ?_, ?_, ?_, ?_⟩
      · simp only [w467127, WittVector.teichmuller_coeff_zero, w745113, pow_zero, pow_one,
          mul_one]
        ring
      · simp only [w957474, w153550, w269440, hl, hj']
        field_simp
        simp
      · simp [w957474, w735739, hl]
      · refine w135669 K (le_of_eq ?_) (hρ b)
        simp [w957474, w269440, hl, hj']
        field_simp
    · refine Or.inl ?_
      simp only [w467127]
      exact WittVector.teichmuller_coeff_pos _ _ _ (by omega)
    · omega

private theorem w238561 (τ : ι → ℝ) (t₀ : ℝ)
    (hρ : ∀ b, (w418905 p K (S.ρ b)).coeff 0 ∈ w271546 p _ K τ (c * t₀ / p))
    (m : v174850 fun _ : ι ⊕ Option κ => 2) :
    w371732 p K τ (Sum.elim τ fun e => e.elim 0 fun _ => c * t₀)
      (ev K _ (S.w467127 K) (monomial m 1)) m := by
  induction m using Finsupp.induction_linear with
  | zero => simpa using w329384 K τ _
  | add f g hf hg =>
    rw [← mul_one (1 : K), ← monomial_mul_monomial, map_mul]
    exact hf.mul K hg
  | single v k =>
    rw [← X_pow_eq_monomial, map_pow]
    induction k with
    | zero => simpa using w329384 K τ _
    | succ k ih =>
      rw [pow_succ, Finsupp.single_add]
      exact ih.mul K (w678415 S K τ t₀ hρ v)

private theorem w699261 (τ : ι → ℝ) (t₀ γ : ℝ) (ht₀ : 0 ≤ t₀)
    (hΔ : (w418905 p K S.Δ).coeff 0 ∈ w271546 p _ K τ (c * t₀ / p))
    (hρ : ∀ b, (w418905 p K (S.ρ b)).coeff 0 ∈ w271546 p _ K τ (c * t₀ / p))
    (m : v174850 fun _ : ι ⊕ Option κ => 2)
    (hm₁ : v957260 p (Sum.elim τ fun e => e.elim 0 fun _ => -(2 * 0 + c * t₀)) m ≤ γ)
    (hm₂ : v957260 p (Sum.elim (0 : ι → ℝ) fun e => e.elim 1 fun _ => -(2 * 1 + c * 0)) m ≤ 0)
    {j : ℕ} (hj : j < p) :
    Polynomial.eval ((w418905 p K S.Δ).coeff 0) (Polynomial.reflect (2 * p)
      ((ev K _ (S.w467127 K) (monomial m 1)).coeff j)) ∈ w271546 p _ K τ (γ + 4 * c * t₀) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  rcases w238561 S K τ t₀ hρ m with h | ⟨e, i, q, h, he, hi, hq⟩
  · simp [h]
  rw [h, w745113, Polynomial.coeff_C_mul_X_pow]
  split_ifs with w862095
  swap
  · simp
  subst w862095
  have w070888 : (j : ℝ) < p := Nat.cast_lt.2 hj
  have w656865 := w513857 (p := p) (ω := Sum.elim τ fun e => e.elim 0 fun _ => c * t₀)
    (ω₁ := Sum.elim τ fun e => e.elim 0 fun _ => -(2 * 0 + c * t₀)) (ω₂ := w153550 (κ := κ))
    1 (2 * c * t₀) (by rintro (l | _ | b) <;> simp [w153550]; ring) m
  have w251600 := w513857 (p := p)
    (ω := Sum.elim (0 : ι → ℝ) fun e => e.elim 1 fun _ => -(2 * 1 + c * 0))
    (ω₁ := w735739 (κ := κ)) (ω₂ := w153550 (κ := κ)) 1 (-2)
    (by rintro (l | _ | b) <;> simp [w153550, w735739]) m
  set y := v957260 p (w153550 (κ := κ)) m
  have hy1 : y ≤ 1 := by nlinarith
  have hy0 : 0 ≤ y := by nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have w123861 : i ≤ 2 * p := by exact_mod_cast (show (i : ℝ) ≤ 2 * p by nlinarith)
  rw [Polynomial.reflect_C_mul_X_pow, Polynomial.revAt_le w123861, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  refine w135669 K ?_ (w294710 hq (w539713 hΔ (2 * p - i)))
  have hct : (0 : ℝ) ≤ c * t₀ := by positivity
  have hsub : ((2 * p - i : ℕ) : ℝ) * (c * t₀ / p) ≤ 2 * c * t₀ := by
    have h2 : ((2 * p - i : ℕ) : ℝ) ≤ 2 * p := by
      rw [Nat.cast_sub w123861]
      push_cast
      linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    calc ((2 * p - i : ℕ) : ℝ) * (c * t₀ / p) ≤ 2 * p * (c * t₀ / p) := by gcongr
      _ = 2 * c * t₀ := by field_simp
  nlinarith

end v754175

open v754175

theorem w422442 : w768826 := by
  intro hcf w221939 ι κ _ _ c p _ S K _ _ τ t₀ γ ht₀ hτ A hA
  have hΔ := ((hcf p K ι S.Δ).1 c τ t₀ S.w965315 ht₀ fun l => (hτ l).2).1
  have hρ := fun b => ((hcf p K ι (S.ρ b)).1 c τ t₀ (S.w502997 b) ht₀ fun l => (hτ l).2).1
  have h₁ := w221939 ι κ c p S K τ t₀ 0 γ ht₀ le_rfl hτ A hA
  have h₂ := w221939 ι κ c p S K 0 0 1 0 le_rfl zero_le_one (fun _ => ⟨le_rfl, le_rfl⟩) A
    (w606670.2 fun a _ => (w804728 a).le)
  rw [v209279, ← support_sum_monomial_coeff (S.shift K A), map_sum]
  refine Submodule.sum_mem _ fun j hj => Finset.sum_induction _
    (fun F : Polynomial (Polynomial (w007973 K 2 ι)) =>
      Polynomial.eval ((w418905 p K S.Δ).coeff 0) (Polynomial.reflect (2 * p) (F.coeff j)) ∈
        w271546 p _ K τ (γ + 4 * c * t₀))
    (fun F F' hF hF' => by
      rw [Polynomial.coeff_add, Polynomial.reflect_add, Polynomial.eval_add]
      exact add_mem hF hF')
    (by simp) fun m hm => ?_
  have w295639 : monomial m ((S.shift K A).coeff m) = (S.shift K A).coeff m • monomial m 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [w295639, map_smul, Polynomial.coeff_smul, Algebra.smul_def, Polynomial.algebraMap_apply,
    Polynomial.reflect_C_mul, Polynomial.eval_mul, Polynomial.eval_C, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (w699261 S K τ t₀ γ ht₀ hΔ hρ m
    (w606670.1 h₁ m hm) (w606670.1 h₂ m hm) (Finset.mem_range.1 hj))

end w439130.w250134.w618655
