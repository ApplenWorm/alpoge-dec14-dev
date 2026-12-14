module
public import P.M85885

@[expose] public section

noncomputable section
namespace w439130.w966260.w279396.w835803
open w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217

theorem w840648 (p : ℕ) {ι : Type} {dep : ι → ℕ} (t : ℝ) (c : v174850 dep) :
    v957260 p (fun _ => t) c = t * v957260 p 1 c := by
  simp only [v957260, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, Finset.mul_sum, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun v _ => by ring

end w439130.w966260.w279396.w835803

open w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217 w439130.w966260.w279396 in
theorem w439130.w966260.w279396.w144818 : w439130.w966260.w279396.w017432 := by
  intro p _ K _ _ n α β _ _ den num T k θ a P hT hP
  classical
  have hgen : ∀ (τ : α ⊕ β → ℝ) (B : ℝ), T (P ^ (a + θ)) ∈ w271546 p _ K τ B → (∀ l, 0 ≤ τ l) →
      w313231 p K n T θ a P ≤ w271546 p _ K τ B := by
    intro τ B hB hτ
    refine Submodule.span_le.mpr ?_
    rintro x ⟨I, -, rfl⟩
    have h := w780248 I hB
    exact w606670.2 fun c hc => le_trans (w606670.1 h c hc) (by linarith [w073840 (p := p) hτ I])
  refine ⟨fun k' hk' => ?_, fun τ t₀ γ ht₀ hτ hγ w261715 => ?_⟩
  · refine hgen 1 k' ?_ (fun _ => by simp)
    have h1 := hT.deg 1 1 _ _ zero_le_one (fun _ => ⟨by simp, by simp⟩) (w539713 hP (a + θ))
    refine w606670.2 fun c hc => le_trans (w606670.1 h1 c hc) ?_
    have hk : ((w500834 n k θ a : ℕ) : ℝ) ≤ k' := by exact_mod_cast hk'
    simp only [w500834] at hk
    push_cast at hk ⊢
    linarith
  · have w551961 : ∀ l, 0 ≤ τ l := fun l => (hτ l).1
    have w248363 : P ∈ w271546 p _ K τ (t₀ * k) := w606670.2 fun c hc => by
      have e1 := w946431 (p := p) (ω' := fun _ => t₀) (fun l => (hτ l).2) c
      rw [w835803.w840648] at e1
      have e2 := w606670.1 hP c hc
      linarith [mul_le_mul_of_nonneg_left e2 ht₀]
    have w462571 : P ^ (a + θ) ∈ w271546 p _ K τ (a * γ + θ * (t₀ * k)) := by
      rw [pow_add]
      exact w294710 (w539713 w261715 a) (w539713 w248363 θ)
    have h1 := hT.deg τ t₀ _ _ ht₀ hτ w462571
    refine hgen τ _ (w606670.2 fun c hc => le_trans (w606670.1 h1 c hc) (le_of_eq ?_)) w551961
    push_cast
    ring
