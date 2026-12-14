module
public import P.M46447

@[expose] public section
namespace w387988

open UpperHalfPlane
open scoped Manifold

private lemma w973700 {l : ℕ} (hl : 0 < l) (τ : ℍ) :
    (w932128 l none τ : ℂ) = (l : ℂ) * τ := by
  have w588651 : 0 < ((l : ℂ) * τ).im := by
    rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    exact mul_pos (by exact_mod_cast hl) τ.im_pos
  simp only [w932128]
  rw [ofComplex_apply_of_im_pos w588651]

private lemma w077282 {l : ℕ} (hl : 0 < l) :
    MDiff (w932128 l none) := by
  intro τ
  have w588651 : 0 < ((l : ℂ) * τ).im := by
    rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    exact mul_pos (by exact_mod_cast hl) τ.im_pos
  have hmul : MDiff fun σ : ℍ => (l : ℂ) * σ := by
    rw [mdifferentiable_iff]
    exact (differentiable_id.const_mul (l : ℂ)).differentiableOn.congr fun z hz => by
      simp [ofComplex_apply_of_im_pos hz]
  exact (mdifferentiableAt_ofComplex w588651).comp τ (hmul τ)

private lemma w369550 (N l : ℕ) (z : ℂ) :
    Function.Periodic.qParam N ((l : ℂ) * z) = Function.Periodic.qParam N z ^ l := by
  simp only [Function.Periodic.qParam]
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem w935909.w865301 {N A l : ℕ} (hl : 0 < l) {f : ℍ → ℂ} {β : ℕ → ℂ}
    (h : w935909 N A f β) :
    w935909 N (l * A) (fun τ => f (w932128 l none τ)) fun n =>
      if l ∣ n then β (n / l) else 0 := by
  refine ⟨fun τ => (h.1 _).comp τ (w077282 hl τ), fun τ => ?_⟩
  have hs := h.2 (w932128 l none τ)
  rw [w973700 hl, w369550] at hs
  have hinj : Function.Injective fun m : ℕ => l * m := fun a b hab =>
    Nat.eq_of_mul_eq_mul_left hl hab
  rw [← hinj.hasSum_iff]
  · rw [pow_mul]
    convert hs using 1
    funext m
    simp [Function.comp, Nat.mul_div_cancel_left m hl, pow_mul]
  · intro n hn
    have : ¬ l ∣ n := fun ⟨m, hm⟩ => hn ⟨m, hm.symm⟩
    simp [this]

theorem w431735.w865301 {N l : ℕ} (hl : 0 < l) {I : AddSubgroup ℂ} {f : ℍ → ℂ}
    (h : w431735 N I f) : w431735 N I fun τ => f (w932128 l none τ) := by
  obtain ⟨A, β, hβ, hA⟩ := h
  refine ⟨l * A, _, fun n => ?_, hA.w865301 hl⟩
  split_ifs
  · exact hβ _
  · exact I.zero_mem

end w387988
