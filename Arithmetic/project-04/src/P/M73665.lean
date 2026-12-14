module
public import P.M10997

@[expose] public section

namespace ModularForm

open UpperHalfPlane Function.Periodic
open scoped MatrixGroups

variable {A : Type*} [CommRing A] [Algebra A ℂ]

theorem w038153.w058390 {a b : ℕ} {c : ℕ → ℕ → A} {f : ℍ → ℍ → ℂ}
    (hf : ∀ (γ : SL(2, ℤ)) τ σ, f τ (γ • σ) = f τ σ) (hc : w038153 1 a b c f) :
    ∃ C : ℕ → ℍ → ℂ, (∀ σ, w747391 1 a (fun m ↦ C m σ) fun τ ↦ f τ σ) ∧
      (∀ m, w747391 1 b (c m) (C m)) ∧ ∀ m (γ : SL(2, ℤ)) σ, C m (γ • σ) = C m σ := by
  have hsum : ∀ m (σ : ℍ), Summable fun n ↦
      algebraMap A ℂ (c m n) * qParam ((1 : ℕ) : ℝ) (σ : ℂ) ^ n := by
    intro m σ
    have hT : qParam ((1 : ℕ) : ℝ) ((UpperHalfPlane.I : ℍ) : ℂ) ^ m ≠ 0 :=
      pow_ne_zero _ (qParam_ne_zero _)
    refine (summable_mul_left_iff hT).mp ((hc UpperHalfPlane.I σ).summable.prod_factor m |>.congr
      fun n ↦ ?_)
    ring
  set C : ℕ → ℍ → ℂ := fun m σ ↦
    (∑' n, algebraMap A ℂ (c m n) * qParam ((1 : ℕ) : ℝ) (σ : ℂ) ^ n) /
      qParam ((1 : ℕ) : ℝ) (σ : ℂ) ^ b with hC
  have w423081 : ∀ σ, w747391 1 a (fun m ↦ C m σ) fun τ ↦ f τ σ := by
    intro σ τ
    have hS : qParam ((1 : ℕ) : ℝ) (σ : ℂ) ^ b ≠ 0 := pow_ne_zero _ (qParam_ne_zero _)
    have h := (hc τ σ).prod_fiberwise fun m ↦ by
      convert (hsum m σ).hasSum.mul_left (qParam ((1 : ℕ) : ℝ) (τ : ℂ) ^ m) using 1
      funext n
      ring
    convert h.div_const (qParam ((1 : ℕ) : ℝ) (σ : ℂ) ^ b) using 1
    · funext m
      simp only [hC, Algebra.algebraMap_self, RingHom.id_apply]
      ring
    · field_simp
  refine ⟨C, w423081, fun m σ ↦ ?_, fun m γ σ ↦ ?_⟩
  · have hS : qParam ((1 : ℕ) : ℝ) (σ : ℂ) ^ b ≠ 0 := pow_ne_zero _ (qParam_ne_zero _)
    convert (hsum m σ).hasSum using 1
    simp only [hC]
    field_simp
  · refine sub_eq_zero.mp (w317353 (N := 1) one_pos
      (d := fun k ↦ C k (γ • σ) - C k σ) (fun τ ↦ ?_) m)
    have h := (w423081 (γ • σ) τ).sub (w423081 σ τ)
    simp only [hf, sub_self, Algebra.algebraMap_self, RingHom.id_apply] at h
    convert h using 1
    funext k
    ring

end ModularForm
