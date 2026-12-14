module
public import P.M43957

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

variable {g M : ℕ}

private lemma w675983 {ι R : Type*} [CommSemiring R] (f : R →+* ℂ)
    (θ : ι → (Fin g → ℂ) → ℂ) (P : MvPolynomial ι R) (z : Fin g → ℂ) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp f) θ P z = eval (fun c => θ c z) (P.map f) := by
  rw [eval_map, coe_eval₂Hom]
  exact MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp f) θ P

private lemma w660404 {ι R : Type*} [CommSemiring R] (f : R →+* ℂ)
    (θ : ι → (Fin g → ℂ) → ℂ) (P : MvPolynomial ι R) :
    P ∈ RingHom.ker (eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp f) θ) ↔
      ∀ z, eval (fun c => θ c z) (P.map f) = 0 := by
  rw [RingHom.mem_ker, funext_iff]
  simp only [w675983, Pi.zero_apply]

theorem w918312 : w336986 := by
  intro hcyc w855606 g M hM hconj τ hτ L _ _ i y hy hζ F _ _ ρ hρ s k hk w099518 σ hσ
  obtain ⟨φ, hφ⟩ := w855606 L i s
  obtain ⟨ζ₁, hζ₁⟩ := (hcyc M hM L i s hζ).1
  have w335495 : φ (w281611 M 1) = w281611 M k := by
    rw [← hζ₁, hφ, w099518 ζ₁ hζ₁]
  obtain ⟨τ', κ', hτ', w532567, hrel⟩ := hconj φ k hk w335495 σ hσ τ hτ
  obtain ⟨w568087, w546330⟩ := hy
  have hcomp : (φ : ℂ →+* ℂ).comp i = s := RingHom.ext hφ
  refine ⟨τ', κ' * φ w568087, hτ', ?_, ?_⟩
  · ext P
    rw [hρ, w798904, w669031, w660404,
      w660404, hrel, map_map, hcomp]
  · rw [w532567, w546330]
    funext c
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_mul, hφ, mul_assoc]

end w439130.w611278
