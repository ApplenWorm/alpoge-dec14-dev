import P.M31616
import P.M19585

open w403962.w732699
namespace w595962

open Matrix

section
variable {L κ β ι σ : Type} [Field L] [NumberField L] [Fintype κ]

open Classical in
structure w577365 (c : ℕ) (δ ω : κ → L) : Prop where
  integral : ∀ j, IsIntegral ℤ (ω j)
  dual : ∀ j y, IsIntegral ℤ y → ∃ z : ℤ, Algebra.trace ℚ L (δ j * y) = z
  norm_le : ∀ (φ : L →+* ℂ) j, ‖φ (δ j)‖ ≤ c
  sum_eq : ∀ φ ψ : L →+* ℂ, ∑ j, φ (ω j) * ψ (δ j) = if φ = ψ then 1 else 0
  bounded : ∀ φ : L →+* ℂ, ∃ γ : κ → ℂ, (∀ j, ‖γ j‖ ≤ c) ∧
    ∀ ψ : L →+* ℂ, ∑ j, γ j * ψ (δ j) = if φ = ψ then 1 else 0

noncomputable def w250290 (δ : κ → L) (p : β → L) (v : κ × ((L ≃ₐ[ℚ] L) → β)) : ℚ :=
  Algebra.trace ℚ L (δ v.1 * ∏ s : L ≃ₐ[ℚ] L, s (p (v.2 s)))

def w368697 [Fintype σ] [DecidableEq σ] (T : Matrix ι σ ℂ) (I : σ → ι) : ℂ := (T.submatrix I id).det

variable {g k : ℕ}

noncomputable def w789767 (ψ : ι → w340506 (Fin g) → ℂ) (a : w340506 (Fin g)) :
    Matrix ι (Option (Fin g)) ℂ :=
  of fun l j => j.elim (ψ l a) fun n => deriv (fun s : ℝ => ψ l (a + s • (0, Pi.single n 1))) 0

structure w544855.w616018 (X : w544855 g k ⊤) (N : ℕ) (i : L →+* ℂ) where
  form : (L ≃ₐ[ℚ] L) → v892385 (Fin g) N → w340506 (Fin g) → ℂ
  w211539 : ∀ s b, w463289 X.Ω X.lattice (N ^ 2) (form s b)
  w800783 : ∀ b a, form 1 b a = v779970 N X.Ω ((N : ℝ) • a) b
  value : ∀ a : w882018 (Fin g), (a : w882018 (Fin g) ⧸ X.lattice) ∈ X.v144756 →
    ∃ p : v892385 (Fin g) N → L, ∀ s : L ≃ₐ[ℚ] L, v760179 i (s ∘ p) fun b =>
      form s b (w940000 a)

noncomputable def w544855.w616018.trace {X : w544855 g k ⊤} {N : ℕ} {i : L →+* ℂ}
    (D : X.w616018 N i)
    (δ : κ → L) (v : κ × ((L ≃ₐ[ℚ] L) → v892385 (Fin g) N)) (a : w340506 (Fin g)) : ℂ :=
  ∑ u : L ≃ₐ[ℚ] L, i (u (δ v.1)) * ∏ s, D.form (u * s) (v.2 s) a

end

end w595962
