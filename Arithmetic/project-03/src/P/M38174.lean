module

public import P.M37677

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix

def w756212 : Prop :=
  ∀ g N : ℕ, 2 ≤ N → ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M → N ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      w823174 (M * N) γ →
      ∃ (ε : w935068 g M → ℂ) (A : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ)
        (h : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) → ℂ),
        (∀ c c', w244907 M N c c' → ε c = ε c') ∧ ContinuousOn A {τ | w137641 τ} ∧
        ContinuousOn h {x | w137641 x.1} ∧
        ∀ τ, w137641 τ → ∀ z, h (τ, z) ≠ 0 ∧
          ∀ c, w304546 M (w004090 γ τ) (A τ *ᵥ z) c =
            h (τ, z) * ε c * w304546 M τ z c

def w642942 : Prop :=
  w906586 → w533939 → w262013 → w637888 →
    w861045 → w533293 → w364802 →
    w756212 → w712227 → w912035

end w439130.w611278
