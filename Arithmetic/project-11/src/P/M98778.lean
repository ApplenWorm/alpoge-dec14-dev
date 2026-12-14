import P.M59609
import P.M19983

section

namespace w439130
open v896959

def w882494 (s : ℕ) (w187845 kf : ℕ → ℕ) (d t : ℕ) : ℕ := w500368 d (w807948 d t) s (w900349 s d t) (w187845 (w900349 s d t)) (kf (w900349 s d t))

def w109773 (B : ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k → v285448 ι κ φ n s k (B k) (B k)
def w616844 (s : ℕ) (w187845 kf : ℕ → ℕ) : Prop := ∀ l, w117238 s l (w187845 l) (kf l)

theorem v285448.mono {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k J₀ Q J₁ Q₁ : ℕ}
    (h : v285448 ι κ φ n s k J₀ Q) (w513829 : J₀ ≤ J₁) (hQ : Q ≤ Q₁) : v285448 ι κ φ n s k J₁ Q₁ := by
  intro J z ρ u g τ γ M h1 h2 h3 h4 h5 w911673
  have w373745 : ∀ {f : MvPolynomial ι ℤ}, v665907 k Q₁ J f → v665907 k Q J f := fun hf =>
    ⟨hf.1, fun a => (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (w796135 _)).trans (hf.2 a)⟩
  exact h J z ρ u g τ γ M ((Nat.cast_le.2 w513829).trans h1) h2 (fun i => ⟨w373745 (h3 i).1, (h3 i).2⟩)
    (fun j hj => ⟨fun f => ⟨w373745 ((h4 j hj).1 f).1, ((h4 j hj).1 f).2⟩, (h4 j hj).2⟩) h5 w911673

end w439130
