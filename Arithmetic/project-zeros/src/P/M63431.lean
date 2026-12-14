import Mathlib
import P.M33870
import P.M20871
import P.M96595
import P.M51919

namespace v648205.w538264.w107924

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable (K : Type) [Field K] [NumberField K]

def w223195 (n : ℕ) : Subgroup Kˣ := (powMonoidHom n : Kˣ →* Kˣ).range

def w728110 (S : Finset (Ideal (𝓞 K))) (k : ℕ) : Subgroup Kˣ :=
  ⨅ p ∈ S, w507089.w836705.w186004 K p k

def w306585 (n : ℕ) (S : Finset (Ideal (𝓞 K))) (k : ℕ) : Subgroup Kˣ :=
  w223195 K n ⊔ w728110 K S k ⊔ w507089.w836705.w066961 K S

def w831993 (S : Finset (Ideal (𝓞 K))) (J : Ideal (𝓞 K)) : Prop :=
  ∀ Q : Ideal (𝓞 K), Q.IsMaximal → J ≤ Q → Q ∈ S

def w691864 (S : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) : Prop :=
  ∀ p ∈ S, ¬ I ≤ p

def w281100 (n : ℕ) (S : Finset (Ideal (𝓞 K))) (k : ℕ) (ρ : Ideal (𝓞 K) → Kˣ ⧸ w306585 K n S k) :
    Prop :=
  ∀ (I J : Ideal (𝓞 K)) (a b : 𝓞 K) (u : Kˣ), I ≠ ⊥ → J ≠ ⊥ → a ≠ 0 → w831993 K S J →
    Ideal.span {a} * I = Ideal.span {b} * J → (u : K) * (a : K) = (b : K) →
      ρ I = (u : Kˣ ⧸ w306585 K n S k)

def w777038 (n : ℕ) (L : Type) [Field L] [NumberField L] [Algebra K L] (G : Set Kˣ) : Prop :=
  (∀ u ∈ G, ∃ α : L, α ^ n = algebraMap K L u) ∧
    ∀ σ : Gal(L/K), (∀ α : L, (∃ u ∈ G, α ^ n = algebraMap K L u) → σ α = α) → σ = 1

end

end v648205.w538264.w107924
