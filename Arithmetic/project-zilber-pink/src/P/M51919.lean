import Mathlib
import P.M33870
import P.M96595

namespace v648205

namespace w507089

namespace w836705

open NumberField NumberField.InfinitePlace

noncomputable section

open scoped Classical

variable (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

def w186004 (p : Ideal (𝓞 K)) (k : ℕ) : Subgroup Kˣ :=
  Subgroup.closure {a | ∃ x y : 𝓞 K, x ∉ p ∧ y ∉ p ∧ (a : K) * (y : K) = (x : K) ∧ x - y ∈ p ^ k}

def w736621 : Subgroup Kˣ := (Units.map (Algebra.norm K : M →* K)).range

def w111975 (p : Ideal (𝓞 K)) (k : ℕ) : ℕ := (w186004 K p k ⊔ w736621 K M).index

def w646210 : Subgroup Kˣ :=
  Subgroup.closure {a | ∀ v ∈ w685162 K M, 0 < embedding_of_isReal v.2 (a : K)}

def w066961 (S : Finset (Ideal (𝓞 K))) : Subgroup Kˣ :=
  ⨅ (q : Ideal (𝓞 K)) (_ : q.IsMaximal ∧ q ∉ S), w186004 K q 0

def w375808 (S : Finset (Ideal (𝓞 K))) (k : Ideal (𝓞 K) → ℕ) : Subgroup Kˣ :=
  w646210 K M ⊓ ⨅ p ∈ S, (w186004 K p (k p) ⊔ w736621 K M)

def w308719 (p : Ideal (𝓞 K)) : ℕ :=
  Nat.card {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p}

def w853607 (F : Type) [Field F] [NumberField F] (P : Ideal (𝓞 F) → Prop) : Prop :=
  ∀ I : Ideal (𝓞 F), I ≠ ⊥ → ∃ (J : Ideal (𝓞 F)) (a b : 𝓞 F), a ≠ 0 ∧ b ≠ 0 ∧ J ≠ ⊥ ∧
    Ideal.span {a} * I = Ideal.span {b} * J ∧ ∀ Q : Ideal (𝓞 F), Q.IsMaximal → J ≤ Q → P Q

def v490912 (m p : Ideal (𝓞 K)) : ℕ :=
  Multiset.count p (UniqueFactorizationMonoid.normalizedFactors m)

def v928440 (m : Ideal (𝓞 K)) : Finset (Ideal (𝓞 K)) :=
  (UniqueFactorizationMonoid.normalizedFactors m).toFinset

end

end w836705

end w507089

end v648205
