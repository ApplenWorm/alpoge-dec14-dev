module

public import P.M78906
public import P.M81092
public import P.M95510
public import P.M74048
public import P.M38783

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace w920300.v493898

open w883580 w883580.Field w883580.Field.v690086 w357961 w357961.w080701 w903466

section w178017

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w883580.Field.v690086.w178017 L)

def w620349 {σ : Type} {q : σ → ℕ} (X : ∀ α, w131897 → w778835 w.D (q α)) :
    σ × (L ≃ₐ[ℚ] L) → w131897 → 𝓞 L :=
  fun i o => i.2 • w.w623945 1 (X i.1) o

open Classical in
def w996518 (ω : v052466) (S : ℝ) (n : ℕ) {σ : Type} [Fintype σ]
    (a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (q : σ → ℕ) [∀ α, NeZero (q α)] (B e : ℝ) : Prop :=
  ∀ X : ∀ α, w131897 → w778835 w.D (q α), w369767 (fun o α => X α o) → w.w463243 ω S n a (w620349 w X) B e

def w728443 (ω : v052466) (y : w.W.M.F) (x : ∀ P : Nat.Primes, (w.A.res P).M.F) (e δ : ℝ) : Prop :=
  ∃ g : Nat.Primes → ℝ, (∀ P, 0 ≤ g P) ∧ ∑ P ∈ ω.S, ω.w P * g P ≤ e ∧
    ω.w953472 δ fun P => dist (w.v040221 P y) (x P) ≤ g P + δ

end w178017

section Data

variable {N n M : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ)

def w826752 (β : Fin N × Fin n × Fin M) : ℕ → ℝ → ℝ≥0 :=
  w189047.w321324 (w189047.w225257 fun k => f β.1 k - β.2.1) h η

def w183593 (t : Fin N) : ℕ → ℝ → ℝ≥0 :=
  ∑ k' : Fin n, w189047.w321324 (w189047.w225257 fun k => f t k - k') h η

def w305071 (r : ℕ) (β : Fin N × Fin n × Fin M) : w047857.w228079 r :=
  w631223 r (w826752 f h η β) (w183593 (n := n) f h η β.1)

def w599257 (r : ℕ) (ℏ : ℝ) (β : Fin N × Fin n × Fin M) : w047857.w228079 r :=
  w604572 r ℏ (w826752 f h η β) (w183593 (n := n) f h η β.1)

end Data

end w920300.v493898
