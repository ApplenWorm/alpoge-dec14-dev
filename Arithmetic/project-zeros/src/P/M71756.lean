module

public import P.M71440
public import P.M92805
public import P.M06661
public import P.M55327
public import P.M04769

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w594127

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498

open Classical

structure v724991 (ce c : ℕ) (Θ B x : ℝ) (sc : w816080) (h η : ℝ) (σ : Type) [Fintype σ] (q q₁ q₁' q₂ q₃ : ℕ)
    (a b : σ → w189047) (m r : ℕ) (k₀ : ℤ) (D R o e U δ δ₁ w943200 w801927 em : ℝ) : Prop where
  w370779 : w665743.w864537 ce c B x sc h
  step : v274379 c Θ sc h η (Fintype.card σ)
  w206267 : (m : ℝ) ≤ sc.n
  r_le : (r : ℝ) ≤ sc.n
  w191703 : ∀ α, (a α).v364617 m 0 (w355499 η)
  w433576 : ∀ α, (b α).v364617 r k₀ ⌈Real.log 2 / η⌉
  w721048 : k₀ ≤ 0
  w419725 : Real.exp (-(k₀ * η)) ≤ Θ
  w639505 : (q₁ : ℝ) * sc.T ^ 10 ≤ q
  w016430 : (q₂ : ℝ) * sc.T ^ 10 ≤ q
  w072587 : (q₁' : ℝ) * sc.T ^ 10 ≤ q₁
  w104736 : (q₁' : ℝ) * sc.T ^ 10 ≤ q₂
  w014003 : (q₃ : ℝ) * sc.T ^ 10 ≤ q₁'
  w909486 : sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q₃
  w221366 : Real.log q ≤ Θ
  w374580 : 1 ≤ R
  w998467 : R ≤ Θ
  nonempty : Nonempty σ
  w285291 : 0 ≤ D
  w855316 : D ≤ h * sc.T
  w127782 : w943200 = sc.T ^ (1 / 1000 : ℝ)
  w690389 : 0 ≤ o
  w301840 : o ≤ sc.T ^ (-(6 / 10 : ℝ))
  w832733 : 0 ≤ δ
  w883062 : sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U
  w185369 : U ≤ sc.T ^ (1 / 1000 : ℝ) / 2
  w983140 : 0 ≤ δ₁
  w828084 : 0 ≤ em
  w273803 : 0 ≤ w801927
  w270443 : 0 ≤ e
  w174030 : e ≤ 1
  w255998 : w801927 ≤ sc.T ^ (1 / 100 : ℝ)

end w920300.v599355.w594127
