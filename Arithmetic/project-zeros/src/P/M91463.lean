module

public import P.M71440
public import P.M92805
public import P.M06661
public import P.M55327
public import P.M04769

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w046837

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498

structure v724991 (ce c : ℕ) (Θ B x : ℝ) (sc : w816080) (h η : ℝ) (n m r : ℕ) (σ : Type) [Fintype σ] (N' eq eq₂ q₃ : ℕ)
    (k₀ : ℤ) (a b : σ → w189047) (D R o e U δ δ₁ w943200 w801927 em : ℝ) : Prop where
  w370779 : w665743.w864537 ce c B x sc h
  n_eq : sc.n = n
  step : v274379 c Θ sc h η (Fintype.card σ)
  w265841 : Θ ^ 25 ≤ N'
  w880545 : (N' : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ)
  w934843 : N' * D ≤ h * sc.T / 2
  w206267 : (m : ℝ) ≤ n
  w890138 : 0 < η
  w551512 : η ≤ 1 / 10000
  w191703 : ∀ α, (a α).v364617 m 0 (w355499 η)
  w433576 : ∀ α, (b α).v364617 r k₀ ⌈Real.log 2 / η⌉
  w721048 : k₀ ≤ 0
  w146024 : c * Real.log (h * sc.T) ≤ n
  w538480 : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ eq₂
  w764579 : η ≤ (eq * Real.log 2) ^ (-3 : ℝ)
  w419725 : Real.exp (-(k₀ * η)) ≤ Θ
  w260017 : ((2 : ℝ) ^ eq₂) * sc.T ^ 10 ≤ 2 ^ eq
  w822415 : (q₃ : ℝ) * sc.T ^ 10 ≤ 2 ^ eq₂
  w909486 : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q₃
  w221366 : eq * Real.log 2 ≤ Θ
  w374580 : 1 ≤ R
  w998467 : R ≤ Θ
  nonempty : Nonempty σ
  r_le : (r : ℝ) ≤ sc.n
  w127782 : w943200 = sc.T ^ (1 / 1000 : ℝ)
  w285291 : 0 ≤ D
  w855316 : D ≤ h * sc.T
  w270443 : 0 ≤ e
  w174030 : e ≤ 1 / 2
  w690389 : 0 ≤ o
  w301840 : o ≤ sc.T ^ (-(6 / 10 : ℝ))
  w832733 : 0 ≤ δ
  w883062 : sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U
  w185369 : U ≤ sc.T ^ (1 / 1000 : ℝ) / 2
  w983140 : 0 ≤ δ₁
  w828084 : 0 ≤ em
  w273803 : 0 ≤ w801927
  w255998 : w801927 ≤ sc.T ^ (1 / 100 : ℝ)

end w920300.v599355.w046837
