module

public import P.M71440
public import P.M92805
public import P.M06661
public import P.M55327
public import P.M04769

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w457763

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498

open Classical

structure v724991 (ce c : ℕ) (Θ B x : ℝ) (sc : w816080) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀]
    (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) (k₀ : ℤ) (D R o e U δ δ₁ w943200 w801927 em : ℝ) : Prop where
  w370779 : w665743.w864537 ce c B x sc h
  step : v274379 c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1)))
  w751549 : 0 < β
  w496059 : β ≤ 1 / 500
  w890138 : 0 < η
  w551512 : η ≤ 1 / 10000
  w879364 : 1 ≤ r
  depth : w211475 η m g
  w247121 : ∀ α k, w314079 η β k → r ≤ g α k
  w721048 : k₀ ≤ 0
  w206267 : (m : ℝ) ≤ sc.n
  w419725 : Real.exp (-(k₀ * η)) ≤ Θ
  w639505 : (q₁ : ℝ) * sc.T ^ 10 ≤ q
  w530112 : sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q₁
  w221366 : Real.log q ≤ Θ
  w374580 : 1 ≤ R
  w998467 : R ≤ Θ
  nonempty : Nonempty σ₀
  r_le : (r : ℝ) ≤ sc.n
  w127782 : w943200 = sc.T ^ (1 / 1000 : ℝ)
  w285291 : 0 ≤ D
  w855316 : D ≤ h * sc.T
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

def w308241 {w : w178017} {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} [NeZero q] (q₁ : ℕ) [NeZero q₁]
    (y : w889322 w (w502244.Box fun _ : σ => q)) : w889322 w (w502244.Box fun _ : σ => q) :=
  w889322.smul 10 (w792382 (1 / 10) (fun _ : σ => q₁) y)

end w920300.v599355.w457763
