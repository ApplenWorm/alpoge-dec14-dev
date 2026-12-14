module

public import P.M51086
public import P.M61676

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803.w353126
variable {R : w913560} (S : v232698 R) {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → w453644}
  (E : ∀ p : ℕ × Nat.Primes, σ → w131897 → ZMod ((p.2 : ℕ) ^ R.n)) (α γ : σ) (w : σ × Fin R.n → ℝ≥0)

abbrev w520973 (u : ℤ) : S.v286093 := fun p =>
  S.ζ p (Function.update (E p) α fun ω => E p α ω + (u : ZMod _) * E p γ ω) w
abbrev w039296 (s₁ s₂ : v998482) : S.v286093 := fun p =>
  S.ζ p (Function.update (E p) α fun ω => (s₂ p.1 : ZMod _) * E p α ω + (s₁ p.1 : ZMod _) * E p γ ω) w

variable {E α γ} {k : ℕ} {N : Fin k → ℤ} {s₁ s₂ : v998482}

theorem w303219 (hE : R.w648824 Z E) (w713276 : α ≠ γ) (u : ℤ) :
    R.w648824 (Function.update Z α (Z α + (fun _ => u : v998482) • Z γ)) fun p =>
      Function.update (E p) α fun ω => E p α ω + (u : ZMod _) * E p γ ω := by
  simpa only [one_smul, Pi.one_apply, Int.cast_one, one_mul] using
    hE.w381272 w713276 (β := 1) (χ := fun _ => u) (w913560.w058786 1) (.of_forall fun _ => one_ne_zero)

theorem w522100 (hN : Function.Injective N) (u u' : Fin k → S.v286093) (s₁ s₂ : v998482) : ∀ᶠ p in R.w113581,
    dist (w822533 N u s₁ s₂ p) (w822533 N u' s₁ s₂ p) ≤ ∑ v, dist (u v p) (u' v p) ∧
      w903466.w225675 (w822533 N u s₁ s₂ p) ≤ ∑ v, w903466.w225675 (u v p) :=
  (w877747 R hN).mono fun p hp =>
    w603710 (S.A.res p.2).mass p.2 (w001125.comp hp) (fun v => u v p) (fun v => u' v p) (w910115 (v739766 s₁ s₂ p))

theorem w709763 (hE : R.w648824 Z E) (w713276 : α ≠ γ) (hN : Function.Injective N) (h₂ : R.v860484 s₂)
    (unit : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0) : ∀ᶠ p in R.w113581,
    w903466.w225675 (w822533 N (fun v => w520973 S E α γ w (N v)) s₁ s₂ p) ≤ k * w903466.w225675 (w039296 S E α γ w s₁ s₂ p) := by
  filter_upwards [w522100 S hN (fun v => w520973 S E α γ w (N v)) 0 s₁ s₂, S.w870895,
    eventually_all.2 fun v => (w303219 hE w713276 (N v)).1, (hE.w381272 w713276 (χ := s₁) h₂ unit).1] with p w994276 zeta node point
  refine w994276.2.trans_eq ?_
  rw [Finset.sum_congr rfl fun v _ => w248558 zeta (node v) point w, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]

theorem w067518 (hn : 0 < R.n) (hE : R.w648824 Z E) (w713276 : α ≠ γ) (hN : Function.Injective N)
    (hw : w004246 (fun j => w (α, j)) fun j => w (γ, j)) (h₂ : R.v860484 s₂)
    (unit : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ p in R.w113581,
    k * w903466.w225675 (w039296 S E α γ w s₁ s₂ p) ^ 2 -
        (v296260 R.n (S.w374330 p.1) (fun j => w (α, j)) - v296260 R.n (S.w374330 p.1) fun j => w (γ, j)) - ε * (S.lam p.1 : ℝ) ^ 2 ≤
      w903466.w530770 (w822533 N (fun v => w520973 S E α γ w (N v)) s₁ s₂ p) (w039296 S E α γ w s₁ s₂ p) := by
  filter_upwards [S.w305037 α γ w k ε w713276 hw hε, S.w870895, hE.1, (hE.w381272 w713276 (χ := s₁) h₂ unit).1,
    w877747 R hN, v141600 h₂ unit, R.w042499 s₂ h₂ unit] with p c2 zeta w405995 point inj ne w631263
  have isUnit : IsUnit (s₂ p.1 : ZMod ((p.2 : ℕ) ^ R.n)) := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime, Nat.cast_pow]
    exact ((Nat.prime_iff_prime_int.1 p.2.2).coprime_iff_not_dvd.2 w631263).pow_left
  have bound := c2 (E p) (fun v => N v) (s₂ p.1) (s₁ p.1) (v739766 s₁ s₂ p) w405995
    (by simpa only [w620311 hn] using inj) isUnit
    (by rw [w620311 hn, w620311 hn, div_mul_cancel₀ _ ne])
  simp only [w620311 hn] at bound
  rwa [w248558 zeta point w405995 w]

end w357961.w075803.w353126
