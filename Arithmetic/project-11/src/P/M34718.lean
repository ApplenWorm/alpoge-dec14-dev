import P.M93939
import P.M43777

open scoped NNReal BigOperators

noncomputable section

namespace w403962.w466854

open w357961 w357961.w075803 w903466 w403962.w982958

private theorem w281562 {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] {E : σ → w131897 → ZMod (p ^ n)} (hE : w369767 fun ω α => E α ω) {α γ : σ}
    (w713276 : α ≠ γ) {b : ZMod (p ^ n)} (hb : IsUnit b) (c : ZMod (p ^ n)) :
    w369767 fun ω δ => Function.update E α (fun ω => b * E α ω + c * E γ ω) δ ω := by
  convert hE.comp (w080701.w904530 (w016296.w474792 α γ b c)
    (w016296.w423247 w713276 hb c)) using 1
  funext ω δ
  by_cases hδ : δ = α
  · subst hδ
    simp [w016296.w474792]
  · simp [w016296.w474792, hδ]

def w534523 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w080701.w630197 p) (n : ℕ) (ζ : w745122 W n) (κ κ₁ : ℝ)
      (l : ℝ≥0)
    {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) (k : ℕ) (e e₀ b : ℝ)
    (E : σ → w131897 → ZMod (p ^ n)) (N : Fin k → ℤ) (s₁ s₂ : ℤ) (u : Fin k → W.M.F) (x : W.M.F),
    w216828 ζ κ κ₁ l → w151421 ζ κ α γ a k e → 0 < n → α ≠ γ → 0 < k → w369767 (fun ω α => E α ω) →
    Function.Injective (fun v => (N v : ZMod p)) → ¬ (p : ℤ) ∣ s₂ →
    (∀ v, dist (u v)
        (ζ (Function.update E α fun ω => E α ω + (N v : ZMod (p ^ n)) * E γ ω) a) ≤ e₀) →
    dist x (v568159 (K := AlgebraicClosure (ZMod p)) p (fun v => w910115 (N v : ZMod p)) u
        (w910115 ((s₁ : ZMod p) / s₂))) ≤ b →
    let w056248 := Function.update E α fun ω => (s₂ : ZMod (p ^ n)) * E α ω + (s₁ : ZMod (p ^ n)) * E γ ω
    let r := w225675 (ζ E a)
    let δ := k * e₀ + b
    let μ := v296260 n κ (fun j => a (α, j)) - v296260 n κ (fun j => a (γ, j)) + e
    k * r ^ 2 - μ - δ * r ≤ w530770 x (ζ w056248 a) ∧ dist ((k : ℝ≥0)⁻¹ • x) (ζ w056248 a) ≤ δ / k + √(2 * μ / k) ∧
      w225675 x ≤ k * r + δ

theorem w814542 : w534523 := by
  intro p _ _ W n ζ κ κ₁ l σ _ _ α γ a k e e₀ b E N s₁ s₂ u x hζ hcb hn w713276 hk hE hN hs₂ hu hx
  dsimp only
  have w793873 : ((s₂ : ℤ) : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hunit : IsUnit ((s₂ : ℤ) : ZMod (p ^ n)) := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime, Nat.cast_pow]
    exact ((Nat.prime_iff_prime_int.1 Fact.out).coprime_iff_not_dvd.2 hs₂).pow_left
  have bound := hcb E (fun v => (N v : ZMod (p ^ n))) (s₂ : ZMod (p ^ n)) (s₁ : ZMod (p ^ n))
    ((s₁ : ZMod p) / s₂) hE (by simpa only [w353126.w620311 hn] using hN) hunit
    (by rw [w353126.w620311 hn, w353126.w620311 hn, div_mul_cancel₀ _ w793873])
  simp only [w353126.w620311 hn] at bound
  have w255646 : ∀ v, w369767 fun ω δ =>
      Function.update E α (fun ω => E α ω + (N v : ZMod (p ^ n)) * E γ ω) δ ω := fun v => by
    simpa only [one_mul] using w281562 hE w713276 isUnit_one (N v : ZMod (p ^ n))
  have w254702 := w353126.w248558 hζ (w281562 hE w713276 hunit (s₁ : ZMod (p ^ n))) hE a
  set z : Fin k → W.M.F := fun v =>
    ζ (Function.update E α fun ω => E α ω + (N v : ZMod (p ^ n)) * E γ ω) a
  set s := w910115 ((s₁ : ZMod p) / (s₂ : ZMod p))
  set h := v568159 (K := AlgebraicClosure (ZMod p)) p (fun v => w910115 (N v : ZMod p)) z s
  have hinj : Function.Injective fun v => w910115 (N v : ZMod p) :=
    w353126.w001125.comp hN
  have w831357 : w225675 h ≤ k * w225675 (ζ E a) := (w603710 W.mass p hinj z z s).2.trans_eq <| by
    simp [z, w353126.w248558 hζ (w255646 _) hE a]
  have hsum : ∑ v, dist (u v) (z v) ≤ k * e₀ :=
    (Finset.sum_le_sum fun v _ => hu v).trans_eq (by simp)
  have w752278 : dist x h ≤ k * e₀ + b := by
    linarith [(w603710 W.mass p hinj u z s).1,
      dist_triangle x (v568159 (K := AlgebraicClosure (ZMod p)) p (fun v => w910115 (N v : ZMod p)) u s) h]
  have hip : k * w225675 (ζ E a) ^ 2 - (v296260 n κ (fun j => a (α, j)) - v296260 n κ (fun j => a (γ, j)) + e)
      ≤ w530770 h (ζ (Function.update E α fun ω =>
        (s₂ : ZMod (p ^ n)) * E α ω + (s₁ : ZMod (p ^ n)) * E γ ω) a) := by
    linarith
  have w459568 := w353126.w125725 hk w831357 w254702 hip w752278
  refine ⟨w459568.1, w459568.2, ?_⟩
  have hx₀ : w225675 x = dist x 0 := rfl
  have hh₀ : w225675 h = dist h 0 := rfl
  linarith [dist_triangle x h 0]

end w403962.w466854
