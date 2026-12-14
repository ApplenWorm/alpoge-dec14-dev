import P.M56630
import P.M43777

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.v902892.w727035.w501877
open w357961 w357961.w075803 w903466 w357961.w080701 w357961.w075803.w353126 w357961.w075803.w016296
  w439130.E.v208099 w439130.E.v902892

theorem w440379 {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {E : σ → w131897 → ZMod (p ^ n)} (hE : w369767 fun ω α => E α ω) {α γ : σ} (w713276 : α ≠ γ)
    {b : ZMod (p ^ n)}
    (hb : IsUnit b) (c : ZMod (p ^ n)) :
    w369767 fun ω δ => Function.update E α (fun ω => b * E α ω + c * E γ ω) δ ω := by
  have := hE.comp (w904530 (w474792 α γ b c) (w423247 w713276 hb c))
  convert this using 1
  funext ω δ
  by_cases hδ : δ = α
  · subst hδ
    simp [w474792]
  · simp [w474792, hδ]

theorem w274584 : w745676 := by
  intro p _ _ W n ζ κ κ₁ l σ _ _ α γ a k e e₀ b E N s₁ s₂ u x hζ hcb hn w713276 hk hE hN hs₂ hu hx
  dsimp only
  have hp : ((s₂ : ℤ) : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have isUnit : IsUnit ((s₂ : ℤ) : ZMod (p ^ n)) := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime, Nat.cast_pow]
    exact ((Nat.prime_iff_prime_int.1 (Fact.out : p.Prime)).coprime_iff_not_dvd.2 hs₂).pow_left
  have bound := hcb E (fun v => ((N v : ℤ) : ZMod (p ^ n))) ((s₂ : ℤ) : ZMod (p ^ n))
      ((s₁ : ℤ) : ZMod (p ^ n))
    (((s₁ : ℤ) : ZMod p) / ((s₂ : ℤ) : ZMod p)) hE (by simpa only [w620311 hn] using hN) isUnit
    (by rw [w620311 hn, w620311 hn, div_mul_cancel₀ _ hp])
  simp only [w620311 hn] at bound
  have hinj : Function.Injective fun v => w910115 (((N v : ℤ) : ZMod p)) := w001125.comp hN
  have w255646 : ∀ v, w369767 fun ω δ =>
      Function.update E α (fun ω => E α ω + ((N v : ℤ) : ZMod (p ^ n)) * E γ ω) δ ω := fun v => by
    simpa only [one_mul] using w440379 hE w713276 isUnit_one ((N v : ℤ) : ZMod (p ^ n))
  have hUs := w440379 hE w713276 isUnit ((s₁ : ℤ) : ZMod (p ^ n))
  have w737876 := w248558 hζ hUs hE a
  set z : Fin k → W.M.F := fun v =>
    ζ (Function.update E α fun ω => E α ω + ((N v : ℤ) : ZMod (p ^ n)) * E γ ω) a with hz
  set s := w910115 (((s₁ : ℤ) : ZMod p) / ((s₂ : ℤ) : ZMod p)) with hs
  set h := v568159 (K := AlgebraicClosure (ZMod p)) p (fun v => w910115 (((N v : ℤ) : ZMod p))) z s with hh
  have w994276 := w603710 W.mass p hinj u z s
  have w945234 := w603710 W.mass p hinj z z s
  have w240097 : w903466.w225675 h ≤ k * w903466.w225675 (ζ E a) := w945234.2.trans_eq (by
    rw [Finset.sum_congr rfl fun v _ => w248558 hζ (w255646 v) hE a, Finset.sum_const,
        Finset.card_fin,
      nsmul_eq_mul])
  have hsum : ∑ v, dist (u v) (z v) ≤ k * e₀ := by
    refine (Finset.sum_le_sum fun v _ => hu v).trans_eq ?_
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have w305471 : dist x h ≤ k * e₀ + b := by
    have t := dist_triangle x (v568159 (K := AlgebraicClosure (ZMod p)) p
        (fun v => w910115 (((N v : ℤ) : ZMod p))) u s) h
    linarith [w994276.1]
  have w530770 : k * w903466.w225675 (ζ E a) ^ 2 -
      (v296260 n κ (fun j => a (α, j)) - v296260 n κ (fun j => a (γ, j)) + e) ≤
      w903466.w530770 h (ζ (Function.update E α fun ω =>
          ((s₂ : ℤ) : ZMod (p ^ n)) * E α ω + ((s₁ : ℤ) : ZMod (p ^ n)) * E γ ω) a) := by
    have := bound
    linarith
  have w597550 := w125725 hk w240097 w737876 w530770 w305471
  refine ⟨w597550.1, w597550.2, ?_⟩
  have t := dist_triangle x h 0
  change dist x 0 ≤ _
  have e1 : w903466.w225675 h = dist h 0 := rfl
  linarith

end w439130.E.v902892.w727035.w501877
