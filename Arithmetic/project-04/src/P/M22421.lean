module
public import P.M39924

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

def w365341 {K : Type} [Field K] (k : Fin 3) (c₄ c₆ b₂ x : K) : K :=
  match k with
  | 0 => c₄ * c₆ * (x + b₂ / 12) / ((c₄ ^ 3 - c₆ ^ 2) / 1728)
  | 1 => c₄ ^ 2 * (x + b₂ / 12) ^ 2 / ((c₄ ^ 3 - c₆ ^ 2) / 1728)
  | 2 => c₆ * (x + b₂ / 12) ^ 3 / ((c₄ ^ 3 - c₆ ^ 2) / 1728)

theorem w200130 {K K' : Type} [Field K] [Field K'] (f : K →+* K') (k : Fin 3) (c₄ c₆ b₂ x : K) :
    f (w365341 k c₄ c₆ b₂ x) = w365341 k (f c₄) (f c₆) (f b₂) (f x) := by
  fin_cases k <;> simp [w365341, map_div₀, map_ofNat]

variable {p : ℕ} [Fact p.Prime]

theorem w936095 (k : Fin 3) (τ : ℍ) : w709496 k p 0 τ = 0 := by
  fin_cases k <;> simp [w709496, w102959, w030968, PeriodPair.weierstrassP_zero]

def w317549 (σ : ℂ ≃+* ℂ) (τ₁ τ₂ : ℍ) (S : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop :=
  ∀ k v, σ (w709496 k p v τ₁) = w709496 k p (S.mulVec v) τ₂

def w234058 (σ : ℂ ≃+* ℂ) (τ₁ τ₂ : ℍ) (S : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop :=
  σ (w996617 p) = w996617 p ^ S.det.val ∧ w317549 σ τ₁ τ₂ S

structure w634954 {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] (L : Type)
    [Field L] [NumberField L] where
  ι : L →+* ℂ
  ζ : L
  τ : (F →+* L) → ℍ
  ξ : (F →+* L) → Fin 3 → (Fin 2 → ZMod p) → L
  S : (L ≃ₐ[ℚ] L) → (F →+* L) → Matrix (Fin 2) (Fin 2) (ZMod p)
  w196243 : IsGalois ℚ L
  embeds : Nonempty (F →+* L)
  root : ι ζ = w996617 p
  invariant : ∀ a, ι (a (W.c₄ ^ 3 / W.Δ)) = w949631 (τ a)
  w766872 : ∀ a k v, ι (ξ a k v) = w709496 k p v (τ a)
  basis : ∀ a, ∃ e : (Fin 2 → ZMod p) →+ (W.map (ι.comp a)).toAffine.Point, Function.Injective e ∧
    (∀ T, p • T = 0 → T ∈ e.range) ∧ ∀ k v, v ≠ 0 →
      w709496 k p v (τ a) = w365341 k (ι (a W.c₄)) (ι (a W.c₆)) (ι (a W.b₂)) ((e v).xRep 0)
  conj : ∀ (s : L ≃ₐ[ℚ] L) a, ∃ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι (s x)) ∧
    w234058 σ (τ a) (τ ((s : L →+* L).comp a)) (S s a)

end w387988.v622112
