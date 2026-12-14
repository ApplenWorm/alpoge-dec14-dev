import P.M57796
import P.M54520
import P.M65890

namespace w595962

open w242173.K Matrix w807688 Height

def w623600 (B : ℝ) (z : ℂ) : Prop := ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ) (x : L),
  i x = z ∧ logHeight₁ x ≤ B * Module.finrank ℚ L

structure v748001 (g k : ℕ) (C : Type) [AddCommGroup C] (Γ : Subgroup (RingAut ℂ)) where
  Ω : Matrix (Fin g) (Fin g) ℂ
  map : V (Fin g) →+ C
  action : Γ →* Module.End ℤ C
  w499241 : w421579 Ω
  ne_zero : k ≠ 0
  surjective : Function.Surjective map
  integral : ∀ a, map a = 0 → ∃ l, a = w502884 l
  exponent : ∀ l, map (k • w502884 l) = 0
  conjugate : ∀ σ : Γ, ∃ F, w750543 Ω 1 F ∧ (∀ l, map l = 0 → v159054 1 (16 • l) F = F) ∧ ∀ n : ℕ, n ≠ 0 →
    ∃ (U : V (Fin g) →ₗ[ℝ] V (Fin g)) (d : ℂ), ∀ a, map (n • a) = 0 → action σ (map a) = map (U a) ∧
      σ.1 (w385834 Ω (4 • a)) = d * F (4 • U a) ∧
        ∀ b, map (n • b) = 0 → σ.1 (ex (16 * sym a b)) = ex (16 * sym (U a) (U b))

namespace v748001
variable {g k : ℕ} {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} (X : v748001 g k C Γ)

def v907411 (F : V (Fin g) → ℂ) : Prop := w750543 X.Ω 1 F ∧ ∀ l, X.map l = 0 → v159054 1 (16 • l) F = F

def w290905 (σ : Γ) (F F' : V (Fin g) → ℂ) : Prop := ∀ (n : ℕ) a a', n ≠ 0 → X.map (n ^ 2 • a) = 0 →
  X.action σ (X.map a) = X.map a' → σ.1 (F ((16 * n) • a)) = F' ((16 * n) • a')

open Classical in
noncomputable def v414582 (b : w529675 (Fin g) (16 * k)) : V (Fin g) → ℂ :=
  if w101243 X.map.ker ((16 : ℝ) • v749107 b) then v159054 1 (v749107 b) (w385834 X.Ω) else 0

structure v149832 (M B : ℕ) (ω : ℂ) : Prop where
  low : w623600 B ω
  orbit : (Set.range fun σ : Γ => σ.1 ω).encard ≤ B
  fixed : ∀ σ : Γ, σ.1 ω = ω → ∀ y, (16 * M) ^ 2 • y = 0 → X.action σ y = y

structure w773997 (M B : ℕ) (F : V (Fin g) → ℂ) : Prop where
  w363672 : ∀ (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (F x)
  low : ∀ x, X.map (M • x) = 0 → w623600 B (F x)

structure w528823 {ι : Type} (ψ : ι → V (Fin g) → ℂ) : Prop where
  isTheta : ∀ i, X.v907411 (ψ i)
  w192247 : ∀ σ i, X.w290905 σ (ψ i) (ψ i)
  w223354 : ∀ b, X.v414582 b ∈ Submodule.span ℂ (Set.range ψ)

structure w887255 {ι : Type} [Fintype ι] (ψ : ι → V (Fin g) → ℂ) (f : (Fin g → ℂ) → ι → ℂ)
    (Λ : AddSubgroup (Fin g → ℂ)) : Prop where
  embeds : w100347 f Λ
  mem_iff : ∀ a, w443008 X.Ω a ∈ Λ ↔ X.map a = 0
  value : ∀ a, ∃ c : ℂ, c ≠ 0 ∧ f (w443008 X.Ω a) = c • fun i => ψ i (16 • a)

end v748001

def w764789 (B B' : ℕ) : ℕ := B * (B * B + B' + 1)

def w683817.v372544 {K : w870640} {A : w589644 K} {e : w340002 →+* ℂ} {g k : ℕ} (F : w683817 A e g)
    (X : v748001 g k (w300491 A (e.comp (algebraMap K w340002))) (v050344 (e '' K))) : Prop :=
  (∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧ ∀ a, X.map a = F.exp (N *ᵥ w443008 X.Ω a)) ∧
    ∀ σ P, (X.action σ P).v207258 = CategoryTheory.CategoryStruct.comp (w756521 (σ.1 : ℂ →+* ℂ)) P.v207258

variable (β : ℕ → ℕ)

def v665085 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, w418149 (β n) n fun {_ _ _ g} F =>
  ∃ X : v748001 g (H n).factorial _ _, F.v372544 X

def w894579 : Prop := ∃ H : ℕ → ℕ → ℕ, Computable₂ H ∧ ∀ n t, w418149 (β n) n fun {_ _ _ g} F =>
  ∀ k M (X : v748001 g k _ _), M ≠ 0 → M ≤ t → 16 * k ∣ M → F.v372544 X → ∃ c ω : ℂ, c ≠ 0 ∧
    X.v149832 M (H n t) ω ∧ ∀ b, X.w773997 M (H n t) (c • X.v414582 b) ∧
      ∀ σ : RingAut ℂ, σ ω = ω → ∀ x, X.map (M • x) = 0 → σ (c * X.v414582 b x) = c * X.v414582 b x

end w595962
