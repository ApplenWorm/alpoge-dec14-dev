import P.M61568
import P.M11906
import P.M83427

set_option autoImplicit false
noncomputable section
namespace w581521.w380013
open Matrix
open Lie (v298013)

def w557007 : Prop := ∀ (p m : ℕ) (R : Type) [CommRing R] (t : Fin m → R), w590302 p R →
  (∃ f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ Ideal.span {(p : R)}, f.Etale ∧
    ∀ i, f (MvPolynomial.X i) = Ideal.Quotient.mk _ (t i)) → ∀ (B : Type) [CommRing B] (I : Ideal B), IsAdicComplete I B →
  (p : B) ∈ I → ∀ (x : R →+* B ⧸ I) (τ : Fin m → B), (∀ i, Ideal.Quotient.mk I (τ i) = x (t i)) →
    ∃! x' : R →+* B, (Ideal.Quotient.mk I).comp x' = x ∧ ∀ i, x' (t i) = τ i
def w983227 : Prop := ∀ n l (H : w692049.w555103 n l), w476069.Std H → ∃ N : ℕ, 0 < N ∧ (∀ g : w427199 n ℂ, v298013 H.L g → g ^ N ∈ w476069.G H ⊤ ⊤ ∧
  ∀ k ∈ w476069.G H ⊤ (⊤ : Subring ℂ), g * k * g⁻¹ ∈ w476069.G H ⊤ ⊤) ∧
  ∃ cl : w427199 n ℂ → Fin N, ∀ g g', v298013 H.L g → v298013 H.L g' → cl g = cl g' → g * g'⁻¹ ∈ w476069.G H ⊤ ⊤
def w400799 : Prop := ∀ n (L : w148367 n) (α : w427199 n ℚ) (N : ℕ), (w825663 L ℚ).det ≠ 0 → v298013 L α → 0 < N →
  (∀ i j, ((α - 1) i j / 3).den.Coprime 3) → ∃ s u : w427199 n ℂ, v298013 L s ∧ v298013 L u ∧ w933418.v083616 α = s ^ N * u ^ N ∧
    ∀ W : Submodule ℂ (w295602 n ℂ), (∀ x, ∀ y ∈ W, ad L ℂ x *ᵥ y ∈ W) → (∀ y ∈ W, w933418.v083616 α *ᵥ y ∈ W) → ∀ y ∈ W, s *ᵥ y ∈ W ∧ u *ᵥ y ∈ W
def w753542 : Prop := ∀ n (L : w148367 n), (w825663 L ℚ).det ≠ 0 → ∃ c : ℕ, 0 < c ∧ ∀ (K : Type) [Field K] [CharZero K] (h : w295602 n K) (z : K),
  z ≠ 0 → (∃ s : Finset ℤ, Polynomial.aeval (ad L K h) (∏ i ∈ s, (Polynomial.X - Polynomial.C i : Polynomial ℤ)) = 0) →
  ∃ τ ∈ Submonoid.closure {u | ∃ x, IsNilpotent (ad L K x) ∧ u = IsNilpotent.exp (ad L K x)},
    ∀ (x : w295602 n K) (i : ℤ), ad L K h *ᵥ x = (i : K) • x → τ *ᵥ x = z ^ (c * i) • x
def w782148 : Prop := w707926 fun p _ _ _ H μ Λ R _ a A _ => ∀ m' (R' : Type) [CommRing R'] (a' : w151962 _ m' R') (η : R' →+* R) Γ,
  a'.v364617 p H μ Λ → w231902 H Λ Γ → w925180 H μ Γ → (∀ i, w373940 H a a' (a.d i) (RingHom.id R) η Γ) → ∀ I (π : A) (x : R →+* A) y,
    w544874 p I π → v974137 (Ideal.span {π}) (x.comp η) y → ∃ x', v974137 (Ideal.span {π}) x x' ∧ x'.comp η = y
def w937554 : Prop := ∀ (D : w063846) 𝔱, Top.w976102 D → w933418.w524132 D D.y₀ 𝔱 → E.w102596 D ∧ ∃ (l : ℕ) (H : w692049.w555103 D.n l) (P : w427199 D.n ℂ), w476069.Std H ∧
  IsUnit P ∧ (∀ i j, IsAlgebraic ℚ (P i j)) ∧ (∀ x, P * ad H.L ℂ x = ad D.L ℂ (P *ᵥ x) * P) ∧
    ∀ x, w476069.w111766 H x → P *ᵥ x ∈ Submodule.span ℂ (v337716 '' (w398963 𝔱 : Set (w295602 D.n ℝ)))
def w246759 : Prop := ∀ (D : w063846) 𝔱, Top.w976102 D → w933418.w524132 D D.y₀ 𝔱 → ∃ (c : ℕ) (ζ : ℂ), IsAlgebraic ℚ ζ ∧ ∀ p (e : Loc p), c < p →
  e.v.σ ζ = ζ → (∀ h ∈ Submodule.span ℂ (v337716 '' (w398963 𝔱 : Set (w295602 D.n ℝ))), (∀ (x : w295602 D.n ℂ) (l : ℂ), x ≠ 0 →
    ad D.L ℂ h *ᵥ x = l • x → ∃ k : ℤ, l = k) → ∃ δ', w933418.v261831 e.w 𝔱 3 h δ') → w149144 D p
def w587707 : Prop := w476069.w243048 → w476069.w781405 → w983227
def w590482 : Prop := w476069.w334230 → w400799
def w469288 : Prop := w476069.w334230 → w753542
def w237805 : Prop := w476069.w243048 → w476069.w710439 → w090124 → w670887 → w366161 → w782148
def w083962 : Prop := w476069.w243048 → w476069.w781405 → w476069.w776871 → E.w416950 → w234091.w294633 → w460388 → w937554 → w246759
end w581521.w380013
