module
public import P.M66300
public import P.M64703

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open scoped Polynomial.Bivariate

namespace w439130.w250134

def w852813 {F : Type} [Field F] (x u : F) (m n : ℕ) : F := x * u ^ m / u ^ n

def w919218 {F ι : Type} [Field F] (w : AbsoluteValue F ℝ) (u : F) (a : ι → F) (m n : ι → ι → ℕ) : Prop :=
  ∀ i j, i ≠ j → w (w852813 (a j - a i) u (m i j) (n i j)) ≤ 1 ∧
    w (u / w852813 (a j - a i) u (m i j) (n i j)) ≤ 1

variable {s : w119141} {d : ℕ} {la : s.σ.Γ → w566519 s.σ.g d} {X : w194980 s.σ.g d}
  {e : Fin (w738265 s.σ.g d) → X.K} {ψ φ : Type}

open Classical in
def w695717.v563462 (c : w695717 s ψ φ) {R : Type} [CommRing R] (q w389306 : R) (f : φ) : w852238 s.σ.g → R
  | .inl i => if i = c.w296523 then q ^ (8 * (8 * s.σ.g - 8) * c.ε f) else w389306 ^ (c.A * c.ε f)
  | .inr true => 1
  | .inr false => 0

def w119141.w894684 (s : w119141) : ℝ :=
  w283597 s.w387067 * 2 ^ (s.σ.w095456 * s.β.d) *
    (((s.β.r : ℝ) + 2) ^ s.β.r) ^ (s.σ.w095456 * s.β.d + Fintype.card (w852238 s.σ.g) * s.w252263) + (s.β.r + 2)

namespace w433795

variable (C : w433795 la X e)

structure w635257 (lam : w962455 s.σ.g → ℝ) (B : ℝ) (R A U q : ℕ) : Prop where
  w738851 : 2 ≤ U
  w176721 : 2 ≤ q
  small : ∀ l ∈ X.S, FinitePlace.mk l (U : X.F) < 1 ∧ ∀ i j, i ≠ j →
    |Real.log (FinitePlace.mk l (C.a j - C.a i))| ≤ R * |Real.log (FinitePlace.mk l (U : X.F))|
  w865349 : ∀ (v : InfinitePlace X.F) i j, i ≠ j → |Real.log (v (C.a j - C.a i))| ≤ R * Real.log U
  pow_le : (q : ℝ) ^ (8 * (8 * s.σ.g - 8)) ≤ Real.exp B
  w084376 : ∀ i, lam i ≤ (q : ℝ) ^ A
  w464261 : B / (32 * (8 * s.σ.g - 8 : ℕ)) ≤ Real.log q - 2 * Real.log U

structure w993628 (c : w695717 s ψ φ) (lam : w962455 s.σ.g → ℝ) (B : ℝ) where
  U : ℕ
  q : ℕ
  w375968 : HeightOneSpectrum (𝓞 X.F) → ψ ⊕ φ
  w455634 : InfinitePlace X.F → φ
  w738851 : 2 ≤ U
  w176721 : 2 ≤ q
  pow_le : (q : ℝ) ^ (8 * (8 * s.σ.g - 8)) ≤ Real.exp B
  w084376 : ∀ i, lam i ≤ (q : ℝ) ^ c.A
  w464261 : B / (32 * (8 * s.σ.g - 8 : ℕ)) ≤ Real.log q - 2 * Real.log U
  w873999 : lam c.w296523 ≤ Real.exp (-B)
  good : ∀ l ∉ X.S, ∃ p, w375968 l = .inl p ∧ C.pair l = (c.first p, c.second p)
  used : ∀ p, ∃ l ∉ X.S, C.pair l = (c.first p, c.second p)
  w757149 : ∀ l ∈ X.S, ∃ f, w375968 l = .inr f ∧ c.ε f = 0 ∧ c.w123202 f = C.w129725 l ∧
    w919218 (FinitePlace.mk l).1 (U : X.F) C.a (c.raise f) (c.lower f)
  infinite : ∀ v, c.ε (w455634 v) = 1 ∧ c.w123202 (w455634 v) = C.w110820 v ∧
    w919218 v.1 (U : X.F)⁻¹ C.a (c.raise (w455634 v)) (c.lower (w455634 v))

structure v005351 (c : w695717 s ψ φ) (f : w962455 s.σ.g → X.K) (U q : ℕ) (t : w577912 s ψ φ X.F) : Prop where
  w379040 : C.w200862 f t.base
  U_eq : t.base.U = U
  w428177 : t.base.w622650 = (U : X.F)⁻¹
  w128473 : t.base.q = q
  w667577 : t.base.w389306 = (q : X.F)⁻¹
  canonical : ∀ i η, (t.classes.table i η).w487496 (C.v761929 η)
    fun j => c.v563462 (q : X.F) (q : X.F)⁻¹ i j • C.w116414 f η j
  w033886 : ∀ i j k, t.part i j k = w852813 (C.a k - C.a j) (t.small c i) (c.raise i j k) (c.lower i j k)
  w630715 : ∀ i j k, t.w633405 i j k = t.small c i / t.part i j k
  pair : ∀ p, ∀ l ∉ X.S, C.pair l = (c.first p, c.second p) → ∀ z ∈ t.v135461 c (.inl p), FinitePlace.mk l z ≤ 1

end w433795

end w439130.w250134
