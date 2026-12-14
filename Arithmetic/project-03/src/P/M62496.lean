module
public import P.M36453

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893
open MvPolynomial

variable (p : ℕ) {ι : Type} {dep : ι → ℕ}

def w088082 (dep : ι → ℕ) : v973332 dep → ℕ := fun β => β.1.2 + 1

def w935783 (ω : ι → ℝ) (a : v174850 dep) : ℝ := Finsupp.weight (fun β => ω β.1.1 / (p : ℝ) ^ β.1.2) a

def v818239 (a : v174850 dep) : ℝ := Finsupp.weight (fun β => (β.1.2 : ℝ) / (p : ℝ) ^ β.1.2) a

section
variable (dep) (K : Type) [CommRing K]
def w582451 (ω : ι → ℝ) (γ : ℝ) : Submodule K (v129527 K dep) := restrictSupport K {a | w935783 p ω a ≤ γ}
def w679824 (ω : ι → ℝ) (γ : ℝ) : Submodule K (v129527 K dep) := restrictSupport K {a | w935783 p ω a < γ}
def w807993 (ω : ι → ℝ) (γ : ℝ) : Submodule K (v129527 K dep) := restrictSupport K {a | γ ≤ w935783 p ω a}
end

variable {p} [Fact p.Prime] {K : Type} [Field K] {E : Type} [Ring E] [Algebra K E]

def val (t : v174850 dep →₀ E) (ε : w300491 p ι K) : E := t.sum fun I x => ev K dep ε (monomial I 1) • x

variable (p K) in
structure w710721 (t : v174850 dep →₀ E) : Prop where
  zero : t 0 = 1
  add : ∀ ε ε' : w300491 p ι K, val t (ε + ε') = val t ε * val t ε'

variable [DecidableEq ι]

variable (p K) in
def w189907 (t : v174850 dep →₀ E) (S : (ι → ℕ) → Prop) : Submodule K E :=
  Submodule.span K {x | ∃ I, S (w731930 p I) ∧ x = t I}

variable (p K) in
def w406730 (D : ℕ) (t : v174850 (w088082 dep) →₀ E) (s : v174850 dep) : Submodule K E :=
  w189907 p K t fun w => ∀ β, w β = p ^ D * s β

variable (p K dep) in
structure v411299 [Fintype ι] (π : ∀ N : ℝ, v129527 K dep →ₗ[K] w461399 p dep K N) (e : (ι → ℤ) → v129527 K dep) : Prop where
  surj : ∀ N : ℝ, N ≤ p → Function.Surjective (π N)
  ker : ∀ N : ℝ, N ≤ p → LinearMap.ker (π N) = w807993 p dep K 1 N
  w265309 : ∀ z, constantCoeff (e z) = 1
  w905348 : ∀ N : ℝ, N ≤ p → ∀ z (T : Finset ι) (θ : ℝ),
    ((w582451 p dep K (w502878 T) θ).map (LinearMap.mulLeft K (e z))).map (π N) =
      w181772 p dep K N (w084218 dep K (w664217 p K z) (w502878 T) θ)
  w278090 : ∀ N : ℝ, N ≤ p → ∀ τ : ι → ℝ, (∀ l, 0 ≤ τ l) → ∀ γ : ℝ,
    (w807993 p dep K τ γ).map (π N) = w181772 p dep K N (w240864 p dep K τ γ)

variable (p K) in
structure Lift [Fintype ι] (D : ℕ) (t : v174850 (w088082 dep) →₀ E) (e : (ι → ℤ) → v129527 K dep)
    (ϱ : v129527 K dep →ₐ[K] E) (ν : v973332 dep → E) : Prop where
  w870149 : ∀ β, ν β ∈ w406730 p K D t (Finsupp.single β 1)
  lead : ∀ a : v174850 dep, ∀ L : List (v973332 dep), L.Nodup → (∀ β, β ∈ L) →
    ϱ (monomial a 1) - (L.map fun β => ν β ^ a β).prod ∈
      ⨆ s ∈ {s : v174850 dep | (∀ l, w935783 p (w502878 {l}) s = w935783 p (w502878 {l}) a) ∧ v818239 p a < v818239 p s}, w406730 p K D t s
  point : ∀ z : ι → ℤ, ∃ J ∈ w189907 p K t fun w => ∀ β, w β ≤ 2 * p ^ (D + β.1.2),
    ϱ (e z) - val t (w664217 p K fun β : v973332 dep => z β.1.1) * J ∈
      w189907 p K t fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2)
  top : ∀ β : v973332 dep, ∃ J ∈ w189907 p K t fun w => w β ≤ 2 * p ^ (D + β.1.2) ∧ ∀ β' ≠ β, w β' = 0,
    ∃ f : Polynomial K, f.coeff 0 = 1 ∧
      val t (w664217 p K (Pi.single β ((p : ℤ) ^ β.1.2))) * J = Polynomial.aeval (ν β ^ p ^ β.1.2) f

end w357961.w560388.w846893
