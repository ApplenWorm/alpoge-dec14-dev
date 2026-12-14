import P.M10272
import P.M17225

namespace w123946

open CategoryTheory AlgebraicGeometry MvPolynomial w217432 v790910 Topology
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

end

variable {K : Type} [Field K]

structure v973323 (k : w870640) {G ι : Type} [MulAction (v419327 k) G] (x : G → ι → w340002) : Prop where
  nonempty : Nonempty G
  ne : ∀ a, x a ≠ 0
  inj : ∀ a b (c : w340002), x a = c • x b → a = b
  smul : ∀ (g : v419327 k) a, ∃ c : w340002, (fun i => g.1 (x a i)) = c • x (g • a)
  closed : ∀ y : ι → w340002, y ≠ 0 → (∀ p : MvPolynomial ι w340002,
    (∀ a (c : w340002), eval (c • x a) p = 0) → eval y p = 0) → ∃ (a : G) (c : w340002), y = c • x a
  w403806 : ∀ p q : MvPolynomial ι w340002, (∀ a (c : w340002), eval (c • x a) (p * q) = 0) →
    (∀ a (c : w340002), eval (c • x a) p = 0) ∨ ∀ a (c : w340002), eval (c • x a) q = 0

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

structure v261831 (e : w340002 →+* ℂ) (Λ : AddSubgroup E) {ι : Type} [Fintype ι] (f : E → ι → ℂ) :
    Prop where
  diff : Differentiable ℂ f
  ne : ∀ z, f z ≠ 0
  inj : ∀ z w, (∃ c : ℂ, f z = c • f w) ↔ z - w ∈ Λ
  w729444 : ∀ z t (c : ℂ), fderiv ℂ f z t = c • f z → t = 0
  w115587 : ∃ C : Set E, IsCompact C ∧ ∀ z, ∃ w ∈ C, z - w ∈ Λ
  alg : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ (c : ℂ) (y : ι → w340002), f z = c • fun i => e (y i)

def w850312 {Λ : AddSubgroup E} {ι : Type} (f : E → ι → ℂ) (σ : RingAut ℂ)
    (φ : E ⧸ Λ →+ E ⧸ Λ) : Prop :=
  ∀ z w : E, φ z = w → ∃ c : ℂ, (fun i => σ (f z i)) = c • f w

structure w874003 (e : w340002 →+* ℂ) {k : w870640} (A : w589644 k) {ι : Type} (c : v209447 A.X ι)
    (Λ : AddSubgroup E) (f : E → ι → ℂ) (u : E →+ w300491 A (e.comp (algebraMap k w340002))) : Prop where
  surj : Function.Surjective u
  ker : u.ker = Λ
  co : ∀ z, c.w588642 (u z).v207258 (f z)

end w123946
