import P.M09540

noncomputable section

namespace w439130.w034418.w733592

open w902588 v581810
open scoped Classical

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

def v778588 (D : Derivation k F F) {r : ℕ} (e : Fin r → F) : F := (Matrix.of fun i l : Fin r => D^[i] (e l)).det

def wt (n r : ℕ) : ℕ := n * r + r.choose 2

variable (X : Frame k F)

def w929671 (n : ℤ) (y : w877358 k F) (q : F) : Prop := y.v494659 (1 - n * X.K y) q

def w156835 (n : ℕ) : Set (w877358 k F) :=
  {y | ∃ (r : ℕ) (e : Fin r → F), w041631 k e (X.R n 0) ∧ w929671 X (wt n r) y (v778588 X.D e)}

def w715738 (T : Finset (w877358 k F)) : v211053 k F := ∑ y ∈ T, Finsupp.single y 1

def w199536 (S : Set (w877358 k F)) : Set F := {q | q ≠ 0 ∧ ∃ T : Finset (w877358 k F), ↑T ⊆ S ∧ X.R 3 (-w715738 T) = k ∙ q}

def v629579 (S : Set (w877358 k F)) : Set k := {c | ∃ q ∈ w199536 X S, ∃ q' ∈ w199536 X S, ∃ y ∈ S, ∃ y' ∈ S,
  ¬w929671 X 3 y q' ∧ ¬w929671 X 3 y' q ∧ c = y.val (q / q') * y'.val (q' / q)}

variable {k' F' : Type} [Field k'] [Field F'] [Algebra k' F']

structure w502244 (X' : Frame k' F') (i : k →+* k') (j : F →+* F') (π : w877358 k F → w877358 k' F') (u : F') : Prop where
  ne : u ≠ 0
  inj : Function.Injective π
  comm : ∀ a, j (algebraMap k F a) = algebraMap k' F' (i a)
  w107538 : ∀ f, X'.D (j f) = u * j (X.D f)
  on : ∀ P, X'.K (π P) + (π P).v121985 u = X.K P ∧ ∀ f, (π P).v121985 (j f) = P.v121985 f
  off : ∀ P', P' ∉ Set.range π → X'.K P' + P'.v121985 u = 0 ∧ ∀ f, P'.v121985 (j f) = 0
  val : ∀ P f, P.v494659 0 f → (π P).val (j f) = i (P.val f)
  w382262 : ∀ (n : ℤ) E, X'.R n (Finsupp.mapDomain π E) = .span k' ((fun q => u ^ n * j q) '' X.R n E)
  indep : ∀ (r : ℕ) (v : Fin r → F), LinearIndependent k v → LinearIndependent k' (j ∘ v)

end

def w562264 (p : ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']
    (_ : Frame k F) (_ : Frame k' F') (_ : k →+* k'), (w877358 k F → w877358 k' F') → Prop) : Prop :=
  ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [w030724 k F] [Field k'] [Field F'] [Algebra k' F']
    [w030724 k' F'] (X : Frame k F) (X' : Frame k' F') (i : k →+* k') (j : F →+* F') (π : w877358 k F → w877358 k' F')
    (u : F'), w502244 X X' i j π u → p k F k' F' X X' i π

def w925072 (k₀ k F : Type) [Field k₀] [Field k] [Field F] [Algebra k₀ k] [Algebra k F] : Prop :=
  ∃ (F₀ : Type) (_ : Field F₀) (_ : Algebra k₀ F₀) (_ : w030724 k₀ F₀) (j : F₀ →+* F), w856400 (algebraMap k₀ k) j

end w439130.w034418.w733592
