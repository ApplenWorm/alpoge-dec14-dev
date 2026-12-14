module
public import P.M68925
public import P.M14444
public import P.M25666

@[expose] public section

open w387988 w351061 UpperHalfPlane Matrix Real NumberField IsDedekindDomain Module Filter Topology
open scoped MatrixGroups Classical

namespace w461327
noncomputable section

abbrev w935529 := Matrix (Fin 2) (Fin 2) ℤ
abbrev v040221 (N : ℕ) (X : w935529) : w892617 N := X.map ((↑) : ℤ → ZMod N)
abbrev Sub (p : ℕ) := Submodule (ZMod p) (w892617 p)

section w253417
variable {p : ℕ} [Fact p.Prime]

def w280460 (U : Sub p) (X : w892617 p) : Prop := ∀ Y ∈ U, w624301 X Y = 0
def v481252 (g h : w892617 p) (U : Sub p) : Sub p := U.map (LinearMap.mulLeftRight (ZMod p) (g, h))
def w263970 (i : ℕ) (U : Sub p) : Prop := finrank (ZMod p) U = i ∧
  (i = 3 ∧ (∀ X, w280460 U X → X.det = 0) ∨ i = 2 ∧ ∃ X ∈ U, X.det ≠ 0)
def wt (i y : ℕ) (U : Sub p) (X : w892617 p) (m : ℝ) : ℝ :=
  (if X ∈ U then exp (-2 * π * m / √y) else 0) +
    if w280460 U X then y / p ^ (4 - i) * exp (-2 * π * m * √y / p ^ 2) else 0

structure w459807 (i y N m₀ : ℕ) (c : Sub p → ℤ → w892617 p → ℤ) (F : Sub p → w892617 p → ℍ → ℂ) (U : Sub p) : Prop where
  expansion : ∀ X, w935909 p m₀ (F U X) fun k => (c U ((k : ℤ) - m₀) X : ℂ)
  inversion : ∀ X τ, F U X (ModularGroup.S • τ) = ((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (w624301 X Y) * F U Y τ
  dvd : ∀ m X, (2 * p : ℤ) ∣ c U m X
  low : ∀ m X, m < -(m₀ : ℤ) → c U m X = 0
  off : ∀ (m : ℤ) X, (m : ZMod p) ≠ -X.det → c U m X = 0
  const : ∀ X, X.det = 0 → X ≠ 0 → c U 0 X = N * wt i y U X 0
  polar : ∀ (m : ℕ) X, 0 < m → m ≤ m₀ → (m : ZMod p) = X.det →
    N * wt i y U X m / 2 ≤ c U (-(m : ℤ)) X ∧ c U (-(m : ℤ)) X ≤ 2 * N * wt i y U X m
  move : ∀ g h : w892617 p, g.det * h.det = 1 → ∀ m X, c (v481252 g h U) m (g * X * h) = c U m X
  adj : ∀ U' : Sub p, (∀ X, X.adjugate ∈ U' ↔ X ∈ U) → ∀ m X, c U' m X.adjugate = c U m X

def v121985 (f : ℍ → ℂ) (τ : ℍ) : ℕ∞ := analyticOrderAt (fun z => f (ofComplex z)) τ
def v490912 (i y : ℕ) (U : Sub p) (τ₁ τ₂ : ℍ) : ℝ := ∑' X : {X // w891620 X τ₁ τ₂}, wt i y U (v040221 p X.1) X.1.det
def w322395 (y : ℕ) (U : Sub p) (X : w935529) : Prop := v040221 p X ≠ 0 ∧ v040221 p X ∈ U ∧ X.det ^ 2 ≤ y
def lo (y : ℕ) (U : Sub p) (τ₁ τ₂ : ℍ) : ℕ := {X | w891620 X τ₁ τ₂ ∧ w322395 y U X}.ncard

structure Core (i N A r : ℕ) (b : Fin r → ℍ → ℂ) (β : Fin r → ℕ → w012249 p) (n : ℕ)
    (m : Sub p → Fin r → Fin r → w012249 p) (R : Sub p → ℍ → ℍ → ℂ) : Prop where
  pos : 0 < N ∧ 0 < n
  pole : A ≤ 10 ^ 8 * p * N
  expansion : ∀ k, w935909 p A (b k) fun e => β k e
  w201653 : ∀ (g : SL(2, ℤ)) k, ∃ k', ∀ τ, b k (g • τ) = b k' τ
  level : ∀ (g : SL(2, ℤ)) k, v040221 p g.1 = 1 → ∀ τ, b k (g • τ) = b k τ
  tensor : ∀ U τ₁ τ₂, w263970 i U → n * R U τ₁ τ₂ = ∑ k, ∑ k', m U k k' * b k τ₁ * b k' τ₂
  twist : ∀ σ : w012249 p ≃+* w012249 p, ∃ u : Equiv.Perm (Fin r),
    (∀ k e, σ (β k e) = β (u k) e) ∧ ∀ U, w263970 i U → ∃ U', w263970 i U' ∧ ∀ τ₁ τ₂,
      n * R U' τ₁ τ₂ = ∑ k, ∑ k', (σ (m U k k') : ℂ) * b (u k) τ₁ * b (u k') τ₂
  w635701 : ∀ U (g h : SL(2, ℤ)) τ₁ τ₂, w263970 i U →
    R (v481252 (v040221 p g.1) (v040221 p h.1) U) τ₁ (g • τ₂) = R U (h • τ₁) τ₂
  integral : ∀ U, w263970 i U → ∀ e e', (n : w012249 p) ∣ ∑ k, ∑ k', m U k k' * β k e * β k' e'

structure Lift (i y N A r : ℕ) (b : Fin r → ℍ → ℂ) (β : Fin r → ℕ → w012249 p) (n : ℕ)
    (m : Sub p → Fin r → Fin r → w012249 p) (R : Sub p → ℍ → ℍ → ℂ) : Prop
    extends Core i N A r b β n m R where
  order : ∀ U τ₁ τ₂, w263970 i U → ∃ μ : ℕ, v121985 (R U τ₁) τ₂ = μ ∧ N * lo y U τ₁ τ₂ ≤ 100 * μ ∧
    μ ≤ 100 * N * v490912 i y U τ₁ τ₂
  size : ∀ U τ₁ τ₂, w263970 i U → log ‖R U τ₁ τ₂‖ ≤ 10 ^ 30 * N * (log⁺ ‖w949631 τ₁‖ + log⁺ ‖w949631 τ₂‖ + log p ^ 3)
end w253417

def w914032 : Prop := ∀ (p : ℕ) [Fact p.Prime] (i y : ℕ), 37 ≤ p → 1 ≤ y → y ≤ p ^ (4 - i) →
  ∃ N m₀ c F, 0 < N ∧ p ^ 2 ≤ m₀ ∧ ∀ U : Sub p, w263970 i U → w459807 i y N m₀ c F U
def w860681 : Prop := ∀ (p : ℕ) [Fact p.Prime] (i y : ℕ), 37 ≤ p → 1 ≤ y → y ≤ p ^ (4 - i) →
  ∃ N A r b β n m R, Lift (p := p) i y N A r b β n m R

structure w196953 where
  τ : ℍ
  u : ℂ
  w739387 : u ^ 6 = w062041 τ

def w196953.c₄ (P : w196953) : ℂ := w235363 P.τ / P.u ^ 2
def w196953.c₆ (P : w196953) : ℂ := w325411 P.τ / P.u ^ 3
def w196953.x (P : w196953) (N : ℕ) (a : Fin 2 → ZMod N) : ℂ := w102959 N a P.τ / P.u
def w192991 (τ : ℍ) : Prop := ∀ X, w891620 X τ τ → ∃ k : ℤ, X = k • 1
def v785893 (X : w935529) : Prop := ∀ (k : ℤ) (Y : w935529), X = k • Y → IsUnit k
def v667774 (σ : ℂ ≃+* ℂ) (P P' : w196953) (N : ℕ) (M : w892617 N) : Prop :=
  σ P.c₄ = P'.c₄ ∧ σ P.c₆ = P'.c₆ ∧ IsUnit M.det ∧ ∀ a, a ≠ 0 → σ (P.x N a) = P'.x N (M *ᵥ a)
def w623087 (O : ValuationSubring ℂ) (N : ℕ) (P P' : w196953) : Prop :=
  P.c₄ - P'.c₄ ∈ O.nonunits ∧ P.c₆ - P'.c₆ ∈ O.nonunits ∧ ∀ a, a ≠ 0 → P.x N a - P'.x N a ∈ O.nonunits

def v405171 : Prop := ∀ (O : ValuationSubring ℂ) (N : ℕ) (P : w196953), 1 < N → (6 * N : ℂ)⁻¹ ∈ O → P.c₄ ∈ O →
  ∀ a, a ≠ 0 → P.x N a ∈ O ∧ ∀ a', a' ≠ 0 → P.x N a - P.x N a' ∈ O.nonunits → a = a' ∨ a = -a'
def Loc : Prop := ∀ (O : ValuationSubring ℂ) (p A : ℕ) [Fact p.Prime] (f : ℍ → ℂ), 37 ≤ p → (6 * p : ℂ)⁻¹ ∈ O →
  (∀ g : SL(2, ℤ), (v040221 p g.1 = 1 → ∀ τ, f (g • τ) = f τ) ∧
    ∃ β, (∀ e, β e ∈ O) ∧ w935909 p A (fun τ => f (g • τ)) β) →
  ∀ (P : w196953) (s : Finset w196953) (m : w196953 → ℕ) (δ : w196953 → ℂ) (μ : ℕ) (ρ : ℂ), P.c₄ ∈ O → P ∉ s →
  (∀ Q ∈ insert P s, w192991 Q.τ) → Set.InjOn (fun Q : w196953 => (Q.c₄, Q.c₆)) (insert P s : Finset w196953) →
  (∀ Q ∈ s, w623087 O p Q P ∧ m Q ≤ v121985 f Q.τ ∧ δ Q ≠ 0 ∧ (Q.c₄ - P.c₄) / δ Q ∈ O ∧ (Q.c₆ - P.c₆) / δ Q ∈ O) →
  Tendsto (fun τ => f τ / (w949631 τ - w949631 P.τ) ^ μ) (𝓝[≠] P.τ) (𝓝 ρ) →
  ρ * (w949631 P.τ * (w949631 P.τ - 1728)) ^ μ / ∏ Q ∈ s, δ Q ^ m Q ∈ O

section Field
variable {L : Type} [Field L] [NumberField L]
def w784294 (w : HeightOneSpectrum (𝓞 L)) : ℤ := w698702 w (ringChar (𝓞 L ⧸ w.asIdeal) : L)
def v588094 (b : HeightOneSpectrum (𝓞 L) → ℝ) : ℝ := (∑ᶠ w, b w * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L
def w455305 (p : ℕ) (j : L) : ℝ := v588094 fun w => if w698702 w j < 0 ∧ w698702 w (6 * p : L) = 0 then w784294 w else 0
def w827422 (w : HeightOneSpectrum (𝓞 L)) (σ : L ≃ₐ[ℚ] L) : Prop :=
  ∀ x : L, w.valuation L x ≤ 1 → w.valuation L (σ x - x) < 1
variable (L) in
def w909225 : ℝ := log |(discr L : ℝ)| / finrank ℚ L
def w217070 (ι : L →+* ℂ) (w : HeightOneSpectrum (𝓞 L)) (k : ℕ) (z z' : ℂ) : Prop :=
  ∃ a, ι a = z - z' ∧ w.valuation L a ≤ WithZero.exp (-k : ℤ)
end Field

def w950587 : Prop := ∀ (p : ℕ) [Fact p.Prime] (i y : ℕ) (U : Sub p), 37 ≤ p → 1 ≤ y → y ≤ p ^ (4 - i) → w263970 i U →
  ∀ (L : Type) [Field L] [NumberField L] (ι : L →+* ℂ) (τ : ℍ) (P : w196953) (j j' : L), ι j = w949631 τ → ι j' = w949631 P.τ →
  w192991 τ → w192991 P.τ → ∀ (s : HeightOneSpectrum (𝓞 L) → Finset w196953) (k : HeightOneSpectrum (𝓞 L) → w196953 → ℕ),
  (∀ w, P ∉ s w ∧ Set.InjOn (fun Q : w196953 => (Q.c₄, Q.c₆)) (insert P (s w) : Finset w196953) ∧ ∀ Q ∈ s w,
    w698702 w (6 * p : L) = 0 ∧ 0 ≤ w698702 w j ∧ 0 ≤ w698702 w j' ∧ 1 ≤ k w Q ∧ w217070 ι w (k w Q) Q.c₄ P.c₄ ∧
      w217070 ι w (k w Q) Q.c₆ P.c₆ ∧ ∀ a, a ≠ 0 → w217070 ι w 1 (Q.x p a) (P.x p a)) →
  v588094 (fun w => ∑ Q ∈ s w, lo y U τ Q.τ * k w Q) ≤
    10 ^ 40 * (1 + v490912 i y U τ P.τ) * (ht j + ht j' + log p ^ 3 + w455305 p j + w455305 p j')

def v089376 : Prop := ∀ (σ : ℂ ≃+* ℂ) (P : w196953), (∃ P' : w196953, σ P.c₄ = P'.c₄ ∧ σ P.c₆ = P'.c₆) ∧
  ∀ P' : w196953, w192991 P.τ → σ P.c₄ = P'.c₄ → σ P.c₆ = P'.c₆ → w192991 P'.τ ∧ ∀ (N : ℕ) [NeZero N], 1 < N →
    ∃ M, v667774 σ P P' N M ∧ σ (w996617 N) = w996617 N ^ M.det.val
def w378099 : Prop := ∀ (σ : ℂ ≃+* ℂ) (P Q P' Q' : w196953) (X : w935529), w192991 P.τ → w891620 X P.τ Q.τ →
  σ (w949631 P.τ) = w949631 P'.τ → σ (w949631 Q.τ) = w949631 Q'.τ → ∃ X', w891620 X' P'.τ Q'.τ ∧ X'.det = X.det ∧
    (v785893 X → v785893 X') ∧ ∀ N M M', 1 < N → v667774 σ P P' N M → v667774 σ Q Q' N M' →
      v040221 N X' * M = M' * v040221 N X ∨ v040221 N X' * M = -(M' * v040221 N X)

def Ext : Prop := ∀ (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ),
  (∀ ι' : K →+* ℂ, ∃ σ : ℂ ≃+* ℂ, ∀ x, σ (ι x) = ι' x) ∧
    ∀ z, (∀ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι x) → σ z = z) → z ∈ ι.range

def w847327 {p : ℕ} (σ : ℂ ≃+* ℂ) (τ : ℍ) (φ : w892617 p) : Prop :=
  ∃ (P P' : w196953) (M : w892617 p) (c : ZMod p), P.τ = τ ∧ P'.τ = τ ∧ v667774 σ P P' p M ∧ M * φ = c • (φ * M)
structure w386868 {p : ℕ} {K : Type} [Field K] (ι : K →+* ℂ) (τ : ℍ) (φ : w892617 p) : Prop where
  cm : w192991 τ
  ne : φ ≠ 0
  tr : φ.trace = 0
  fix : ∀ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι x) → w847327 σ τ φ
def v201174 (p : ℕ) (X : w935529) : ℕ := ordCompl[p] X.det.natAbs
def w106374 (p : ℕ) (τ : ℍ) : Prop := ∀ (t : Fin 3 → ℍ) (X Y Z : w935529), (∀ k, ∃ σ : ℂ ≃+* ℂ, σ (w949631 τ) = w949631 (t k)) →
  v785893 X → v785893 Y → v785893 Z → w891620 X (t 0) (t 1) → w891620 Y (t 1) (t 2) → w891620 Z (t 0) (t 2) →
  Squarefree (v201174 p X) ∧ v201174 p Z * (v201174 p X).gcd (v201174 p Y) ^ 2 = v201174 p X * v201174 p Y

def w615998 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ) τ (φ : w892617 p),
  37 ≤ p → w386868 ι τ φ → ∃ (τ' : ℍ) (φ' : w892617 p), w386868 ι τ' φ' ∧ φ'.det = φ.det ∧ w106374 p τ'
def w195567 : Prop := ∀ s : Finset ℕ, (∀ a ∈ s, Squarefree a ∧ ∀ b ∈ s, a * b / a.gcd b ^ 2 ∈ s) →
  ∑ a ∈ s, (a : ℝ) ^ (-1 / 4 : ℝ) ≤ exp (2 * (1 + log s.card) ^ (3 / 4 : ℝ))
def Dual : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ) τ (φ : w892617 p),
  37 ≤ p → w386868 ι τ φ → φ.det = 0 → w106374 p τ → ∃ (τ' : ℍ) (φ' : w892617 p) (X : w935529), w386868 ι τ' φ' ∧ φ'.det = 0 ∧
    w106374 p τ' ∧ w891620 X τ τ' ∧ X.det = p

def v124966 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field K] [NumberField K] [Algebra K L]
  (b : HeightOneSpectrum (𝓞 L) → ℝ), b.support.Finite →
  (∀ w, w784294 w * (1 + Nat.log (ringChar (𝓞 L ⧸ w.asIdeal)) (finrank ℚ K)) ≤ b w ∨ ∃ t : L, w.valuation L t ≤ 1 ∧
    (∀ σ, w827422 w σ → σ t = t → ∀ x : K, σ (algebraMap K L x) = algebraMap K L x) ∧
    ∑ᶠ t' ∈ {t' | ∃ σ, w827422 w σ ∧ σ t = t'}, (w698702 w (t' - t) : ℝ) ≤ b w) → w909225 K ≤ v588094 b
def w069822 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field K] [NumberField K] [Algebra K L],
  {w : HeightOneSpectrum (𝓞 L) | ∃ σ, w827422 w σ ∧ σ ≠ 1}.Finite ∧
  v588094 (fun w : HeightOneSpectrum (𝓞 L) => if ∃ σ, w827422 w σ ∧ ∃ x : K, σ (algebraMap K L x) ≠ algebraMap K L x
    then w784294 w else 0) ≤ 2 * w909225 K
def w952240 : Prop := ∀ (L : Type) [Field L] [NumberField L], (∀ w : HeightOneSpectrum (𝓞 L), 1 ≤ w784294 w ∧ w784294 w ≤ finrank ℚ L) ∧
  (∀ l : ℕ, l.Prime → v588094 (fun w : HeightOneSpectrum (𝓞 L) => if w698702 w (l : L) = 0 then 0 else w784294 w) = log l) ∧
  (∀ (K : Type) [Field K] [NumberField K] (f : K →+* L) (p : ℕ) (j : K), w455305 p (f j) = w455305 p j) ∧
  ∀ (ι : L →+* ℂ) (w : HeightOneSpectrum (𝓞 L)), ∃ O : ValuationSubring ℂ, ∀ x,
    (ι x ∈ O ↔ w.valuation L x ≤ 1) ∧ (ι x ∈ O.nonunits ↔ w.valuation L x < 1)
def w389865 : Prop := ∀ l : ℕ, l.Prime → ∃ Ψ : MvPolynomial (Fin 2) ℤ, (∀ k, Ψ.degreeOf k ≤ l) ∧ Ψ.totalDegree < 2 * l ∧
  ∀ (τ : ℍ) (z : ℂ), ∏ B, (z - w949631 (w932128 l B τ)) =
    (z - w949631 τ ^ l) * (z ^ l - w949631 τ) + l * MvPolynomial.aeval ![w949631 τ, z] Ψ
def w875754 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ) τ (j : K), 37 ≤ p →
  ι j = w949631 τ → (∀ φ : w892617 p, w386868 ι τ φ → φ.det ≠ 0 → p * w455305 p j ≤ finrank ℚ K * ht j) ∧
    ∀ τ' (j' : K) (X : w935529), ι j' = w949631 τ' → w891620 X τ τ' → X.det = p → p * w455305 p j ≤ finrank ℚ K * (ht j + ht j')

def w794211 {p : ℕ} (φ : w892617 p) : ℝ := (p : ℝ) ^ (if φ.det = 0 then 1 / 4 else 1 / 2 : ℝ)
def w893410 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ) (P : w196953) (φ : w892617 p)
  (j : K), 37 ≤ p → ι j = w949631 P.τ → w386868 ι P.τ φ → w106374 p P.τ → finrank ℚ K ≤ p →
  (∀ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι x) ↔ w847327 σ P.τ φ ∧ σ P.c₄ = P.c₄ ∧ σ P.c₆ = P.c₆) →
  w909225 K ≤ 10 ^ 50 * (finrank ℚ K / w794211 φ + exp (2 * (1 + log p) ^ (3 / 4 : ℝ)) / p ^ (1 / 80 : ℝ)) *
    (ht j + log p ^ 3 + w455305 p j) + 10 * log p * (1 + w455305 p j)
def v879065 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ) τ (φ : w892617 p)
  (j : K), 37 ≤ p → ι j = w949631 τ → w386868 ι τ φ → w106374 p τ →
  w794211 φ ^ 2 ≤ 10 ^ 50 * (finrank ℚ K + w794211 φ * √(finrank ℚ K)) * (ht j + log p ^ 3 + w455305 p j) + 100 * w909225 K
def w748991 : Prop := ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic] (p : ℕ)
  [Fact p.Prime], 37 ≤ p → w908563.w192991 W → (w908563.w524132 W p → ¬(p : ℤ) ∣ discr F → w908563.v359527 W p) ∧
  (¬w908563.w524132 W p ∨ w908563.v131027 W p → ∃ (K : Type) (_ : Field K) (_ : NumberField K) (ι : K →+* ℂ) (τ : ℍ) (φ : w892617 p),
    finrank ℚ K ≤ 60 * finrank ℚ F ∧ w386868 ι τ φ ∧ (φ.det = 0 → w908563.v362696 W p ∧ ¬w908563.v131027 W p))
def v850939 : Prop := w952240 → Ext → v089376 → w748991 → w615998 → Dual → w875754 → w893410 → v879065 → w908563.v352836

end
end w461327
