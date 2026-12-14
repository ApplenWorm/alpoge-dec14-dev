import P.M98742
import P.M51342
import P.M38850

noncomputable section

namespace w439130.w893729.v024315.w386538

open Module w902588 IntermediateField v084879
open scoped NNReal Classical Matrix

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ}

def v657442 {W : Type} [AddCommGroup W] [Module F W] (V : ValuationSubring F) (a : F) (S : Set W) : Submodule V W :=
  .span V ((a • ·) '' S)

structure Loc (V : ValuationSubring F) (N : ℕ) (κ : Fin ρ → Ω) (E G G' : Set (w467740 F ρ)) (Λ : Set (F × F))
    (p l : w467740 F ρ) (u ξ z m : F) : Prop where
  w596062 : ξ ∈ V
  w476996 : z ^ N * ξ ^ 2 ∈ V
  mm : m ^ N / ξ ∈ V
  one : l.2 = 1
  sec : ∀ g ∈ G, g - g.2 • l ∈ v657442 V (u * ξ) (insert (z • p) E)
  log : ∀ g ∈ G, w687699 κ g ∈ v657442 V (u * ξ) Λ
  w503663 : w687699 κ p ∈ v657442 V m Λ
  sub : ∀ v ∈ G', v ∈ v657442 V u {p} ⊔ v657442 V (u * ξ) E
  gen : u • p ∈ Submodule.span V G' ⊔ v657442 V (u * ξ) E

section w767388

variable (t : Ω) (E : Ext Ω F ρ r) (n N : ℕ) (b : Valuation Ω ℝ≥0) (d d' : Finset (w702225 Ω F ρ))

def w734887 : Set (F × F) := {ω | ∃ i ∈ d, ω = v231836 E.a E.X.D i.φ}

def w514595 (V : ValuationSubring F) : Prop := ∃ (u ξ z m : F) (p : Fin ρ → Ω) (l : w467740 F ρ), u ≠ 0 ∧ ξ ≠ 0 ∧
  V.valuation u = w592866 d V ∧ v458770 d V ^ 3 * w731930 t E V = V.valuation (ξ * u) ^ 3 * E.l.sup V.valuation ∧ p ∈ v142819 b d ∧
  (∃ c : Ω, ∃ p₀ ∈ w410163 d, p = c • p₀) ∧ Loc V N E.κ (up F '' v142819 b d) (w648733 d) (w648733 d')
    (w734887 E d) (up F p) l u ξ z m

def w813601 : Prop := ∀ V : ValuationSubring F, (∀ a, algebraMap Ω F a ∈ V) → ∀ i ∈ d, ∀ e : Fin ρ → Ω,
  i.s • up F e ∈ w502884 (w648733 d') V

variable (L) in
structure w042895 : Prop where
  adm : w668408 E n d
  fill : w813601 d d ∧ w813601 d d'
  w253013 : ∀ V, w165908 b V → w514595 t E N b d d' V
  w422886 : ∃ c : L, ∀ v ∈ v142819 b d, b (E.κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1

variable (L) in
def w767388 (y : ℝ) : Prop :=
  w042895 L t E n N b d d' ∧ ∃ z μ 𝒱, w711897 E b d z y ∧ v028199 t E n b d μ 𝒱 (N ^ 2 * z)

def w720548 (i : w702225 Ω F ρ) : Prop := ∀ V : ValuationSubring F, w165908 b V → i.g ∈ w502884 (w648733 d) V

end w767388

section Model

variable {S : w753444 L} (X : Frame Ω F) (b : Valuation Ω ℝ≥0) (M : w289150 Ω F S) (P : Finset S.w931005)

def w353121 (ω : Ω) (ξ : Fin r → F →ₗ[Ω] Ω) : ℝ := (2 * w236986 Ω F - 2) * drop (v386819 b (w036506 X b M P ω))
  (v386819 b (w036506 X b M P ω) ⊔ fun η => Finset.univ.sup fun a => b (ξ a η)) (X.R 2 0) +
    3 * ∑ β ∈ P, w553964 (b ω) ^ 2 / M.v725453 β

structure v494048 (ω : Ω) (N : ℕ) (k : S.w931005 → ℕ) : Prop where
  w224517 : ∀ β, k (S.w224517 β) = k β
  one : ∀ β, 1 ≤ k β ∧ k β ≤ N
  pow : ∀ β ∈ P, ω ≠ 0 ∧ b ω ^ N = M.v (S.w224517 β).1 (M.par β) ^ k β

structure w644832 (ω : Ω) (io : S.w931005 → Fin ρ) (la : Fin ρ → Ω) : Prop where
  node : ∀ β ∈ P, la (io β) • (M.par β * M.par (S.w224517 β)) = algebraMap Ω F ω
  one : ∀ j, (∀ β ∈ P, io β ≠ j) → la j = 1
  size : ∀ j, 1 ≤ b (la j)

def w588642 (β : S.w931005) (V : ValuationSubring F) : Prop := (∀ a ∈ M.v129527 β, a ∈ V) ∧ w351761 M P (S.w224517 β) / w351761 M P β ∈ V

def v132842 (io : S.w931005 → Fin ρ) (la : Fin ρ → Ω) (β : S.w931005) : Fin ρ → Ω :=
  if β ∈ P ∨ S.w224517 β ∈ P then Pi.single (io β) (la (io β)) else 0

variable (F) in
def v602622 (la : Fin ρ → Ω) : Set (w467740 F ρ) := .range fun j => up F (Pi.single j (la j))

structure w052289 (τ : Ω) (lam : S.w931005 → Fin ρ → F) (G : S.w931005 → F) (k : S.w931005 → ℕ) (io : S.w931005 → Fin ρ) (la : Fin ρ → Ω)
    (d d' : Finset (w702225 Ω F ρ)) : Prop where
  w739279 : (∀ i ∈ d, i.c = 1) ∧ (w410163 d : Set (Fin ρ → Ω)) = insert 0 (.range fun j => Pi.single j (la j))
  w570199 : ∃ d₀, w997197 X M P τ lam G d₀ ∧ (∀ V, w592866 d V = w592866 d₀ V) ∧ ∀ i ∈ d₀, ∃ i' ∈ d, i'.φ = i.φ
  top : ∀ β V, w588642 M P β V → v458770 d V = V.valuation (G β * w351761 M P β ^ k β / M.gen X β)
  sec : ∀ β V, w588642 M P β V → ∀ g ∈ w648733 d, g - g.2 • (lam β, 1) ∈
    v657442 V (G β * w351761 M P β ^ k β) (insert ((w351761 M P β ^ 2)⁻¹ • up F (v132842 P io (1 : Fin ρ → Ω) β)) (v602622 F la))
  fill : ∀ β V, w588642 M P β V → v657442 V (G β * w351761 M P β ^ k β) (v602622 F la) ≤ w502884 (w648733 d) V ⊓ w502884 (w648733 d') V
  sub : ∀ β V, w588642 M P β V →
    w502884 (w648733 d') V = v657442 V (G β) {up F (v132842 P io la β)} ⊔ v657442 V (G β * w351761 M P β ^ k β) (v602622 F la)

end Model

section w291194

variable {K : Type} [Field K] [Algebra Ω K]

def w179268 (D : v445937 K) : Prop := ∃ S : Finset K, ∀ V, w657597.v115716 D V = S.sup V.valuation

structure v930451 {t : Ω} (A A' : Derivation ℤ K K) (κ : Fin r → Ω) (ν : w267866 L t → (Fin r → Ω) → ℝ≥0)
    (P : Finset (Fin r → Ω)) (G G' : Finset (w467740 K r)) (Ψ : Finset K) (N : ℕ) (D w859874 w418122 : v445937 K) : Prop where
  w246212 : w092911 ν (⊤ : Submodule Ω (Fin r → Ω))
  w422886 : w258027 ν κ
  pos : 0 < N
  loc : ∀ b V, w165908 b.1 V → ∃ u θ x z m p l, v893965 D V u ∧ v893965 w859874 V θ ∧ v893965 (-w418122) V x ∧ ν b p ≤ 1 ∧
    (∃ c : Ω, ∃ p₀ ∈ P, p = c • p₀) ∧ (G.sup fun g => V.valuation g.2) = V.valuation (u * θ * x ^ N) ∧
      Loc V N κ (up K '' {v | ν b v ≤ 1}) G G' (v231836 A A' '' Ψ) (up K p) l u (x ^ N) z m
  flat : w181039 fun b : w267866 L t => ∀ V, w165908 b.1 V → v893965 w418122 V 1

variable (L Ω) in
def Sub (G G' : Finset (w467740 K r)) (D D' : v445937 K) : Prop := ∀ V, Over L Ω V → ∀ u u', v893965 D V u → v893965 D' V u' →
  ∀ w : w467740 K r, u' • w ∈ w502884 G' V ↔ w.2 = 0 ∧ u • w ∈ w502884 G V

end w291194

end w439130.w893729.v024315.w386538
