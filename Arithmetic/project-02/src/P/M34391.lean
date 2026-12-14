import P.M86554

noncomputable section

namespace w439130.w893729

open Module w902588 IntermediateField
open scoped NNReal Classical Matrix

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

def w165908 (b : Valuation Ω ℝ≥0) (V : ValuationSubring F) : Prop := ∀ a, b a ≤ 1 → algebraMap Ω F a ∈ V

def w312554 (P : w877358 Ω F) (b : Valuation Ω ℝ≥0) : ValuationSubring F :=
  Classical.epsilon fun V => ∀ f, f ∈ V ↔ P.v494659 0 f ∧ b (P.val f) ≤ 1

section Model

variable {S : w753444 L} (M : w289150 Ω F S) (G : S.w931005 → F)

def w143334 (β : S.w931005) : ValuationSubring F :=
  Classical.epsilon fun V => ∀ f, f ∈ V ↔ M.v β.1 f ≤ 1 ∧ β.2.v494659 0 (M.red β.1 f)

structure w076709 : Prop where
  ne : ∀ β, G β ≠ 0
  w224517 : ∀ β, G (S.w224517 β) / G β ∈ M.v129527 β
  size : ∀ i P P', M.v i (G ⟨i, P⟩) = M.v i (G ⟨i, P'⟩)
  fin : {x : w877358 Ω F | x.v121985 (G (M.sp x)) ≠ 0}.Finite

def w157548 : v211053 Ω F := .v588356 fun x => -x.v121985 (G (M.sp x))

def w203214 (i : S.ι) : v211053 L (S.K i) := .v588356 fun P => -M.v276258 Ω ⟨i, P⟩ (G ⟨i, P⟩)

def w246623 (i : S.ι) : ℤ := (w203214 M G i).v957260

def w422934 (i : S.ι) : ℝ≥0 := ⨆ P, M.v i (G ⟨i, P⟩)

def w901410 (φ : F) : ℝ≥0 := Finset.univ.sup fun i => M.v i φ / w422934 M G i

def w210261 : Set F := {φ | ∀ β, φ / G β ∈ M.v129527 β}

def w885911 (T : Set S.ι) : Prop :=
  S.w355524 T ∧ (∀ i ∈ T, 2 * (w236986 L (S.K i) : ℤ) - 2 < w246623 M G i) ∧ ∀ i ∉ T, S.d i < w246623 M G i

def w077896 (Φ : Finset F) : Prop := ∀ u ∈ Φ, ∀ β, u ∈ M.v129527 β ∨ u⁻¹ ∈ M.v129527 β

end Model

structure v420879 (L F : Type) {Ω : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (t : Ω) where
  S : w267866 L t → w753444 L
  M : ∀ b, w289150 Ω F (S b)

structure w731189 {t : Ω} (𝒜 : v420879 L F t) (X : Frame Ω F) (Φ : Finset F) : Prop where
  model : ∀ b, w690427 b.1 (𝒜.M b)
  w117456 : ∀ b, w077896 (𝒜.M b) Φ
  flat : w181039 fun b => Subsingleton (𝒜.S b).ι ∧ ∀ i, w549286 b.1 ((𝒜.M b).v i) X.x
  type : ∃ Z : Finset (F → L), ∀ b, Subsingleton (𝒜.S b).ι ∨ ∃ R : Set (𝒜.S b).w931005,
    (∀ i, ∃ β ∈ R, β.1 = i) ∧ (∀ β ∈ (𝒜.S b).v259673, β ∈ R) ∧
      ∀ β ∈ R, ∃ ζ ∈ Z, ∀ u ∈ Φ, (𝒜.M b).ev β u = ζ u

end w439130.w893729
