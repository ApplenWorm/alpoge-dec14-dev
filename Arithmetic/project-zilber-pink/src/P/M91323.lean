module
public import P.M70976
public import P.M68041
public import P.M13811
public import P.M74815

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w323032
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {ν : Type} [Fintype ν] [DecidableEq ν]

variable {w : w178017 L} {sc : w816080} {g : w566519} {w340002 : ν → ℕ} [∀ γ, NeZero (w340002 γ)]

variable {c₂ cF : ℕ} {w465045 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : v921748 L} {κ : Type} [Fintype κ] [DecidableEq κ]

theorem w908485 (K : w446630 w c₂ cF sc g w465045 σ p κ) {c : ℕ} (hc : c ≤ cF) (hc₂ : 2 ≤ c)
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hK : K.w702867 w340002 a) (hν : (Fintype.card ν : ℝ) ≤ w465045 ^ 4 + 2)
    {X : ∀ γ, w131897 → w778835 w.D (w340002 γ)} (hX : w369767 fun o γ => X γ o) {x y : ν} (hxy : x ≠ y)
    (hQ : (w340002 y : ℝ) * sc.T ^ c ≤ w340002 x) (τ : L ≃ₐ[ℚ] L) {w056814 : ℝ} (w106705 : g.β ≤ w056814) (w568160 : w056814 ≤ g.β * sc.T ^ 2)
    (hint : ∀ m μ, a (y, τ) m μ ≤ a (x, τ) m μ ∧ a (x, τ) (m + 1) μ ≤ a (y, τ) m μ)
    (w328243 : ∀ m μ, (a (x, τ) m μ : ℝ) - a (y, τ) m μ ≠ 0 →
      g.β / sc.T ^ 2 ≤ w056814 * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ∧ w056814 * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ≤ μ)
    (heq : ∀ τ', τ' ≠ τ → a (x, τ') = a (y, τ')) :
    ∃ w696289 : w646399 w sc g c (w130799 x y) Unit (w378841 w w340002 x y) (w778835 w.D (w340002 y)) (w340002 x) (w510497 w340002 x y),
      w750388 x y hxy X a τ w056814 w696289 := by
  exact w426546.w908485 K hc hc₂ hK hν hX hxy hQ τ w106705 w568160 hint w328243 heq

variable {c : ℕ} {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {X : ∀ γ, w131897 → w778835 w.D (w340002 γ)} {x y : ν} {hxy : x ≠ y}
  {τ : L ≃ₐ[ℚ] L} {w056814 : ℝ}
  {w696289 : w646399 w sc g c (w130799 x y) Unit (w378841 w w340002 x y) (w778835 w.D (w340002 y)) (w340002 x) (w510497 w340002 x y)}

theorem w511693 (K : w446630 w c₂ cF sc g w465045 σ p κ) (hK : K.w702867 w340002 a) (hX : w369767 fun o γ => X γ o)
    (w886503 : w750388 x y hxy X a τ w056814 w696289) {o : ℝ} (Λ : w.w889322 sc ν w340002 a o) (X' : w131897 → w778835 w.D (w340002 x)) (hX' : w369767 X') :
    w.w937997 sc w696289.a (fun α => α.elim (w.w623945 1 X') fun γ => w.w623945 1 (w696289.U γ))
      (Λ.v749107 (Function.update X x X')) := by
  exact w122264.w511693 K hK hX w886503 Λ X' hX'

open scoped Classical in
theorem w790380 (K : w446630 w c₂ cF sc g w465045 σ p κ) (hK : K.w702867 w340002 a) (hX : w369767 fun o γ => X γ o)
    (w886503 : w750388 x y hxy X a τ w056814 w696289) {a' : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (ha' : a' = a ∘ Equiv.swap (x, τ) (y, τ)) {o' : ℝ} (Λ' : w.w889322 sc ν w340002 a' o') :
    w.w937997 sc (w696289.a ∘ Equiv.swap (none, τ) (some (.inr ()), τ)) w696289.V (Λ'.v749107 X) := by
  exact w122264.w790380 K hK hX w886503 ha' Λ'

theorem w778820 (w886503 : w750388 x y hxy X a τ w056814 w696289) :
    ∑ τ', w604244 sc.n (w696289.a (none, τ')) = w178017.w085601 sc a x := by
  obtain ⟨-, -, -, -, -, -, -, hA⟩ := w886503
  simp [hA, w585325, w178017.w085601]

theorem w920160 (w886503 : w750388 x y hxy X a τ w056814 w696289) :
    ∑ τ', w604244 sc.n (w696289.a (some (.inr ()), τ')) = w178017.w085601 sc a y := by
  obtain ⟨-, -, -, -, -, -, -, hA⟩ := w886503
  simp [hA, w585325, w178017.w085601]

theorem w411763 (w886503 : w750388 x y hxy X a τ w056814 w696289) :
    ∑ γ : w130799 x y, ∑ τ', w604244 sc.n (w696289.a (some (.inl γ), τ')) =
      ∑ γ ∈ (Finset.univ.erase x).erase y, w178017.w085601 sc a γ := by
  obtain ⟨-, -, -, -, -, -, -, hA⟩ := w886503
  rw [Finset.sum_subtype ((Finset.univ.erase x).erase y) (p := fun γ => γ ≠ x ∧ γ ≠ y)
    (by intro γ; simp [and_comm])]
  · simp [hA, w585325, w178017.w085601]
  · infer_instance

variable {lo hi : ℝ}

theorem w014982 (h : w440013 (g := g) a x y τ lo hi) :
    ∀ m μ, a (y, τ) m μ ≤ a (x, τ) m μ ∧ a (x, τ) (m + 1) μ ≤ a (y, τ) m μ := by
  obtain ⟨A, B, hA, hB, -, -, hM⟩ := h
  intro m μ
  rw [hA, hB]
  simp only [v088177.w321324]
  constructor
  · refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨hφ, hle, -, -⟩ := hM i
    by_cases h1 : m < (B τ).f i
    · rw [if_pos h1, if_pos (lt_of_lt_of_le h1 hle), hφ]
    · rw [if_neg h1]; exact bot_le
  · refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨hφ, -, hle', -⟩ := hM i
    by_cases h1 : m + 1 < (A τ).f i
    · rw [if_pos h1, if_pos (by omega), hφ]
    · rw [if_neg h1]; exact bot_le

theorem w667492 (h : w440013 (g := g) a x y τ lo hi) : ∀ τ', τ' ≠ τ → a (x, τ') = a (y, τ') := by
  obtain ⟨A, B, hA, hB, hBA, -, -⟩ := h
  intro τ' hτ'
  rw [hA, hB, hBA τ' hτ']

theorem w150886 (h : w440013 (g := g) a x y τ lo hi) (hT : 1 ≤ sc.T) (hlo : g.β ≤ lo) (w106705 : g.β ≤ w056814)
    (w568160 : w056814 ≤ lo ∨ w056814 = g.β) :
    ∀ m μ, (a (x, τ) m μ : ℝ) - a (y, τ) m μ ≠ 0 →
      g.β / sc.T ^ 2 ≤ w056814 * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ∧ w056814 * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ≤ μ := by
  exact w946532.w150886 h hT hlo w106705 w568160

theorem w414789 (w886503 : w750388 x y hxy X a τ w056814 w696289) (h : w440013 (g := g) a x y τ lo hi) : w696289.w875043 lo hi := by
  exact w946532.w414789 w886503 h

theorem w696228 (w886503 : w750388 x y hxy X a τ w056814 w696289) (h : w440013 (g := g) a x y τ lo hi)
    (hlo : 0 ≤ lo ∧ 0 ≤ hi) : w696289.D₁ ≤ w696289.w056814 * hi := by
  exact w946532.w696228 w886503 h hlo

end w883580.Field.v690086.w993584.w323032
