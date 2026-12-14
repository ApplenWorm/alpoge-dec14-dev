module
public import P.M26888
public import P.M91323
public import P.M37104

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace w883580.Field.v690086.w993584

open w357961 w357961.w080701 w903466 w904492 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584.w323032

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure w413662 {w : w178017 L} {c cF : ℕ} {sc : w816080} {g : w566519} {w465045 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : v921748 L} {κ : Type}
    [Fintype κ] [DecidableEq κ] (K : w446630 w c cF sc g w465045 σ p κ) {ν : Type} [Fintype ν] [DecidableEq ν]
    (w340002 : ν → ℕ) [∀ γ, NeZero (w340002 γ)] (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (w257478 : ℝ) (Λ : w.w889322 sc ν w340002 a w257478)
    (X : ∀ γ, w131897 → w778835 w.D (w340002 γ)) (x y : ν) (lo hi : ℝ) (pos : κ → ν) (α₀ : κ) (lo' hi' : ℝ) : Prop where
  w884194 : w257478 ≤ (sc.T ^ 5)⁻¹
  ok : K.w702867 w340002 a
  card : (Fintype.card ν : ℝ) ≤ w465045 ^ 4
  w405995 : w369767 (fun o γ => X γ o)
  w246620 : w225675 (Λ.v749107 X) ^ 2 ≤ w465045 ^ 6
  hxy : x ≠ y
  hσ : σ ≠ 1
  w406919 : g.β ≤ lo
  lo_le : lo ≤ hi
  w518708 : hi ≤ g.β * w465045 ^ 2
  w201451 : K.v886155 (w340002 x)
  w638066 : K.v886155 (w340002 y)
  ratio : (w340002 y : ℝ) * K.Γ ≤ w340002 x
  w585944 : Function.Injective pos
  w923272 : ∀ α, K.v886155 (w340002 (pos α))
  w358937 : pos α₀ = x
  w293381 : y ∉ Set.range pos
  w857858 : ∀ m μ, (w564402 g (K.iA α₀) (w998438 p) m μ : ℝ) ≠ 0 → lo' ≤ μ ∧ μ ≤ hi'

abbrev w178363 {w : w178017 L} {c cF : ℕ} {sc : w816080} {g : w566519} {w465045 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : v921748 L} {κ : Type}
    [Fintype κ] [DecidableEq κ] (K : w446630 w c cF sc g w465045 σ p κ) : κ → ℕ → ℝ → ℝ≥0 :=
  fun α => w564402 g (K.iA α) (w998438 p)

structure w022412 {w : w178017 L} {c cF : ℕ} {sc : w816080} {g : w566519} {w465045 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : v921748 L} {κ : Type}
    [Fintype κ] [DecidableEq κ] {K : w446630 w c cF sc g w465045 σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
    {w340002 : ν → ℕ} [∀ γ, NeZero (w340002 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {w257478 : ℝ} {Λ : w.w889322 sc ν w340002 a w257478}
    {X : ∀ γ, w131897 → w778835 w.D (w340002 γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
    (I : w413662 K w340002 a w257478 Λ X x y lo hi pos α₀ lo' hi') (w788604 : L ≃ₐ[ℚ] L) where
  C : Type
  [w464974 : Fintype C]
  [w849597 : DecidableEq C]
  w888517 : Fintype.card C = w147085 p ^ w852458 p
  D : w196957 w sc g c (w130799 x y) (w378841 w w340002 x y) (w778835 w.D (w340002 y)) (w340002 x) (w510497 w340002 x y) C p
  hD : w750388 x y I.hxy X a w788604 g.β D.w696289
  E : w196957 w sc g c (w130799 x y) (w378841 w w340002 x y) (w778835 w.D (w340002 y)) (w340002 x) (w510497 w340002 x y) C p
  hE : w750388 x y I.hxy X (w178017.w140335 pos σ (w178363 K)) σ lo E.w696289
  w849215 : E.c₀ = D.c₀
  w691220 : E.ul = D.ul
  w910697 : w.w889322 sc ν w340002 (w178017.w140335 pos σ (w178363 K)) (sc.T ^ 5)⁻¹
  w037473 : ∀ X' : ∀ γ, w131897 → w778835 w.D (w340002 γ), w369767 (fun t α => X' (pos α) t) →
    w910697.v749107 X' = K.U.w978769 (fun α => w340002 (pos α)) (K.w858108 fun α => I.ok.2 (pos α)) fun α => X' (pos α)
  w542415 : ∀ γ, γ ∉ Set.range pos → w910697.part γ = 0
  w457508 : w.w889322 sc ν w340002 (w178017.w140335 (Function.update pos α₀ y) σ (w178363 K)) (sc.T ^ 5)⁻¹
  w251760 : ∀ X' : ∀ γ, w131897 → w778835 w.D (w340002 γ), w369767 (fun t α => X' (Function.update pos α₀ y α) t) →
    w457508.v749107 X' = K.U.w978769 (fun α => w340002 (Function.update pos α₀ y α)) (K.w858108 fun α => I.ok.2 _)
      fun α => X' (Function.update pos α₀ y α)
  w573846 : ∀ γ, γ ∉ Set.range (Function.update pos α₀ y) → w457508.part γ = 0

attribute [instance] w022412.w464974 w022412.w849597

namespace w022412

variable {w : w178017 L} {c cF : ℕ} {sc : w816080} {g : w566519} {w465045 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : v921748 L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : w446630 w c cF sc g w465045 σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {w340002 : ν → ℕ} [∀ γ, NeZero (w340002 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {w257478 : ℝ} {Λ : w.w889322 sc ν w340002 a w257478}
  {X : ∀ γ, w131897 → w778835 w.D (w340002 γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : w413662 K w340002 a w257478 Λ X x y lo hi pos α₀ lo' hi'} {w788604 : L ≃ₐ[ℚ] L} (w488775 : w022412 I w788604)

def v756376 (v : w488775.C) : w.W.M.F := Λ.v749107 (Function.update X x (w488775.D.w248530 v))

def v184954 (v : w488775.C) : w.W.M.F := w488775.w910697.v749107 (Function.update X x (w488775.D.w248530 v))

def u' : w.W.M.F := w488775.w457508.v749107 X

end w022412

end w883580.Field.v690086.w993584
