module
public import P.M62837
public import P.M20845

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace w920300.v493898.w704916

open w357961 w883580 w883580.Field w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L) {k : ℕ}

def w779527 (k b : ℕ) : ℕ := 2 * k * b

def w282760 {h : v166225 L} (E : h.w555175 k) (v : Fin k) : (𝓞 L)[X] := w904492.w881701 (E.w858857 v) 0

def w609557 {h : v166225 L} (E : h.w555175 k) (v : Fin k) : (𝓞 L)[X] := w904492.w881701 (E.w858857 v) 1

def w304344 {h : v166225 L} (E : h.w555175 k) : (𝓞 L)[X] := ∏ v, w282760 E v

def w009707 (F : (𝓞 L)[X]) (d : ℕ) (p : L × L) : L :=
  ∑ i ∈ Finset.range (d + 1), ((F.coeff i : 𝓞 L) : L) * p.1 ^ i * p.2 ^ (d - i)

def w206966 {h : v166225 L} (E : h.w555175 k) (z : Fin k → h.W.M.F) (v : Fin k) (a : ℤ) (e : ℕ) : h.W.M.Sub (Fin e) :=
  v747052.Sub.map (w904492.w741098 (E.g v) e) (w904492.w264436 fun i : Fin e => (z v).step ((a : ℝ) - (i : ℝ)))

def v515891 (z : Fin k → h.W.M.F) (b : ℕ) : h.W.M.Sub (Fin k × Fin (2 * b)) :=
  w904492.w264436 fun p : Fin k × Fin (2 * b) => (z p.1).step ((b : ℝ) - (p.2 : ℝ))

def v042171 {h : v166225 L} (E : h.w555175 k) (b : ℕ) : Matrix (Fin k × Fin (2 * b)) (Fin (w779527 k b)) (𝓞 L) :=
  fun p j => (w904492.w881701 (E.w858857 p.1)⁻¹ 0 ^ (j : ℕ) * w904492.w881701 (E.w858857 p.1)⁻¹ 1 ^ (w779527 k b - 1 - j)).coeff p.2

def v024928 {h : v166225 L} (E : h.w555175 k) (b : ℕ) : Matrix (Fin (w779527 k b)) (Fin k × Fin (2 * b)) (𝓞 L) :=
  fun r p => (w282760 E p.1 ^ (p.2 : ℕ) * w609557 E p.1 ^ (2 * b - 1 - p.2) *
    ∏ v' ∈ Finset.univ.erase p.1, w282760 E v' ^ (2 * b)).coeff r

def w128421 {h : v166225 L} (E : h.w555175 k) (b : ℕ) : Matrix (Fin (w779527 k b)) (Fin (w779527 k b)) (𝓞 L) :=
  fun r m => (w304344 E ^ ((w779527 k b - 1 - m) / k) * X ^ (m : ℕ)).coeff r

def w868153 (E : h.w555175 k) (z : Fin k → h.W.M.F) (b : ℕ) : h.W.M.Sub (Fin (w779527 k b)) :=
  v747052.Sub.v663963 (toF (v042171 E b)) (v515891 h z b)

def w528054 (E : h.w555175 k) (z : Fin k → h.W.M.F) (b : ℕ) : h.W.M.Sub (Fin (w779527 k b)) :=
  v747052.Sub.v663963 (toF (w128421 E b)) (w868153 h E z b)

def v231836 (E : h.w555175 k) (z : Fin k → h.W.M.F) (b : ℕ) : ℝ :=
  h.w445346 (w528054 h E z b) - h.w445346 (v515891 h z b)

def w278077 (z : Fin k → h.W.M.F) (b : ℕ) : Fin k → h.W.M.F := fun v => (z v).v311397 (b : ℝ≥0)

end w920300.v493898.w704916
