module
public import P.M25131
public import P.M08997
public import P.M83406

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace w883580.Field
open w357961 w903466 v767560 w080701
namespace w569962
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L} {k : ℕ}

def w211527 (E : h.w555175 k) (v : Fin k) (a : ℤ) (e : ℕ) : h.W.M.Sub (Fin e) :=
  v747052.Sub.map (w904492.w741098 (E.g v) e) (w904492.w264436 fun i : Fin e => (E.z v).step ((a : ℝ) - (i : ℝ)))

def w868010 (E : h.w555175 k) (s : Fin k → ℕ) (n : ℤ) (e : ℕ) : h.W.M.Sub (Fin e) :=
  ⨅ v, w211527 E v (n * s v) e

open Polynomial in
def w067366 (h : v166225 L) (q : ℕ) {r : ℕ} (G : h.W.M.Sub (Fin r)) : h.W.M.Sub (Fin (r - q)) :=
  v747052.Sub.v663963 (toF (w904492.w165934 (X ^ q : (𝓞 L)[X]) (r - q) r)) G

def w888118 (h : v166225 L) (i : ℕ) {r : ℕ} (G : h.W.M.Sub (Fin r)) : h.W.M.Sub Unit :=
  v747052.Sub.map (toF (w904492.v724479 (𝓞 L) (r - i) 0)) (w067366 h i G)

theorem w593433 (e : ℕ) :
    (toF (w904492.v724479 (𝓞 L) e 0) : Matrix Unit (Fin e) L) = w904492.w781849 ((0 : L), (1 : L)) e := by
  ext u j
  by_cases hj : (j : ℕ) = 0
  · simp [toF, w904492.v724479, w904492.w781849, hj]
  · simp [toF, w904492.v724479, w904492.w781849, hj, zero_pow hj]

end w569962
end w883580.Field
