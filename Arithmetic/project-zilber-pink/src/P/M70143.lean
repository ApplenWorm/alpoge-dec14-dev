module
public import P.M52419
public import P.M13152
public import P.M34194
public import P.M54655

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

theorem w101022 {c : ℝ}
    (hG : ∀ {r q : ℕ}, q ≤ r → ∀ {G : h.W.M.Sub (Fin r)}, h.W.v968609 G →
      h.w445346 G - c * ((r : ℝ) * (1 + (Nat.clog 2 r : ℝ)) * Real.log 2) ≤
        ∑ i ∈ Finset.range q, h.w445346 (w888118 h i G) + h.w445346 (w067366 h q G))
    (E : h.w555175 k) (h₀ : E.w932892 (0, 1)) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit} (hW : h.w081161 E s W)
    {N : ℕ} (hN : ∀ v, w904492.w327685 (E.z v) (N * s v)) (t : ℕ) :
    h.w445346 (w868010 E s ((N : ℤ) - t) (3 * ∑ v, s v + 1)) -
        c * (((3 * ∑ v, s v + 1 : ℕ) : ℝ) * (1 + (Nat.clog 2 (3 * ∑ v, s v + 1) : ℝ)) * Real.log 2) ≤
      ∑ i ∈ Finset.range (∑ v, s v),
          h.w445346 ((E.v892529 (0, 1)).step ((((N : ℤ) - t - 3) * (∑ v, s v : ℕ) + i : ℤ) : ℝ)) +
        h.w445346 (w868010 E s ((N : ℤ) - t) (2 * ∑ v, s v + 1)) := by
  set sg := ∑ v, s v with hsg
  have key := hG (r := 3 * sg + 1) (q := sg) (by omega) (w683103 E s ((N : ℤ) - t) (3 * sg + 1))
  have htail := w099942 E h₀ s ((N : ℤ) - t) (e := 3 * sg + 1) (i := sg) (by omega)
  have h3 : 3 * sg + 1 - sg = 2 * sg + 1 := by omega
  have w795580 : h.w445346 (w067366 h sg (w868010 E s ((N : ℤ) - t) (3 * sg + 1))) =
      h.w445346 (w868010 E s ((N : ℤ) - t) (2 * sg + 1)) := by
    rw [htail, h3]
  have hgr : ∀ i ∈ Finset.range sg, h.w445346 (w888118 h i (w868010 E s ((N : ℤ) - t) (3 * sg + 1))) =
      h.w445346 ((E.v892529 (0, 1)).step ((((N : ℤ) - t - 3) * (sg : ℕ) + i : ℤ) : ℝ)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hte := w099942 E h₀ s ((N : ℤ) - t) (e := 3 * sg + 1) (i := i) (by omega)
    have w000881 := w536866 E h₀ hW hN t (e := 3 * sg + 1 - i) (by omega)
    simp only [w888118, hte, w593433, w000881]
    congr 3
    simp only [← hsg]
    push_cast [Nat.cast_sub (show i ≤ 3 * sg + 1 by omega)]
    ring
  rw [w795580, Finset.sum_congr rfl hgr] at key
  exact key

end w569962
end w883580.Field
