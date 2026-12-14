module
public import P.M62837
public import P.M93467
public import P.M60539
public import P.M19577
public import P.M19127
public import P.M13905

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace w883580.Field
open w357961 w903466 v767560 w080701
namespace w670120
open w569962
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L} {k : ℕ}

theorem w723052 (g : Matrix (Fin 2) (Fin 2) L) (hg : g.det ≠ 0) (e : ℕ) :
    w904492.w741098 g e * w904492.w741098 g⁻¹ e = 1 := by
  rw [← w904492.w582074, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hg), w904492.w593872]

theorem w645887 (E : h.w555175 k) (v : Fin k) : (E.g v).det ≠ 0 := by
  rw [E.cast v, toF, ← RingHom.mapMatrix_apply, ← RingHom.map_det, E.one v, map_one]
  exact one_ne_zero

theorem w159228 (E : h.w555175 k) (v : Fin k) (a : ℤ) (e : ℕ) {U : h.W.M.Sub Unit}
    (hU : ∀ i : Fin e, U ≤ (E.z v).step ((a : ℝ) - (i : ℝ))) : v747052.Sub.pow (Fin e) U ≤ w211527 E v a e := by
  rw [← v747052.Sub.v836588 (w723052 (E.g v) (w645887 E v) e) U]
  refine v747052.Sub.v146988 _ ?_
  rw [← w904492.w151658.w389757]
  exact w904492.w096462 hU

theorem w195696 (E : h.w555175 k) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit} (hW : h.w081161 E s W) (n : ℤ) :
    v747052.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2)) ≤
      (w868010 E s n (2 * ∑ v, s v + 1)).w530411
        (w904492.w264436 fun p : (Σ v, Fin (s v)) => (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ)) := by
  rw [v747052.Sub.w016701]
  refine v747052.Sub.w175913 (le_iInf fun v => w159228 E v _ _ fun i => ?_) ?_
  · have h1 : W (n + 2) ≤ W (n + 1) := hW.anti (by omega)
    have h2 := hW.le v n
    have h3 : (E.z v).step ((n : ℝ) * s v) ≤ (E.z v).step (((n * s v : ℤ) : ℝ) - (i : ℝ)) :=
      (E.z v).anti (by push_cast; linarith [(Nat.cast_nonneg (i : ℕ) : (0 : ℝ) ≤ (i : ℕ))])
    exact h1.trans (h2.trans h3)
  · rw [← w904492.w151658.w389757]
    refine w904492.w096462 fun p => ?_
    have h2 := hW.le p.1 (n + 1)
    rw [show n + 1 + 1 = n + 2 by ring] at h2
    refine h2.trans ((E.z p.1).anti ?_)
    push_cast
    linarith [(Nat.cast_nonneg (p.2 : ℕ) : (0 : ℝ) ≤ (p.2 : ℕ))]

end w670120
end w883580.Field
