module

public import P.M95856
public import P.M09036
public import P.M52545

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w010136
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w456307 (E : w541013 L) {r q : ℕ} (hr : 1 ≤ r) (t : ℝ) (X : w131897 → w778835 E.w.D q) :
    E.v911147 (fun j => if j < r then max t 0 else 0) r X = t.toNNReal • w851296 E.w.W (E.v163401 r X) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have hk : k ∈ Finset.range (k + 1) := Finset.mem_range.2 (Nat.lt_succ_self k)
  have h0 : ∀ i ∈ Finset.range (k + 1), i ≠ k →
      ((fun j : ℕ => if j < k + 1 then max t 0 else 0) i -
          (fun j : ℕ => if j < k + 1 then max t 0 else 0) (i + 1)).toNNReal •
        w851296 E.w.W (E.v163401 (i + 1) X) = 0 := by
    intro i hi hik
    have h1 : i < k + 1 := Finset.mem_range.1 hi
    have h2 : i + 1 < k + 1 := by omega
    simp only [if_pos h1, if_pos h2, sub_self, Real.toNNReal_zero]
    exact w903466.zero_smul' _
  unfold w920300.w541013.v911147
  rw [w883580.w531503 _ _ hk h0]
  simp only [if_pos (Nat.lt_succ_self k), if_neg (lt_irrefl (k + 1)), sub_zero]
  congr 1
  apply NNReal.eq
  rw [Real.coe_toNNReal', Real.coe_toNNReal', max_eq_left (le_max_right t 0)]

end w920300.w541013.w010136

end

