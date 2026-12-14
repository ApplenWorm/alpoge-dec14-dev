module

public import P.M41141
public import P.M80661
import P.M80052
import P.M01645
import P.M90789

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v795985.w784944
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w920300.w047857 w920300.v795985

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}

variable {r m k : ℕ} {ϖ : ℝ≥0} {f : ℝ → ℕ}

private theorem w543210 (k' : ℕ) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    w687120 r k' (w313887 r (r - k') k' f) i j μ =
      if k' ≤ (i : ℕ) ∧ (i : ℕ) - k' + j < f μ then ((5 * r - k' + (r - i - j) : ℕ) : ℝ≥0) else 0 := by
  have hi := i.isLt
  simp only [w687120, w313887]
  by_cases h1 : k' ≤ (i : ℕ)
  · rw [dif_pos ⟨h1, by omega⟩]
    have h3 : r - k' - ((i : ℕ) - k') - j = r - i - j := by omega
    simp only [h3, h1, true_and]
  · rw [dif_neg (fun h => h1 h.1)]
    simp [h1]

private theorem w346165 {i : Fin (r + 1)} {j : ℕ} {μ : ℝ}
    (h : ∀ k' ≤ k, ¬ (k' ≤ (i : ℕ) ∧ (i : ℕ) - k' + j < f μ)) : w208470 r k f i j μ = 0 := by
  refine le_antisymm (Finset.sup_le fun k' hk' => ?_) (zero_le)
  rw [w543210, if_neg (h k' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk')))]

private theorem w558103 {k' : ℕ} (hk' : k' ≤ k) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    w687120 r k' (w313887 r (r - k') k' f) i j μ ≤ w208470 r k f i j μ :=
  Finset.le_sup (f := fun k' => w687120 r k' (w313887 r (r - k') k' f) i j μ)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hk'))

private def v538031 (r k : ℕ) (f : ℝ → ℕ) (i : Fin (r + 1)) (μ : ℝ) : ℝ≥0 :=
  if k + 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ f μ + k then ((5 * r - (k + 1) + (r - i - (f μ + k - i)) : ℕ) : ℝ≥0) else 0

private theorem w243786 (hk : k < r) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    (w687120 r (k + 1) (w313887 r (r - (k + 1)) (k + 1) f) i j μ ≤ v538031 r k f i μ ∨
        w687120 r (k + 1) (w313887 r (r - (k + 1)) (k + 1) f) i j μ ≤ w208470 r k f i j μ) ∧
      (w208470 r k f i j μ ≤ w687120 r (k + 1) (w313887 r (r - (k + 1)) (k + 1) f) i j μ ∨
        v538031 r k f i μ ≤ w687120 r (k + 1) (w313887 r (r - (k + 1)) (k + 1) f) i j μ) := by
  have hi := i.isLt
  rw [w543210]
  unfold v538031
  by_cases w908846 : k + 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ f μ + k
  · rw [if_pos w908846]
    rcases lt_trichotomy j (f μ + k - i) with hj | hj | hj
    · rw [if_pos (by omega)]
      refine ⟨Or.inr ?_, Or.inr (Nat.cast_le.2 (by omega))⟩
      refine le_trans ?_ (w558103 (k' := (i : ℕ) + j + 1 - f μ) (by omega) i j μ)
      rw [w543210, if_pos (by omega)]
      exact Nat.cast_le.2 (by omega)
    · subst hj
      rw [if_pos (by omega), w346165 (fun k' hk' => by omega)]
      exact ⟨Or.inl le_rfl, Or.inl (zero_le)⟩
    · rw [if_neg (by omega), w346165 (fun k' hk' => by omega)]
      exact ⟨Or.inr le_rfl, Or.inl le_rfl⟩
  · rw [if_neg w908846, if_neg (by omega)]
    exact ⟨Or.inl le_rfl, Or.inr le_rfl⟩

theorem w887146 (hf : w533285 p n ϖ f) {k : ℕ} (hk : k < r) :
    ∃ c : Fin (r + 1) → ℝ → ℝ≥0, (∀ i, Measurable (c i)) ∧
      (∀ i j, ∀ μ ∈ v383305 p, w687120 r (k + 1) (w313887 r (r - (k + 1)) (k + 1) f) i j μ - c i μ ≤
        w208470 r k f i j μ - c i μ) ∧
      ∀ i j, ∀ μ ∈ v383305 p, min (w208470 r k f i j μ) (c i μ) ≤
        min (w687120 r (k + 1) (w313887 r (r - (k + 1)) (k + 1) f) i j μ) (c i μ) := by
  refine ⟨v538031 r k f, fun i => ?_, fun i j μ _ => ?_, fun i j μ _ => ?_⟩
  · exact (measurable_from_nat (f := fun t : ℕ => if k + 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ t + k then
      ((5 * r - (k + 1) + (r - i - (t + k - i)) : ℕ) : ℝ≥0) else 0)).comp hf.measurable
  · rcases (w243786 hk i j μ).1 with h | h
    · rw [tsub_eq_zero_of_le h]
      exact zero_le
    · exact tsub_le_tsub_right h _
  · rcases (w243786 hk i j μ).2 with h | h
    · exact min_le_min_right _ h
    · exact le_min (min_le_right _ _ |>.trans h) (min_le_right _ _)

end w920300.v795985.w784944
