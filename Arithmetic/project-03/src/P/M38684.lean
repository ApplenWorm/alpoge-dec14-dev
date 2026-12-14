module
public import P.M50044

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

private theorem w696537 {ι : Type} [Finite ι] {g : ι → ℝ} {M : ℝ} (hle : ∀ i, g i ≤ M)
    (i₀ : ι) (h : g i₀ = M) : ⨆ i, g i = M := by
  haveI : Nonempty ι := ⟨i₀⟩
  refine le_antisymm (ciSup_le hle) ?_
  rw [← h]
  exact Finite.le_ciSup_of_le i₀ le_rfl

variable {K : Type} [Field K]

private theorem w221309 (f : K → ℝ) (k : ℕ) (α : K) (h1 : f 1 = 1)
    (hp : ∀ j : ℕ, f (α ^ j) = f α ^ j) (h0 : 0 ≤ f α) :
    ⨆ i : Fin (k + 1 + 1), f ((Fin.cons 1 (w990337 k α) : Fin (k + 1 + 1) → K) i) = max (f α) 1 ^ k := by
  have hM : 1 ≤ max (f α) 1 := le_max_right _ _
  have hle : ∀ i : Fin (k + 1 + 1), f ((Fin.cons 1 (w990337 k α) : Fin (k + 1 + 1) → K) i) ≤ max (f α) 1 ^ k := by
    intro i
    cases i using Fin.cases with
    | zero =>
      rw [Fin.cons_zero, h1]
      exact one_le_pow₀ hM
    | succ j =>
      rw [Fin.cons_succ]
      show f (α ^ (j : ℕ)) ≤ _
      rw [hp]
      calc f α ^ (j : ℕ) ≤ max (f α) 1 ^ (j : ℕ) := pow_le_pow_left₀ h0 (le_max_left _ _) _
        _ ≤ max (f α) 1 ^ k := pow_le_pow_right₀ hM (Nat.lt_succ_iff.mp j.isLt)
  rcases le_total (f α) 1 with hα | hα
  · refine w696537 hle 0 ?_
    rw [Fin.cons_zero, h1, max_eq_right hα, one_pow]
  · refine w696537 hle (Fin.last k).succ ?_
    rw [Fin.cons_succ]
    show f (α ^ ((Fin.last k : Fin (k + 1)) : ℕ)) = _
    rw [Fin.val_last, hp, max_eq_left hα]

private theorem w647516 (f : K → ℝ) (α : K) (h1 : f 1 = 1) :
    ⨆ i : Fin (1 + 1), f ((Fin.cons 1 ![α] : Fin (1 + 1) → K) i) = max (f α) 1 := by
  have hle : ∀ i : Fin (1 + 1), f ((Fin.cons 1 ![α] : Fin (1 + 1) → K) i) ≤ max (f α) 1 := by
    intro i
    cases i using Fin.cases with
    | zero =>
      rw [Fin.cons_zero, h1]
      exact le_max_right _ _
    | succ j =>
      rw [Fin.cons_succ, Subsingleton.elim j 0]
      exact le_max_left _ _
  rcases le_total (f α) 1 with hα | hα
  · refine w696537 hle 0 ?_
    rw [Fin.cons_zero, h1, max_eq_right hα]
  · refine w696537 hle (0 : Fin 1).succ ?_
    rw [Fin.cons_succ, max_eq_left hα]
    rfl

private theorem w050081 [NumberField K] (α : K) :
    (fun v : FinitePlace K => max (v α) 1).HasFiniteMulSupport := by
  rcases eq_or_ne α 0 with h0 | h0
  · simp only [h0, map_zero, max_eq_right (zero_le_one : (0 : ℝ) ≤ 1)]
    exact Function.hasFiniteMulSupport_one
  · exact (FinitePlace.hasFiniteMulSupport h0).max Function.hasFiniteMulSupport_one

theorem w890208 [NumberField K] (k : ℕ) (α : K) :
    w126728 (Fin.cons 1 (w990337 k α) : Fin (k + 1 + 1) → K) = w126728 (Fin.cons 1 ![α] : Fin (1 + 1) → K) ^ k := by
  have hI : ∀ w : InfinitePlace K,
      w467041 w (Fin.cons 1 (w990337 k α) : Fin (k + 1 + 1) → K) = max (w α) 1 ^ k := fun w =>
    w221309 w k α (map_one w) (map_pow w α) (apply_nonneg w α)
  have hI1 : ∀ w : InfinitePlace K, w467041 w (Fin.cons 1 ![α] : Fin (1 + 1) → K) = max (w α) 1 := fun w =>
    w647516 w α (map_one w)
  have hF : ∀ v : FinitePlace K,
      w369295 v (Fin.cons 1 (w990337 k α) : Fin (k + 1 + 1) → K) = max (v α) 1 ^ k := fun v =>
    w221309 v k α (map_one v) (map_pow v α) (apply_nonneg v α)
  have w203289 : ∀ v : FinitePlace K, w369295 v (Fin.cons 1 ![α] : Fin (1 + 1) → K) = max (v α) 1 := fun v =>
    w647516 v α (map_one v)
  unfold w126728
  simp only [hI, hI1, hF, w203289]
  rw [mul_pow, finprod_pow (w050081 α), ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun w _ => ?_
  ring

theorem w917205 [NumberField K] (k : ℕ) (α : K) : w819823 (w990337 k α) = k * w819823 ![α] := by
  unfold w819823 v818239
  rw [w890208, Real.log_pow]
  ring

theorem w785488 : w961236 := fun _ _ _ k α => (w917205 k α).le

end w439130.v447140.v804606
