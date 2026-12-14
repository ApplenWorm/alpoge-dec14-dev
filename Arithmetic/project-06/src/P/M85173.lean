import P.M99098

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.v249888
open w357961 w357961.w075803 w903466 w439130.w906888
open w357961.w560388 (v645707 w623087 w169362)

namespace w002795

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w080701.w630197 p} {n : ℕ} {ζ : w745122 W n} {ξ : w672285 W n} {κ : ℝ}

theorem w643245 (rule : w970193 ζ ξ κ) {l : ℝ≥0} (one : w958844 ξ l) {A σ : Type} [Fintype A]
    [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z Z' : A → w131897 → ZMod (p ^ n)) (w : Matrix σ A (v608917 p))
    (w512847 : w369767 fun ω α => Z α ω) (hZ' : w369767 fun ω α => Z' α ω) (hw : w012146 w) (x : σ × Fin n) :
    dist (ξ Z w (Pi.single x 1)) (ξ Z' w (Pi.single x 1)) ≤
      4 * (l * n) * ∑ α, √(w080701.H fun ω => Z α ω - Z' α ω) := by
  let i : Unit ↪ σ := ⟨fun _ => x.1, fun _ _ _ => rfl⟩
  have w844061 : ∀ q : σ × Fin n, q.1 ∉ Set.range i → (Pi.single x 1 : σ × Fin n → ℝ≥0) q = 0 := by
    intro q hq
    have w713276 : q ≠ x := fun h => hq ⟨(), (congrArg Prod.fst h).symm⟩
    exact Pi.single_eq_of_ne w713276 1
  have restrict : (fun q : Unit × Fin n => (Pi.single x 1 : σ × Fin n → ℝ≥0) (i q.1, q.2)) =
      Pi.single ((), x.2) 1 := by
    funext q
    obtain ⟨⟨⟩, j⟩ := q
    show (Pi.single x 1 : σ × Fin n → ℝ≥0) (x.1, j) = (Pi.single ((), x.2) 1 : Unit × Fin n → ℝ≥0) ((), j)
    rw [Pi.single_apply, Pi.single_apply]
    exact if_congr (by simp [Prod.ext_iff]) rfl rfl
  have frame : w012146 (w.submatrix i id) := hw.comp i i.injective
  rw [rule.sub Z w i _ w512847 hw w844061, rule.sub Z' w i _ hZ' hw w844061, restrict]
  exact one Z Z' _ x.2 w512847 hZ' frame

theorem w492769 (rule : w970193 ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    (Y : A → w131897 → ZMod (p ^ n)) (w : Matrix σ A (v608917 p)) (hY : w369767 fun ω α => Y α ω) (hw : w012146 w) :
    ξ Y w 0 = (0 : ℝ≥0) • ξ Y w 0 := by
  have h := rule.smul Y w (0 : ℝ≥0) (0 : σ × Fin n → ℝ≥0) hY hw
  rwa [_root_.smul_zero] at h

theorem v591684 (rule : w970193 ζ ξ κ) {l : ℝ≥0} (one : w958844 ξ l) {A σ : Type} [Fintype A]
    [DecidableEq A] [Fintype σ] (Z Z' : A → w131897 → ZMod (p ^ n)) (w : Matrix σ A (v608917 p)) (a : σ × Fin n → ℝ≥0)
    (w512847 : w369767 fun ω α => Z α ω) (hZ' : w369767 fun ω α => Z' α ω) (hw : w012146 w) :
    dist (ξ Z w a) (ξ Z' w a) ≤ 4 * (l * n * ∑ x, (a x : ℝ)) * ∑ α, √(w080701.H fun ω => Z α ω - Z' α ω) := by
  classical
  set S := ∑ α, √(w080701.H fun ω => Z α ω - Z' α ω)
  have key : ∀ s : Finset (σ × Fin n), dist (ξ Z w fun q => if q ∈ s then a q else 0)
      (ξ Z' w fun q => if q ∈ s then a q else 0) ≤ 4 * (l * n * ∑ x ∈ s, (a x : ℝ)) * S := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have e : (fun q : σ × Fin n => if q ∈ (∅ : Finset (σ × Fin n)) then a q else 0) = 0 := by
        funext q
        simp
      rw [e, w492769 rule Z w w512847 hw, w492769 rule Z' w hZ' hw, w903466.v039638]
      simp
    | insert x s hx ih =>
      have e : (fun q => if q ∈ insert x s then a q else 0) =
          a x • (Pi.single x 1 : σ × Fin n → ℝ≥0) + fun q => if q ∈ s then a q else 0 := by
        funext q
        by_cases h : q = x
        · subst h
          simp [hx]
        · simp [h]
      rw [e, rule.add Z w _ _ w512847 hw, rule.add Z' w _ _ hZ' hw, rule.smul Z w _ _ w512847 hw, rule.smul Z' w _ _ hZ' hw,
        Finset.sum_insert hx]
      refine (w903466.w933315 _ _ _ _).trans ?_
      rw [w903466.v039638]
      have h2 : (a x : ℝ) * dist (ξ Z w (Pi.single x 1)) (ξ Z' w (Pi.single x 1)) ≤ a x * (4 * (l * n) * S) :=
        mul_le_mul_of_nonneg_left (w643245 rule one Z Z' w w512847 hZ' hw x) (a x).2
      nlinarith [h2, ih]
  have e : (fun q => if q ∈ (Finset.univ : Finset (σ × Fin n)) then a q else 0) = a := by
    funext q
    simp
  simpa [e] using key Finset.univ

end w002795

theorem w013370 : w002795 := by
  intro p _ _ W n ζ ξ κ _ _ _ _ rule l one A σ _ _ _ Z Z' w a w512847 hZ' hw
  exact w002795.v591684 rule one Z Z' w a w512847 hZ' hw

end w439130.w906888.w565755.v249888
