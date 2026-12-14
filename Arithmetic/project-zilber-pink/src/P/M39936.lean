module
public import P.M92761

@[expose] public section

noncomputable section
namespace w883580.v088177

open w883580.w825613

theorem w662885 (γ e : ℝ) (N : ℕ) : v872073 γ e (N + 1) = v384309 γ e (v872073 γ e N) :=
  Function.iterate_succ_apply' (v384309 γ e) N 0

theorem w443587 (γ e : ℝ) : v872073 γ e 0 = 0 := rfl

theorem w808940 (γ e : ℝ) (N : ℕ) : 0 ≤ v872073 γ e N := by
  cases N with
  | zero => rw [w443587]
  | succ N => rw [w662885]; exact v734543 _ _ _

theorem w985931 (e : ℝ) (N : ℕ) : Monotone fun γ : ℝ => v872073 γ e N := by
  intro γ γ' h
  dsimp only
  induction N with
  | zero => rw [w443587, w443587]
  | succ N ih => rw [w662885, w662885]; exact v797504 h ih

theorem w266053 {γ e : ℝ} (hγ : γ ≤ 0) (he : 0 ≤ e) (N : ℕ) : v872073 γ e N = 0 := by
  have hm : max (-e) 0 = 0 := max_eq_right (by linarith)
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [w662885, ih]
    funext i
    simp only [v384309, w321511, w136937, w742702, Pi.zero_apply, max_eq_right hγ]
    split_ifs <;> simp [hm]

theorem w725648 {τ : ℝ} (hτ : 0 < τ) (γ e : ℝ) (N : ℕ) : v872073 (τ * γ) (τ * e) N = τ • v872073 γ e N := by
  induction N with
  | zero => rw [w443587, w443587, smul_zero]
  | succ N ih => rw [w662885, w662885, ih, w387669 hτ]

theorem w871429 (γ e : ℝ) (N i : ℕ) :
    0 ≤ v872073 γ e N i - v872073 γ e N (i + 1) ∧ v872073 γ e N i - v872073 γ e N (i + 1) ≤ max γ 0 := by
  induction N generalizing i with
  | zero => rw [w443587]; exact ⟨by simp, by simp⟩
  | succ N ih => rw [w662885]; exact w625112 ih i

theorem w676772 (γ e : ℝ) (N : ℕ) : Antitone (v872073 γ e N) :=
  antitone_nat_of_succ_le fun i => by linarith [(w871429 γ e N i).1]

theorem w259939 (e : ℝ) (N i : ℕ) : Continuous fun γ : ℝ => v872073 γ e N i := by
  induction N generalizing i with
  | zero => simp only [w443587, Pi.zero_apply]; exact continuous_const
  | succ N ih =>
    simp only [w662885, v384309, w321511, w136937, w742702]
    rcases i with _ | i
    · have h0 := ih 0
      have h1 := ih (0 + 1)
      simp only [↓reduceIte]
      fun_prop
    · have h0 := ih i
      have h1 := ih (i + 1)
      have h2 := ih (i + 1 + 1)
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      fun_prop

end w883580.v088177
