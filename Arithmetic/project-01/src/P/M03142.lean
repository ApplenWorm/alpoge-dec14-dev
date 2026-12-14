import P.M44110

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.v208099.w727035.w889322
open w357961 w357961.w075803 w903466 w439130.E w439130.E.v208099

theorem w205747 (n : ℕ) {w794754 : ℝ} (P : Nat.Primes) (h : Real.log (P : ℕ) ≤ w794754) :
    ((P : ℕ) : ℝ) ^ n ≤ Real.exp (n * w794754) := by
  have hp : (0 : ℝ) < (P : ℕ) := by exact_mod_cast P.2.pos
  have h1 : ((P : ℕ) : ℝ) ≤ Real.exp w794754 := by
    rw [← Real.exp_log hp]; exact Real.exp_le_exp.mpr h
  calc ((P : ℕ) : ℝ) ^ n ≤ Real.exp w794754 ^ n := pow_le_pow_left₀ hp.le h1 n
    _ = Real.exp (n * w794754) := by rw [← Real.exp_nat_mul]

theorem w505085 : w389830 := by
  intro hV _
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w208019, w169809, -, -, -, -, -, -, -, -, -, w546358, -, -, -, -⟩ := hV
  intro A d n S σ _ _ Z z π hC
  unfold w889322
  refine ⟨∅, by simp, fun P hP _ => ?_⟩
  have hq : ∀ α : σ, 1 ≤ (fun _ : σ => (P : ℕ) ^ n) α := fun _ => Nat.one_le_pow _ _ P.2.pos
  have hR := w208019 Z z π hC _ hq
  obtain ⟨E, hE⟩ := w169809 ((P : ℕ) ^ n) Z _ hC.1 hR
  refine ⟨E, w546358 _ Z E _ _ hE ?_⟩
  beta_reduce
  gcongr with α
  split_ifs
  · positivity
  · rw [Real.exp_sub, ← mul_div_assoc]
    gcongr
    push_cast
    exact w205747 n P (S.hP P hP).2

theorem w702579 : w712796 := by
  intro hV hW
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, w018676, -, -, -, -, -, -, -, -, -⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, w432643, w091560, -, -, -, -, w393929, -, -, -⟩ := hW
  intro A d n S σ _ _ Z p m α γ β χ T hF hαγ hβ hT
  unfold w889322 at hF ⊢
  refine w432643 S _ _ _ _ (w091560 S _ _ _ _ hF (w393929 S β T hβ hT)) le_rfl ?_
  rintro P - ⟨⟨E, hE⟩, -, hu⟩
  exact ⟨_, w018676 _ Z E p α γ β χ hE hαγ hu⟩

theorem w090146 : w242065 := by
  intro hV hW
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, w725063, -, -, -, -, -, -, -, -, -, -⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, w432643, w091560, -, -, -, -, -, -, -, -⟩ := hW
  intro A d n S σ _ _ τ _ _ Z p m m' M hF hM
  unfold w889322 at hF ⊢
  refine w432643 S _ _ _ _ (w091560 S _ _ _ _ hF hM) le_rfl ?_
  rintro P - ⟨⟨E, hE⟩, hs⟩
  refine ⟨_, w725063 _ Z E p _ (M.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ n))).mulVecLin.toAddMonoidHom hE (by exact hs) ?_⟩
  intro ω
  funext β
  simp [Matrix.mulVec, dotProduct]

end w439130.E.v208099.w727035.w889322
