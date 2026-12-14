module
public import P.M91486
public import P.M33217
public import P.M01689

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w771498.w959246
open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498

theorem w292409 (x : ℕ) : Real.log ((2 ^ x : ℕ) : ℝ) = x * Real.log 2 := by
  push_cast
  exact Real.log_pow _ _

theorem w190576 {w : w883580.w178017} {sc : w816080} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → w189047}
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {D R o ε : ℝ} (hq : q = q')
    (s : v568754 w sc h η P q D R o ε) (p : σ → ℕ → ℝ → ℝ≥0) :
    ∃ s' : v568754 w sc h η P q' D R o ε, ∀ lo U δ : ℝ, w648824.w974681 sc p s.y lo U δ → w648824.w974681 sc p s'.y lo U δ := by
  subst hq
  exact ⟨s, fun _ _ _ hA => hA⟩

theorem w716387 (P : w189047) {η : ℝ} (hη : 0 < η) (m : ℕ) (k₀ k₁ : ℤ) : 0 ≤ P.wt η m k₀ k₁ := by
  unfold w189047.wt
  refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => mul_nonneg (NNReal.coe_nonneg _) ?_
  rw [sub_nonneg, Real.exp_le_exp]
  nlinarith

theorem w020871 {η : ℝ} (hη : 0 < η) {m : ℕ} {Λ : Type} {f : Λ → ℤ → ℕ} {A : ℝ≥0} (hA : A ≤ 1)
    (w054873 : w875043 η f) (hf : ∀ ℓ k, f ℓ k ≤ m) (α : Λ × Fin (m + 1)) :
    (w773381 A (w323308 m f) α).v364617 m 0 (w355499 η) := by
  have hs : (α.2 : ℕ) ≤ m := Nat.lt_succ_iff.mp α.2.isLt
  unfold w189047.v364617 w773381 w323308 w928885 w189047.w225257
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k j j' w610183
    dsimp only
    by_cases h1 : j' < f α.1 k + (α.2 : ℕ) - m
    · have h2 : j < f α.1 k + (α.2 : ℕ) - m := lt_of_le_of_lt w610183 h1
      simp [h1, h2]
    · simp [h1]
  · intro j k
    dsimp only
    split_ifs
    · simpa using hA
    · simp
  · intro j k hj
    dsimp only
    have w715245 := hf α.1 k
    have hn : ¬ j < f α.1 k + (α.2 : ℕ) - m := by omega
    simp [hn]
  · intro j k w713276
    dsimp only at w713276
    have hj : j < f α.1 k + (α.2 : ℕ) - m := by
      by_contra hc
      simp [hc] at w713276
    have w029106 : f α.1 k ≠ 0 := by omega
    obtain ⟨w532320, w354342⟩ := w054873 α.1 k w029106
    refine ⟨w532320, ?_⟩
    have hl := Real.log_le_log (Real.exp_pos _) w354342
    rw [Real.log_exp] at hl
    have hk : ((k : ℝ) + 1) ≤ Real.log 1.8 / η := by rw [le_div_iff₀ hη]; exact hl
    unfold w355499
    exact Int.lt_ceil.mpr (by linarith)

theorem w690749 {m : ℕ} {Λ : Type} {f : Λ → ℤ → ℕ} (hf : ∀ ℓ k, f ℓ k ≤ m) (A : ℝ≥0)
    (α : Λ × Fin (m + 1)) (h0 : (α.2 : ℕ) = 0) : v915932 (w773381 A (w323308 m f)) α := by
  intro j k
  have w715245 := hf α.1 k
  have hn : ¬ j < f α.1 k + (α.2 : ℕ) - m := by omega
  simp [w773381, w323308, w928885, w189047.w225257, hn]

end w920300.w771498.w959246
