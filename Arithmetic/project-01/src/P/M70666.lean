module
public import P.M74252

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

variable {g M : ℕ}

private theorem w001981 (hM : 0 < M) (w354342 : w308816 g M)
    (m : (w935068 g M ⊕ w935068 g M) →₀ ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (hτ : w137641 τ) :
    Summable (fun w294945 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
        ‖w992656 m w294945.1 w294945.2 * w329949 w294945.1 w294945.2 τ z‖) ∧
      HasSum (fun w294945 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
          w992656 m w294945.1 w294945.2 * w329949 w294945.1 w294945.2 τ z)
        (eval (w644496 M τ z) (monomial m 1)) := by
  obtain ⟨hs, hh⟩ := w354342 hM m τ z hτ
  set f : (w636089 m → Fin g → ℤ) → ℂ := fun n =>
    w397868 n * w329949 (w616436 n) (w940007 n) τ z with hf
  let F : (w636089 m → Fin g → ℤ) → Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) :=
    fun n => (w616436 n, w940007 n)
  have key : ∀ w294945 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ),
      ∑' b : F ⁻¹' {w294945}, f b =
        w992656 m w294945.1 w294945.2 * w329949 w294945.1 w294945.2 τ z := by
    intro w294945
    let e : F ⁻¹' {w294945} ≃
        {n : w636089 m → Fin g → ℤ //
          w616436 n = w294945.1 ∧ w940007 n = w294945.2} :=
      Equiv.subtypeEquivRight fun n => by
        simp only [Set.mem_preimage, Set.mem_singleton_iff, F, Prod.ext_iff]
    rw [w992656, ← tsum_mul_right]
    calc ∑' b : F ⁻¹' {w294945}, f b
        = ∑' b : F ⁻¹' {w294945}, w397868 (e b).1 * w329949 w294945.1 w294945.2 τ z := by
          refine tsum_congr fun b => ?_
          have hb : F b.1 = w294945 := b.2
          simp only [hf, e, Equiv.subtypeEquivRight_apply_coe]
          rw [show w616436 b.1 = w294945.1 from congrArg Prod.fst hb,
            show w940007 b.1 = w294945.2 from congrArg Prod.snd hb]
      _ = _ := e.tsum_eq fun n => w397868 n.1 * w329949 w294945.1 w294945.2 τ z
  have hsum := hh.tsum_fiberwise F
  have hnorm := hs.hasSum.tsum_fiberwise F
  simp only [key] at hsum
  refine ⟨?_, hsum⟩
  refine hnorm.summable.of_nonneg_of_le (fun _ => norm_nonneg _) fun w294945 => ?_
  rw [← key]
  exact norm_tsum_le_tsum_norm (hs.subtype _)

private theorem w511572 {σ : Type*} (x : σ → ℂ) (P : MvPolynomial σ ℂ) :
    eval x P = ∑ m ∈ P.support, P.coeff m * eval x (monomial m 1) := by
  rw [eval_eq]
  simp [eval_monomial, Finsupp.prod]

theorem w186832 : w411929 := by
  intro g M w901532 w354342 hM P τ z hτ
  have hmono := fun m => w001981 hM w354342 m τ z hτ
  have w220495 : ∀ w294945 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ),
      w855833 P w294945.1 w294945.2 * w329949 w294945.1 w294945.2 τ z =
        ∑ m ∈ P.support,
          P.coeff m * (w992656 m w294945.1 w294945.2 * w329949 w294945.1 w294945.2 τ z) := by
    intro w294945
    simp only [w855833, Finset.sum_mul, mul_assoc]
  simp only [w220495]
  rw [w511572]
  refine ⟨?_, hasSum_sum fun m _ => (hmono m).2.mul_left (P.coeff m)⟩
  refine (summable_sum (s := P.support) fun m _ =>
    ((hmono m).1.mul_left ‖P.coeff m‖)).of_nonneg_of_le (fun _ => norm_nonneg _) fun w294945 => ?_
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [norm_mul]

end w439130.w611278
