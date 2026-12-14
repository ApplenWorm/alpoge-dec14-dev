module
public import P.M10891
public import P.M44294
public import P.M38715

@[expose] public section

noncomputable section
namespace w883580.Field.v640539
open w357961
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : v640539 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem w703232 {c : O} (hc : c ≠ 0) {t t' : Matrix κ ι O} (h : ∀ k i, c ∣ t k i - t' k i)
    {Y : B.T.Sub ι} (hY : Y ∈ B.T.C ι) (w373938 : Y ≤ B.T.o.pow ι) :
    B.v847465 t Y ≤ B.v847465 t' Y ⊔ B.T.w857491 (B.val c) (B.T.o.pow κ) := by
  classical
  choose r hr using h
  have ht : t = t' + (c • (1 : Matrix κ κ O)) * Matrix.of r := by
    ext k i
    have := hr k i
    simp only [Matrix.add_apply, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul]
    linear_combination this
  have w488809 : B.v847465 (Matrix.of r) Y ∈ B.T.C κ := B.w859572 (Matrix.of r) Y hY
  have hro : B.v847465 (Matrix.of r) Y ≤ B.T.o.pow κ :=
    ((B.w967652 (Matrix.of r)).monotone_l w373938).trans (B.w878183 (Matrix.of r))
  have w683248 : B.v847465 ((c • (1 : Matrix κ κ O)) * Matrix.of r) Y =
      B.T.w857491 (B.val c) (B.v847465 (Matrix.of r) Y) := by
    rw [← B.w560156]
    exact B.scalar c hc _ w488809
  rw [ht]
  refine (B.w035592 _ _ Y).trans (sup_le_sup_left ?_ _)
  rw [w683248]
  exact (w357961.v556251.w369498 (T := B.T) _ w488809 w357961.v556251.w909028).2 hro

end w883580.Field.v640539
