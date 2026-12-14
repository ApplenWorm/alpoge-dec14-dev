import P.M49207

open scoped ENNReal BigOperators
noncomputable section
namespace w439130.w906888
open w357961 NumberField Module

variable {A : v746865} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : w585747 A F}
namespace w585747

private theorem w296820 (B : w585747 A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (𝓞 F)) {S S' : (B.pl ℓ).T.tov747052.Sub ι} (h : S ≤ S') : B.op ℓ t S ≤ B.op ℓ t S' := by
  have := B.op_sup ℓ t S S'
  rw [sup_eq_right.2 h] at this
  rw [this]
  exact le_sup_left

private theorem w532549 (B : w585747 A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : (B.pl ℓ).T.tov747052.Sub ι) : B.op ℓ (0 : Matrix κ ι (𝓞 F)) S = ⊥ := by
  have h := B.w687794 ℓ (0 : Matrix κ ι ℤ) S
  rw [v747052.Sub.w679744] at h
  simpa [w837720] using h

private theorem w806071 (B : w585747 A F) (ℓ : Nat.Primes) {ι κ α : Type} [Fintype ι] [Fintype κ]
    (s : Finset α) (f : α → Matrix κ ι (𝓞 F)) (S : (B.pl ℓ).T.tov747052.Sub ι) :
    B.op ℓ (∑ x ∈ s, f x) S ≤ s.sup fun x => B.op ℓ (f x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w532549]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (B.op_add ℓ _ _ S).trans (sup_le_sup_left ih _)

omit [NumberField F] in
private theorem w407482 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (k : κ) (i : ι) (a : 𝓞 F) :
    Matrix.single k i a = w837720 (𝓞 F) (w051120 ℤ fun _ : Unit => k).transpose *
      ((Matrix.of fun _ _ : Unit => a) * w837720 (𝓞 F) (w051120 ℤ fun _ : Unit => i)) := by
  ext k' i'
  by_cases hk : k' = k <;> by_cases hi : i' = i <;>
    simp [Matrix.mul_apply, w051120, w837720, hk, hi, @eq_comm _ k k', @eq_comm _ i i']

theorem w336883 (B : w585747 A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F))
    (n : B.X ℓ) (hn : B.v776336 ℓ n) : B.op ℓ t (n.pt.1.pow ι) ≤ n.pt.1.pow κ := by
  classical
  rw [Matrix.matrix_eq_sum_single t]
  refine (w806071 B ℓ _ _ _).trans (Finset.sup_le fun k _ => ?_)
  refine (w806071 B ℓ _ _ _).trans (Finset.sup_le fun i _ => ?_)
  rw [w407482, B.op_mul, B.op_mul, B.w687794, B.w687794]
  have w908846 : (n.pt.1.pow ι).map (w051120 ℤ fun _ : Unit => i) ≤ n.pt.1 := by
    simpa [v747052.Sub.w972527] using v747052.Sub.w458927 (w051120 ℤ fun _ : Unit => i) n.pt.1
  have w890153 := (w296820 B ℓ _ w908846).trans (hn (t k i))
  refine (v747052.Sub.v146988 _ w890153).trans ?_
  simpa [v747052.Sub.w972527] using v747052.Sub.w458927 (w051120 ℤ fun _ : Unit => k).transpose (n.pt.1.pow Unit)

end w585747

end w439130.w906888
