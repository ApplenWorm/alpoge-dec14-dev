import P.M66530
import P.M79764
import P.M79938
import P.M59918
import P.M99235
import P.M97268
import P.M92669

set_option autoImplicit false
noncomputable section
namespace w399838.w651187
open w581521 Matrix w174642.B w581521.L
open w810138 (v460876 w613553 v886128 toR w163463)
attribute [local irreducible] w399838.A
variable {ι : Type} [Fintype ι] {a b : ℕ}
theorem w403997 {f : ι → ℤ} (h : ∀ i, |f i| ≤ a) : |∑ i, f i| ≤ (Fintype.card ι * a : ℕ) :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => h i).trans_eq (by simp))
theorem w188406 {x y : ℤ} (h : |x| ≤ a) (k : |y| ≤ b) : |x * y| ≤ (a * b : ℕ) :=
  (abs_mul _ _).trans_le ((mul_le_mul h k (abs_nonneg _) (Nat.cast_nonneg _)).trans_eq (Nat.cast_mul a b).symm)
theorem w757164 {M N : Matrix ι ι ℤ} (h : ∀ i j, |M i j| ≤ a) (k : ∀ i j, |N i j| ≤ b) (i j) :
    |(M * N) i j| ≤ (Fintype.card ι * (a * b) : ℕ) := w403997 fun l => w188406 (h i l) (k l j)
theorem w168515 {q : ℚ} (h : w384056 a q) : ∃ m : ℤ, (m : ℚ) = a.factorial * q ∧ |m| ≤ (a.factorial * a : ℕ) := by
  obtain ⟨e, he⟩ := Nat.dvd_factorial q.den_pos h.2
  exact ⟨e * q.num, by rw [he]; push_cast; rw [mul_right_comm, Rat.den_mul_eq_num, mul_comm], w188406 ((Nat.abs_cast e).trans_le
    (Nat.cast_le.2 (he ▸ Nat.le_mul_of_pos_left e q.den_pos))) ((Int.natCast_natAbs _).ge.trans (Nat.cast_le.2 h.1))⟩

theorem val (w125672 : w167898) : w026662 := by
  rintro D g m c R ⟨w774495, ⟨nR, -⟩, -⟩ ⟨w011638, -, h1, h2⟩ τ w384715 y ⟨⟨hy, cm⟩, al⟩
  replace w774495 : w524132 R := w774495
  choose K w456038 w475049 using fun i p q => w168515 (h1 i p q)
  choose Z w617143 w020316 using fun i p q => w168515 (h2 i p q)
  have w085608 : (R.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 R.factorial_ne_zero
  have : R ≤ R := le_rfl
  have : A 9 R ≤ A 9 R := le_rfl
  have : Fintype.card (Fin D.n) ≤ R := (Fintype.card_fin _).trans_le nR
  have : Fintype.card (w613553 g) ≤ A 1 R := by rw [Fintype.card_sum, Fintype.card_fin]; exact by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495
  let U : Set (v460876 g ℤ) := {M | (∃ x ∈ D.v804134 y, ∃ w, v886128 M = w258383 ℚ c x + w982633 ℚ c w) ∧ ∀ p q, |M p q| ≤ A 12 R}
  have w067924 : ∀ M ∈ U, ∀ M' ∈ U, M * M' = M' * M := by
    rintro M ⟨⟨x, u, w, e⟩, -⟩ M' ⟨⟨x', u', w', e'⟩, -⟩
    refine w810138.w645496.T.w423111 ?_
    rw [w810138.w645496.T.w231131, w810138.w645496.T.w231131, e, e']
    exact (Commute.add_left (Commute.add_right (sub_eq_zero.1 ((w566162 c x x').symm.trans (by
      rw [w860166.1 (w234091.w566471.w183834.1 cm u') x u, map_zero]))) (w384556 c w' x).symm) ((w384556 c w x').add_right (w689435 c w w'))).eq
  have sp : w810138.w040329 (τ y) ∈ Submodule.span ℝ ((fun M : v460876 g ℤ => M.map (Int.cast : ℤ → ℝ)) '' U) := by
    generalize e : Submodule.span ℝ ((fun M : v460876 g ℤ => M.map (Int.cast : ℤ → ℝ)) '' U) = W
    have k : ∀ M ∈ U, ∀ X : v460876 g ℝ, (∀ p q, (M p q : ℝ) = R.factorial * X p q) → X ∈ W := fun M u X h =>
      (W.smul_mem_iff w085608).1 (e ▸ Submodule.subset_span ⟨M, u, Matrix.ext h⟩)
    rw [(w384715 y hy).2]
    refine add_mem (W.smul_mem _ ((w934931 (W := W.comap (w258383 ℝ c))).2 (fun x u => ?_) (w958473 hy).2.2)) (sum_mem fun i _ => W.smul_mem _
      (k (of (Z i)) ⟨⟨0, zero_mem _, Pi.single i R.factorial, Matrix.ext fun p q => ?_⟩, fun p q => (w020316 i p q).trans
        (Int.ofNat_le.2 (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495))⟩ _ fun p q => (Rat.cast_intCast _).symm.trans ((congrArg _ (w617143 i p q)).trans (by push_cast; rfl))))
    · have := w234091.w475849.v777704 (W := (W.restrictScalars ℚ).comap (Fintype.linearCombination ℚ fun i => toR (c.ρ i)))
        (w125672 D R y w774495 nR al cm) (fun a u l => k (of fun p q => ∑ i, a i * K i p q) ⟨⟨_, Submodule.smul_mem _ (R.factorial : ℚ) u, 0,
          Matrix.ext fun p q => by simp [v886128, w698773, Matrix.sum_apply, w456038, w684624, Finset.mul_sum, mul_left_comm]⟩, fun p q =>
          (w403997 fun i => w188406 (l i) (w475049 i p q)).trans (Int.ofNat_le.2 (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495))⟩ _ fun p q => by
            have := fun i => congrArg (Rat.cast : ℚ → ℝ) (w456038 i p q)
            push_cast at this
            simp [Fintype.linearCombination_apply, Matrix.sum_apply, this, w684624, toR, Finset.mul_sum, mul_left_comm, Rat.smul_def]) u
      rw [Submodule.mem_comap, w698773]
      simp only [w729349, Rat.cast_smul_eq_qsmul]
      exact this
    · rw [map_zero, zero_add, w982633, Fintype.linearCombination_apply_single]
      exact w617143 i p q
  have j : ∀ p q, |J (Fin g) ℤ p q| ≤ (1 : ℕ) := by
    rintro (p | p) (q | q) <;> simp [J, one_apply] <;> split_ifs <;> simp
  refine ⟨(w384715 y hy).1.1, U, fun M u => ⟨w067924 M u, (Commute.span_left (by
    rintro _ ⟨M', u', rfl⟩
    exact (w810138.w645496.T.w798397 _ _).symm.trans ((congrArg w163463 (w067924 M' u' M u)).trans (w810138.w645496.T.w798397 _ _))) _ sp).eq, (neg_le_abs _).trans
      ((w403997 fun p => w757164 (w757164 (w757164 j (N := Mᵀ) fun p q => u.2 q p) j) u.2 p p).trans (Int.ofNat_le.2 ?_))⟩, sp⟩
  have : A 12 R ≤ A 12 R := le_rfl
  exact by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495
end w399838.w651187
