import P.M04220

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 NumberField

variable {A : v166225} {ℓ : Nat.Primes}

private def w995931 (A : v166225) (ℓ : Nat.Primes) (a : A.v129527) (i : ℕ) : (A.v132842 ℓ).T.tov747052.Sub Unit :=
  A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ i) (A.v132842 ℓ).T.o

private theorem w296820 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.v129527) {S S' : (A.v132842 ℓ).T.tov747052.Sub ι}
    (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  have e := A.B.op_sup ℓ t S S'
  rw [sup_eq_right.2 h] at e
  rw [e]
  exact le_sup_left

private theorem w347604 (S : A.M.Sub Unit) : A.B.w199037 ℓ S ≤ (A.v132842 ℓ).T.o := by
  rw [A.B.w922226, ← (A.v132842 ℓ).w557385]
  exact (A.v132842 ℓ).w199037.mono le_top

private theorem w927279 (b c : A.v129527) :
    (Matrix.of fun _ _ : Unit => b) * (Matrix.of fun _ _ : Unit => c) = Matrix.of fun _ _ : Unit => b * c := by
  ext
  simp [Matrix.mul_apply]

private theorem w003915 (c : A.v129527) :
    v341367 (Matrix.of fun _ _ : Unit => c) = (c : A.F) • (1 : Matrix Unit Unit A.F) := by
  ext
  simp [v341367]

private theorem w314277 (c : A.v129527) (S : A.M.Sub Unit) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.w199037 ℓ S) ≤ A.B.w199037 ℓ S := by
  refine (A.B.w432884 ℓ _ S).trans ((A.B.w199037 ℓ).mono ?_)
  rw [w003915]
  exact (v747052.Sub.w605169 _ _ S).trans_eq (v747052.Sub.v117787 S)

private theorem w741439 (c : A.v129527) : A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.v132842 ℓ).T.o ≤ (A.v132842 ℓ).T.o := by
  have h := w314277 (ℓ := ℓ) c ⊤
  rwa [A.B.w922226, (A.v132842 ℓ).w557385] at h

private theorem w423734 (a : A.v129527) {i j : ℕ} (h : i ≤ j) : w995931 A ℓ a j ≤ w995931 A ℓ a i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [w995931, w995931, pow_add, ← w927279, A.B.op_mul]
  exact w296820 _ (w741439 _)

private theorem w240426 (a : A.v129527) {Z : ℕ → A.M.Sub Unit} (w512847 : Monotone Z) {i r : ℕ} (hi : i < r) :
    w444442 A ℓ a Z r ≤ A.B.w199037 ℓ (Z i) ⊔ w995931 A ℓ a (i + 1) := by
  refine sup_le (Finset.sup_le fun j _ => ?_) (le_sup_of_le_right (w423734 a hi))
  rcases le_or_gt j i with hj | hj
  · exact le_sup_of_le_left ((w314277 _ _).trans ((A.B.w199037 ℓ).mono (w512847 hj)))
  · exact le_sup_of_le_right ((w296820 _ (w347604 _)).trans (w423734 a hj))

private theorem w975803 (a : A.v129527) (n : ℕ) :
    (padicValInt ℓ (Algebra.norm ℤ (a ^ n)) : ℝ) = n * padicValInt ℓ (Algebra.norm ℤ a) := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  rw [map_pow, padicValInt, padicValInt, Int.natAbs_pow, padicValNat.pow, Nat.cast_mul]

private theorem w228696 (a : A.v129527) (ha : a ≠ 0) (S : A.M.Sub Unit) (i : ℕ) :
    (A.v132842 ℓ).T.rel (A.B.w199037 ℓ S ⊓ w995931 A ℓ a i) (w995931 A ℓ a (i + 1)) =
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim * w322504.w553964 S) := by
  set c : ℝ := padicValInt ℓ (Algebra.norm ℤ a) / A.dim * w322504.w553964 S
  have hc : 0 ≤ c := mul_nonneg (div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.w943592)) (w322504.w847496 S)
  have scalar : ∀ n : ℕ, (A.v132842 ℓ).T.rel (A.B.w199037 ℓ S) (w995931 A ℓ a n) = ENNReal.ofReal (n * c) := by
    intro n
    rw [w995931, A.B.w455992 ℓ (a ^ n) S (pow_ne_zero n ha), w975803 a n]
    simp only [c, v166225.dim]
    ring_nf
  have hle : w995931 A ℓ a (i + 1) ≤ w995931 A ℓ a i := w423734 a (Nat.le_succ i)
  have key := (A.v132842 ℓ).T.rel_add (A := A.B.w199037 ℓ S) (inf_le_inf_left _ hle) inf_le_left
  have e : A.B.w199037 ℓ S ⊓ w995931 A ℓ a i ⊓ w995931 A ℓ a (i + 1) =
      A.B.w199037 ℓ S ⊓ w995931 A ℓ a (i + 1) := by
    rw [inf_assoc, inf_eq_right.2 hle]
  rw [(A.v132842 ℓ).T.w961613, (A.v132842 ℓ).T.w961613, ← e, (A.v132842 ℓ).T.w961613, scalar, scalar, Nat.cast_succ, add_one_mul,
    ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hc) hc] at key
  exact ((ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 key).symm

private theorem w898155 (a : A.v129527) (ha : a ≠ 0) (Z : ℕ → A.M.Sub Unit) (i : ℕ) (U : A.M.Sub Unit) :
    ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim * max (w322504.w553964 U - w322504.w553964 (Z i)) 0) ≤
      (A.v132842 ℓ).T.rel (A.B.w199037 ℓ U ⊓ w995931 A ℓ a i)
        (A.B.w199037 ℓ (Z i) ⊔ w995931 A ℓ a (i + 1)) := by
  set P := A.B.w199037 ℓ U ⊓ w995931 A ℓ a i
  set Y := A.B.w199037 ℓ (Z i)
  set C := w995931 A ℓ a (i + 1)
  have w573381 : 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / A.dim := div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.w943592)
  have hC : C ≤ w995931 A ℓ a i := w423734 a (Nat.le_succ i)
  have w881442 := (A.v132842 ℓ).T.w668624 P (Y ⊓ w995931 A ℓ a i ⊔ C) C
  rw [(A.v132842 ℓ).T.w899563, w228696 a ha U i, w228696 a ha (Z i) i] at w881442
  have w245098 : Y ⊓ w995931 A ℓ a i ⊔ C = (Y ⊔ C) ⊓ w995931 A ℓ a i := by
    rw [sup_comm, ← sup_inf_assoc_of_le _ hC, sup_comm C]
  have hP : (A.v132842 ℓ).T.rel P (Y ⊓ w995931 A ℓ a i ⊔ C) = (A.v132842 ℓ).T.rel P (Y ⊔ C) := by
    refine (A.v132842 ℓ).T.v518576 ?_
    rw [w245098, inf_comm (Y ⊔ C), ← inf_assoc, inf_eq_left.2 (inf_le_right : P ≤ w995931 A ℓ a i)]
  rw [hP] at w881442
  refine le_trans ?_ (tsub_le_iff_right.2 w881442)
  rw [← ENNReal.ofReal_sub _ (mul_nonneg w573381 (w322504.w847496 _))]
  rcases le_total (w322504.w553964 U - w322504.w553964 (Z i)) 0 with h | h
  · simp [max_eq_right h]
  · rw [max_eq_left h, mul_sub]

theorem w569488 : w914001 := by
  intro A ℓ a Z r U ha w512847
  set X := w444442 A ℓ a Z r
  set V := A.B.w199037 ℓ U
  set W : ℕ → (A.v132842 ℓ).T.tov747052.Sub Unit := fun i => V ⊓ (X ⊔ w995931 A ℓ a i)
  have anti : ∀ {i j}, i ≤ j → W j ≤ W i := fun h => inf_le_inf_left _ (sup_le_sup_left (w423734 a h) _)
  have chain : ∀ n, (A.v132842 ℓ).T.rel (W 0) (W n) = ∑ i ∈ Finset.range n, (A.v132842 ℓ).T.rel (W i) (W (i + 1)) := by
    intro n
    induction n with
    | zero => simp [(A.v132842 ℓ).T.w644840 le_rfl]
    | succ n ih => rw [Finset.sum_range_succ, ← ih, (A.v132842 ℓ).T.rel_add (anti (Nat.le_succ n)) (anti (Nat.zero_le n))]
  have step : ∀ i < r, ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim * max (w322504.w553964 U - w322504.w553964 (Z i)) 0) ≤
      (A.v132842 ℓ).T.rel (W i) (W (i + 1)) := by
    intro i hi
    have hle : X ⊔ w995931 A ℓ a (i + 1) ≤ X ⊔ w995931 A ℓ a i :=
      sup_le_sup_left (w423734 a (Nat.le_succ i)) _
    have e : W (i + 1) = W i ⊓ (X ⊔ w995931 A ℓ a (i + 1)) := by
      simp only [W]
      rw [inf_assoc, inf_eq_right.2 hle]
    rw [e, (A.v132842 ℓ).T.w961613]
    refine (w898155 a ha Z i U).trans ((A.v132842 ℓ).T.v287395 (inf_le_inf_left _ le_sup_right) ?_)
    exact sup_le (w240426 a w512847 hi) le_sup_right
  have last : W r = V ⊓ X := by
    simp only [W]
    have h : w995931 A ℓ a r ≤ X := le_sup_right
    rw [sup_eq_left.2 h]
  have top : (A.v132842 ℓ).T.rel (W 0) (W r) = (A.v132842 ℓ).T.rel (W 0) X := by
    refine (A.v132842 ℓ).T.v518576 ?_
    rw [last, ← inf_assoc, inf_eq_left.2 (inf_le_left : W 0 ≤ V)]
  have w573381 : 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / A.dim :=
    div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.w943592)
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg w573381 (le_max_right _ _)]
  calc _ ≤ ∑ i ∈ Finset.range r, (A.v132842 ℓ).T.rel (W i) (W (i + 1)) :=
        Finset.sum_le_sum fun i hi => step i (Finset.mem_range.1 hi)
    _ = (A.v132842 ℓ).T.rel (W 0) X := (chain r).symm.trans top
    _ ≤ _ := (A.v132842 ℓ).T.w473026 inf_le_left X

end w439130.w906888.w682013.v992012
