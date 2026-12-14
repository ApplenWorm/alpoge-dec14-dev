module

public import P.M10891
public import P.M54162
public import P.M44294
public import P.M02088
public import P.M26687
public import P.M65960
public import P.M85652

@[expose] public section

noncomputable section
open Polynomial
namespace w883580.Field.v640539
open w357961
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : v640539 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem w853821 {a : O} (ha : a ≠ 0) : ∀ k : ℕ, B.val (a ^ k) = k * B.val a
  | 0 => by
    have h := B.v939105 (a := 1) (b := 1) one_ne_zero one_ne_zero
    simp only [mul_one] at h
    simp only [pow_zero, zero_mul]
    omega
  | k + 1 => by
    rw [pow_succ, B.v939105 (pow_ne_zero k ha) ha, w853821 ha k]
    ring

theorem w596579 (S : B.T.Sub ι) : B.v847465 (0 : Matrix κ ι O) S = ⊥ := by
  show B.iso κ _ = ⊥
  rw [v747052.Sub.w679744, map_bot]

open Classical in
def w760581 {R : Type} [CommRing R] {J : Type} (j : J) : Matrix Unit J R :=
  fun _ i => if i = j then 1 else 0

omit [CharZero 𝔽] [IsDomain O] in
theorem w141779 {n : ℕ} (j : Fin n) : toF (𝔽 := 𝔽) (w760581 (R := O) j) = w760581 j := by
  ext k i
  simp only [toF, Matrix.map_apply, w760581]
  split_ifs <;> simp

omit [CharZero 𝔽] [IsDomain O] in
theorem w400879 (n : ℕ) : toF (𝔽 := 𝔽) (w904492.w165934 (X : O[X]) n n) = w904492.w165934 (X : 𝔽[X]) n n := by
  ext r i
  simp only [toF, Matrix.map_apply, w904492.w165934, ← pow_succ', Polynomial.coeff_X_pow]
  split_ifs <;> simp

theorem w556850 (a : O) (n : ℕ) : w904492.w781849 (a, 1) n =
    ∑ j : Fin n, a ^ (j : ℕ) • (w760581 j : Matrix Unit (Fin n) O) := by
  ext k i
  rw [Matrix.sum_apply, Finset.sum_eq_single i]
  · simp [w760581, w904492.w781849]
  · intro b _ hb
    simp [w760581, Ne.symm hb]
  · simp

theorem w340719 {a : O} (ha : a ≠ 0) {n : ℕ} {U : ℕ → M.Sub Unit} {N : B.T.Sub Unit}
    (hN : ∀ i : ℕ, B.T.w857491 ((i * B.val a : ℕ) : ℝ) (B.w199037 (U i)) ≤ N) {Y : B.T.Sub (Fin n)}
    (hY : ∀ j : Fin n, B.v847465 (w760581 j) Y ≤ B.w199037 (U j)) : B.v847465 (w904492.w781849 (a, 1) n) Y ≤ N := by
  classical
  rw [w556850]
  refine Finset.sum_induction _ (fun t => B.v847465 t Y ≤ N) ?_ ?_ ?_
  · intro t t' h h'
    exact (B.w035592 t t' Y).trans (sup_le h h')
  · rw [w596579]
    exact bot_le
  · intro j _
    have hmul : B.v847465 (a ^ (j : ℕ) • (w760581 j : Matrix Unit (Fin n) O)) Y =
        B.v847465 (a ^ (j : ℕ) • (1 : Matrix Unit Unit O)) (B.v847465 (w760581 j) Y) := by
      rw [B.w560156, Matrix.smul_mul, Matrix.one_mul]
    rw [hmul]
    calc _ ≤ B.v847465 (a ^ (j : ℕ) • (1 : Matrix Unit Unit O)) (B.w199037 (U j)) :=
          (B.w967652 _).monotone_l (hY j)
      _ = B.T.w857491 (B.val (a ^ (j : ℕ)) : ℝ) (B.w199037 (U j)) :=
          B.scalar _ (pow_ne_zero _ ha) _ (B.w087250 _).1.1
      _ ≤ N := by
          rw [B.w853821 ha]
          exact hN j

omit [IsDomain O] in
theorem w529055 (a : O) (n : ℕ) (k : Unit) (i : Fin n) :
    a ^ n ∣ (w904492.w781849 (a, 1) n * (a • (1 : Matrix (Fin n) (Fin n) O) - w904492.w165934 (X : O[X]) n n)) k i -
      (0 : Matrix Unit (Fin n) O) k i := by
  have hs : (w904492.w781849 (a, 1) n * w904492.w165934 (X : O[X]) n n) k i =
      ∑ r : Fin n, if (r : ℕ) = i + 1 then a ^ (r : ℕ) else 0 := by
    simp only [Matrix.mul_apply, w904492.w781849, w904492.w165934, ← pow_succ', Polynomial.coeff_X_pow]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> simp
  rw [Matrix.mul_sub, Matrix.sub_apply, hs, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply]
  simp only [w904492.w781849, one_pow, mul_one, smul_eq_mul, Matrix.zero_apply, sub_zero]
  by_cases h : (i : ℕ) + 1 < n
  · rw [Finset.sum_eq_single (⟨(i : ℕ) + 1, h⟩ : Fin n)
      (fun b _ hb => by
        split_ifs with h'
        · exact absurd (Fin.ext h') hb
        · rfl) (fun h' => absurd (Finset.mem_univ _) h')]
    simp only [ite_true, pow_succ]
    rw [mul_comm, sub_self]
    exact dvd_zero _
  · rw [Finset.sum_eq_zero fun r _ => by
      split_ifs with h'
      · omega
      · rfl]
    have hn : a ^ n = a * a ^ (i : ℕ) := (congrArg (fun m => a ^ m) (by omega : n = (i : ℕ) + 1)).trans (pow_succ' a _)
    rw [sub_zero, hn]

theorem w435236 {a : O} (ha : a ≠ 0) {n : ℕ} {U : ℕ → M.Sub Unit} (top : U n = ⊤)
    {N : B.T.Sub Unit} (hN : ∀ i : ℕ, B.T.w857491 ((i * B.val a : ℕ) : ℝ) (B.w199037 (U i)) ≤ N)
    {H : M.Sub (Fin n)} (w800729 : H.map (w904492.w165934 (X : 𝔽[X]) n n) ≤ H) (i : ℕ) :
    B.T.w857491 (B.val a : ℝ) (B.w199037 (H ⊓ w904492.w264436 fun j : Fin n => U (j + (i + 1)))) ≤
      B.w199037 (H ⊓ w904492.w264436 fun j : Fin n => U (j + i)) ⊔ B.w073250 (w904492.w781849 (a, 1) n) N := by
  classical
  have hS := (B.w087250 (H ⊓ w904492.w264436 fun j : Fin n => U (j + (i + 1)))).1
  have w890153 : B.v847465 (a • (1 : Matrix (Fin n) (Fin n) O)) (B.w199037 (H ⊓ w904492.w264436 fun j : Fin n => U (j + (i + 1))))
      = B.T.w857491 (B.val a : ℝ) (B.w199037 (H ⊓ w904492.w264436 fun j : Fin n => U (j + (i + 1)))) := B.scalar a ha _ hS.1
  rw [← w890153]
  have hsplit : a • (1 : Matrix (Fin n) (Fin n) O) = w904492.w165934 (X : O[X]) n n +
      (a • (1 : Matrix (Fin n) (Fin n) O) - w904492.w165934 (X : O[X]) n n) := by abel
  rw [hsplit]
  refine (B.w035592 _ _ _).trans (sup_le_sup ?_ ?_)
  · refine le_trans (B.w536965 _ _) (B.w199037.monotone ?_)
    rw [w400879]
    refine le_inf ((v747052.Sub.v146988 _ inf_le_left).trans w800729) ?_
    exact (v747052.Sub.v146988 _ inf_le_right).trans (w645948.w007450 U n i)
  · refine (B.w967652 (w904492.w781849 (a, 1) n)).le_u ?_
    rw [B.w560156]
    refine (B.w703232 (pow_ne_zero n ha) (w529055 a n) hS.1 hS.2.1).trans ?_
    rw [w596579, bot_sup_eq, B.w853821 ha, ← B.w557385, ← top]
    exact hN n

theorem w062021 {a : O} (ha : a ≠ 0) {n : ℕ} {U : ℕ → M.Sub Unit} (mono : Monotone U) (top : U n = ⊤)
    {N : B.T.Sub Unit} (hN : ∀ i : ℕ, B.T.w857491 ((i * B.val a : ℕ) : ℝ) (B.w199037 (U i)) ≤ N)
    {H : M.Sub (Fin n)} (w800729 : H.map (w904492.w165934 (X : 𝔽[X]) n n) ≤ H) :
    B.T.rel (B.v847465 (w904492.w781849 (a, 1) n) (B.w199037 H)) N +
      ENNReal.ofReal (B.val a * w322504.w553964 (H ⊓ w904492.w264436 fun j : Fin n => U j)) ≤
      ENNReal.ofReal (B.val a * w322504.w553964 H) := by
  classical
  obtain ⟨F, hF⟩ : ∃ F : ℕ → M.Sub (Fin n), ∀ i, F i = H ⊓ w904492.w264436 fun j : Fin n => U (j + i) :=
    ⟨_, fun _ => rfl⟩
  have pure : ∀ i, B.T.v229830 (B.w199037 (F i)) := fun i => (B.w087250 _).1
  have mono' : ∀ i, B.w199037 (F i) ≤ B.w199037 (F (i + 1)) := fun i => by
    rw [hF, hF]
    exact B.w199037.monotone (inf_le_inf_left _ (w904492.w096462 fun j => mono (by omega)))
  have h₀ : B.w199037 (F 0) ≤ B.w073250 (w904492.w781849 (a, 1) n) N := by
    refine (B.w967652 _).le_u (B.w340719 ha hN fun j => (B.w967652 _).l_le ?_)
    have hle : F 0 ≤ ⊤ ⊓ (U j).v663963 (toF (w760581 (R := O) j)) := by
      rw [w141779, top_inf_eq, hF]
      refine inf_le_right.trans ?_
      simp only [w904492.w264436, add_zero]
      exact iInf_le (fun j' : Fin n => (U j').v663963 (w760581 (R := 𝔽) j')) j
    exact (B.w199037.monotone hle).trans ((B.w373948 _ _ _).le.trans inf_le_right)
  have step : ∀ i, B.T.w857491 (B.val a : ℝ) (B.w199037 (F (i + 1))) ≤ B.w199037 (F i) ⊔ B.w073250 (w904492.w781849 (a, 1) n) N :=
    fun i => by
      rw [hF, hF]
      exact B.w435236 ha top hN w800729 i
  have hc := w645948.w601561 pure mono' h₀ (Nat.cast_nonneg _) step n
  have hFn : F n = H := by
    rw [hF]
    have hU : (fun j : Fin n => U (j + n)) = fun _ => ⊤ :=
      funext fun j => top_le_iff.mp (by rw [← top]; exact mono (by omega))
    rw [hU, w904492.w800802, inf_top_eq]
  have hF0 : F 0 = H ⊓ w904492.w264436 fun j : Fin n => U j := by simp [hF]
  rw [hFn, hF0, (B.w087250 _).2, (B.w087250 _).2] at hc
  have e : B.T.rel (B.v847465 (w904492.w781849 (a, 1) n) (B.w199037 H)) N =
      B.T.rel (B.w199037 H) (B.w073250 (w904492.w781849 (a, 1) n) N) := by
    rw [← B.w757520]
    exact (w924590.w899563 _ _ _).symm
  rw [e]
  exact hc

end w883580.Field.v640539
