import P.M90018

set_option autoImplicit false
noncomputable section
namespace w872523.P.v893965
open Matrix Polynomial
open Fintype (card)

section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def box (X : ℕ) : Finset (Matrix κ ι ℤ) :=
  Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.Icc (-(X : ℤ)) X

theorem v936090 {X : ℕ} {a : Matrix κ ι ℤ} : a ∈ box X ↔ ∀ i j, |a i j| ≤ X := by
  have h : ∀ b : κ → ι → ℤ, b ∈ (Fintype.piFinset fun _ : κ => Fintype.piFinset fun _ : ι =>
      Finset.Icc (-(X : ℤ)) X) ↔ ∀ i j, |b i j| ≤ X := by
    intro b
    simp only [Fintype.mem_piFinset, Finset.mem_Icc, abs_le]
  exact h a

theorem v410400 (X : ℕ) : (box X : Finset (Matrix κ ι ℤ)).card = (2 * X + 1) ^ (card ι * card κ) := by
  have e : (box X : Finset (Matrix κ ι ℤ)).card =
      (Fintype.piFinset fun _ : κ => Fintype.piFinset fun _ : ι => Finset.Icc (-(X : ℤ)) X).card := rfl
  rw [e, Fintype.card_piFinset]
  simp only [Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ]
  rw [← pow_mul]
  congr 1
  omega

omit [DecidableEq ι] [DecidableEq κ] in
theorem rep (F : Finset (Matrix κ ι ℤ)) {v : Matrix κ ι ℤ}
    (w573381 : v ∈ AddSubgroup.closure (F : Set (Matrix κ ι ℤ))) : ∃ c : Matrix κ ι ℤ → ℤ, v = ∑ s ∈ F, c s • s := by
  induction w573381 using AddSubgroup.closure_induction with
  | mem x hx => exact ⟨fun s => if s = x then 1 else 0, by simp [ite_smul, Finset.mem_coe.1 hx]⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨d, rfl⟩ := hy
    exact ⟨c + d, by simp [add_smul, Finset.sum_add_distrib]⟩
  | neg x _ hx =>
    obtain ⟨c, rfl⟩ := hx
    exact ⟨-c, by simp [neg_smul, Finset.sum_neg_distrib]⟩

omit [DecidableEq κ] in
theorem w281941 (f : Matrix ι κ ℤ) (F : Finset (Matrix κ ι ℤ)) (t : Matrix κ ι ℤ → ℤ) (s₀ : Matrix κ ι ℤ)
    (ht : (f * ∑ s ∈ F, t s • s).det ≠ 0) :
    ∃ x : ℤ, 0 ≤ x ∧ x ≤ card ι ∧ (f * ∑ s ∈ F, Function.update t s₀ x s • s).det ≠ 0 := by
  obtain ⟨A, B, hg⟩ : ∃ A B : Matrix κ ι ℤ, ∀ x : ℤ, ∑ s ∈ F, Function.update t s₀ x s • s = x • A + B := by
    refine ⟨∑ s ∈ F, (if s = s₀ then (1 : ℤ) else 0) • s, ∑ s ∈ F, (if s = s₀ then (0 : ℤ) else t s) • s, fun x => ?_⟩
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : s = s₀ <;> simp [h]
  have w000881 : ∀ x : ℤ, (det ((X : ℤ[X]) • (f * A).map C + (f * B).map C)).eval x =
      (f * ∑ s ∈ F, Function.update t s₀ x s • s).det := by
    intro x
    rw [hg, Matrix.mul_add, Matrix.mul_smul, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  have hP : det ((X : ℤ[X]) • (f * A).map C + (f * B).map C) ≠ 0 := by
    intro h0
    apply ht
    have := w000881 (t s₀)
    rw [h0, Polynomial.eval_zero, Function.update_eq_self] at this
    exact this.symm
  by_contra hno
  apply hP
  refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun i : Fin (card ι + 1) => ((i : ℕ) : ℤ))
    (fun i j hij => Fin.ext (by simpa using hij)) (fun i => ?_) ?_
  · rw [w000881]
    by_contra w713276
    exact hno ⟨_, by positivity, by have := i.isLt; omega, w713276⟩
  · exact (Polynomial.natDegree_det_X_add_C_le _ _).trans_lt (by simp)

omit [DecidableEq κ] in
theorem w623496 (f : Matrix ι κ ℤ) (F : Finset (Matrix κ ι ℤ)) (c : Matrix κ ι ℤ → ℤ)
    (hc : (f * ∑ s ∈ F, c s • s).det ≠ 0) (G : Finset (Matrix κ ι ℤ)) :
    ∃ t : Matrix κ ι ℤ → ℤ, (f * ∑ s ∈ F, t s • s).det ≠ 0 ∧ ∀ s ∈ G, 0 ≤ t s ∧ t s ≤ card ι := by
  refine Finset.induction_on G ⟨c, hc, by simp⟩ ?_
  intro s G _ ih
  obtain ⟨t, ht, w449538⟩ := ih
  obtain ⟨x, hx0, hx1, hx⟩ := w281941 f F t s ht
  refine ⟨Function.update t s x, hx, fun s' hs' => ?_⟩
  by_cases e : s' = s
  · subst e
    simp [hx0, hx1]
  · rw [Function.update_of_ne e]
    exact w449538 s' ((Finset.mem_insert.1 hs').resolve_left e)

theorem v315885 {Y : ℤ} (hY : 2 ≤ Y) (k : ℕ) : (k : ℤ) ≤ Y ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (1 : ℤ) ≤ Y ^ k := one_le_pow₀ (by linarith)
    rw [pow_succ]
    push_cast
    nlinarith

theorem w684874 {Y : ℤ} (hY : 2 ≤ Y) {k R : ℕ} (h : k ≤ R) : (k : ℤ) ≤ Y ^ R :=
  (v315885 hY k).trans (pow_le_pow_right₀ (by linarith) h)

theorem w954770 {α β γ : Type} [Fintype β] (A : Matrix α β ℤ) (B : Matrix β γ ℤ) {x y : ℤ}
    (hA : ∀ i j, |A i j| ≤ x) (hB : ∀ i j, |B i j| ≤ y) (i : α) (k : γ) :
    |(A * B) i k| ≤ card β * (x * y) := by
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (x * y) fun j _ => ?_).trans
    (by simp))
  rw [abs_mul]
  exact mul_le_mul (hA i j) (hB j k) (abs_nonneg _) ((abs_nonneg _).trans (hA i j))

theorem w599211 (M : Matrix ι ι ℤ) {x : ℤ} (hx : ∀ i j, |M i j| ≤ x) :
    |M.det| ≤ (card ι).factorial * x ^ card ι := by
  have := Matrix.det_le (A := M) (abv := AbsoluteValue.abs) (x := x) (fun i j => by simp only [AbsoluteValue.abs_apply]; exact hx i j)
  simpa [nsmul_eq_mul] using this

theorem w886662 (M : Matrix ι ι ℤ) {x : ℤ} (h1 : 1 ≤ x) (hx : ∀ i j, |M i j| ≤ x) (i j : ι) :
    |M.adjugate i j| ≤ (card ι).factorial * x ^ card ι := by
  rw [Matrix.adjugate_apply]
  refine w599211 _ fun k l => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · have : |(Pi.single i (1 : ℤ) : ι → ℤ) l| ≤ 1 := by
      rw [Pi.single_apply]
      split_ifs <;> simp
    exact this.trans h1
  · exact hx k l
end

theorem w891010 (R : ℕ) : R + (R * R + (R + ((2 * R * R + R + 1) + (2 * R * R + R + 1))) * R) + (2 * R * R + R + 1)
    ≤ 6 * (R + 1) ^ 3 := by
  nlinarith [Nat.zero_le (R * R * R), Nat.zero_le (R * R), Nat.zero_le R]

theorem w364558 {R : ℕ} (hR : w299695.w524132 R) : 6 * (R + 1) ^ 3 ≤ w299695.E 1 R :=
  w299695.w938564 hR ((w299695.Le.mul (w299695.Le.v952775 : w299695.Le 3 R 6)
    (w299695.Le.pow (w299695.Le.add (w299695.Le.v570375 le_rfl : w299695.Le 0 R R) (w299695.Le.v952775 : w299695.Le 0 R 1))
      (w299695.Le.v952775 : w299695.Le 1 R 3))).mono)

theorem v044035 : w872523.w802107 := by
  classical
  intro ι κ _ _ _ _ R X U hR hcard hS hex
  obtain ⟨a0, w359585, δ0, w076145⟩ := hex
  have w627319 : 0 < δ0 ∧ ∃ a' : Matrix ι κ ℤ, a' * a0 = δ0 • 1 := w076145
  obtain ⟨w522544, f, hf⟩ := w627319
  have hn : card ι ≤ R := by omega
  have hm : card κ ≤ R := by omega
  have w966046 : (0 : ℤ) ≤ X := Nat.cast_nonneg X
  have w722820 : (1 : ℤ) ≤ X + 2 := by linarith
  have w594193 : (2 : ℤ) ≤ X + 2 := by linarith
  obtain ⟨T, hTU, w018205, w005232, w236722⟩ : ∃ T : Finset (Matrix κ ι ℤ), (∀ s ∈ T, s ∈ U) ∧ (∀ s ∈ T, ∀ i j, |s i j| ≤ X) ∧
      a0 ∈ AddSubgroup.closure (T : Set (Matrix κ ι ℤ)) ∧ T.card ≤ (2 * X + 1) ^ (card ι * card κ) := by
    refine ⟨(box X).filter (· ∈ U), fun s hs => (Finset.mem_filter.1 hs).2,
      fun s hs => v936090.1 (Finset.mem_filter.1 hs).1, ?_, (Finset.card_filter_le _ _).trans (v410400 X).le⟩
    have hS' : a0 ∈ AddSubgroup.closure {a ∈ (U : Set (Matrix κ ι ℤ)) | ∀ i j, |a i j| ≤ X} := hS w359585
    refine AddSubgroup.closure_mono (fun s hs => ?_) hS'
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨v936090.2 hs.2, hs.1⟩)
  obtain ⟨c, hc⟩ := rep T w005232
  have hc0 : (f * ∑ s ∈ T, c s • s).det ≠ 0 := by
    rw [← hc, hf, ← Nat.cast_smul_eq_nsmul ℤ, det_smul, det_one, mul_one]
    exact pow_ne_zero _ (by exact_mod_cast w522544.ne')
  obtain ⟨a, haU, w741467, w913887⟩ : ∃ a ∈ U, (f * a).det ≠ 0 ∧ ∀ i j, |a i j| ≤ (T.card : ℤ) * (card ι * X) := by
    obtain ⟨t, ht, htT⟩ := w623496 f T c hc0 T
    refine ⟨∑ s ∈ T, t s • s, U.sum_mem fun s hs => U.zsmul_mem (hTU s hs) _, ht, fun i j => ?_⟩
    rw [Matrix.sum_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((card ι : ℤ) * X)
      fun s hs => ?_).trans (by simp))
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul]
    have h1 := htT s hs
    exact mul_le_mul (by rw [abs_of_nonneg h1.1]; exact h1.2) (w018205 s hs i j) (abs_nonneg _) (by positivity)
  have hinj : ∀ v : ι → ℤ, a *ᵥ v = 0 → v = 0 := by
    intro v w573381
    by_contra w713276
    exact w741467 (exists_mulVec_eq_zero_iff.1 ⟨v, w713276, by rw [← mulVec_mulVec, w573381, mulVec_zero]⟩)
  have hD : (aᵀ * a).det ≠ 0 := by
    intro h0
    obtain ⟨v, w961853, w573381⟩ := exists_mulVec_eq_zero_iff.2 h0
    apply w961853
    apply hinj
    have e : v ⬝ᵥ ((aᵀ * a) *ᵥ v) = 0 := by rw [w573381, dotProduct_zero]
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at e
    exact dotProduct_self_eq_zero.1 e
  obtain ⟨σ, hσ, w404064⟩ : ∃ σ : ℤ, |σ| = 1 ∧ σ * (aᵀ * a).det = ((aᵀ * a).det.natAbs : ℤ) := by
    rcases lt_or_gt_of_ne hD with h | h
    · exact ⟨-1, by simp, by rw [Int.natCast_natAbs, abs_of_neg h]; ring⟩
    · exact ⟨1, by simp, by rw [Int.natCast_natAbs, abs_of_pos h]; ring⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = 2 * R * R + R + 1 := ⟨_, rfl⟩
  have w981415 : (card ι : ℤ) ≤ (X + 2 : ℤ) ^ R := w684874 w594193 hn
  have w904298 : (card κ : ℤ) ≤ (X + 2 : ℤ) ^ R := w684874 w594193 hm
  have hXY : (X : ℤ) ≤ (X + 2 : ℤ) ^ 1 := by rw [pow_one]; linarith
  have hT' : (T.card : ℤ) ≤ (X + 2 : ℤ) ^ (2 * R * R) := by
    have h1 : (T.card : ℤ) ≤ ((2 * X + 1 : ℕ) : ℤ) ^ (card ι * card κ) := by exact_mod_cast w236722
    refine h1.trans ?_
    calc ((2 * X + 1 : ℕ) : ℤ) ^ (card ι * card κ) ≤ ((X + 2 : ℤ) ^ 2) ^ (card ι * card κ) := by
          gcongr
          push_cast
          nlinarith
      _ = (X + 2 : ℤ) ^ (2 * (card ι * card κ)) := by rw [← pow_mul]
      _ ≤ (X + 2 : ℤ) ^ (2 * R * R) := pow_le_pow_right₀ w722820
          (by rw [mul_assoc 2 R R]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul hn hm))
  have hA : ∀ i j, |a i j| ≤ (X + 2 : ℤ) ^ b := fun i j => by
    refine (w913887 i j).trans ?_
    calc (T.card : ℤ) * (card ι * X) ≤ (X + 2 : ℤ) ^ (2 * R * R) * ((X + 2 : ℤ) ^ R * (X + 2 : ℤ) ^ 1) := by
          gcongr
      _ = (X + 2 : ℤ) ^ b := by rw [hb]; ring
  have hG : ∀ i j, |(aᵀ * a) i j| ≤ (X + 2 : ℤ) ^ (R + (b + b)) := fun i j => by
    refine (w954770 aᵀ a (fun i j => hA j i) hA i j).trans ?_
    calc (card κ : ℤ) * ((X + 2 : ℤ) ^ b * (X + 2 : ℤ) ^ b)
        ≤ (X + 2 : ℤ) ^ R * ((X + 2 : ℤ) ^ b * (X + 2 : ℤ) ^ b) := by gcongr
      _ = (X + 2 : ℤ) ^ (R + (b + b)) := by ring
  have hfac : ((card ι).factorial : ℤ) ≤ (X + 2 : ℤ) ^ (R * R) := by
    calc ((card ι).factorial : ℤ) ≤ (card ι : ℤ) ^ card ι := by exact_mod_cast (card ι).factorial_le_pow
      _ ≤ ((X + 2 : ℤ) ^ R) ^ card ι := by gcongr
      _ ≤ ((X + 2 : ℤ) ^ R) ^ R := pow_le_pow_right₀ (one_le_pow₀ w722820) hn
      _ = (X + 2 : ℤ) ^ (R * R) := by rw [← pow_mul]
  have w619423 : ((card ι).factorial : ℤ) * ((X + 2 : ℤ) ^ (R + (b + b))) ^ card ι
      ≤ (X + 2 : ℤ) ^ (R * R + (R + (b + b)) * R) := by
    calc ((card ι).factorial : ℤ) * ((X + 2 : ℤ) ^ (R + (b + b))) ^ card ι
        ≤ (X + 2 : ℤ) ^ (R * R) * ((X + 2 : ℤ) ^ (R + (b + b))) ^ R :=
          mul_le_mul hfac (pow_le_pow_right₀ (one_le_pow₀ w722820) hn) (by positivity) (by positivity)
      _ = (X + 2 : ℤ) ^ (R * R + (R + (b + b)) * R) := by ring
  have w826361 : |(aᵀ * a).det| ≤ (X + 2 : ℤ) ^ (R * R + (R + (b + b)) * R) := (w599211 _ hG).trans w619423
  have hadj : ∀ i j, |(aᵀ * a).adjugate i j| ≤ (X + 2 : ℤ) ^ (R * R + (R + (b + b)) * R) :=
    fun i j => (w886662 _ (one_le_pow₀ w722820) hG i j).trans w619423
  have hE : R + (R * R + (R + (b + b)) * R) + b ≤ w299695.E 1 R := by
    rw [hb]
    exact (w891010 R).trans (w364558 hR)
  have w683248 : ∀ k, k ≤ R + (R * R + (R + (b + b)) * R) + b → (X + 2 : ℤ) ^ k ≤ ((w857491 1 R X : ℕ) : ℤ) :=
    fun k hk => by
      rw [w857491]
      push_cast
      exact pow_le_pow_right₀ w722820 (hk.trans hE)
  refine ⟨a, haU, (aᵀ * a).det.natAbs, ?_, σ • ((aᵀ * a).adjugate * aᵀ), Int.natAbs_pos.2 hD, ?_,
    fun i j => ⟨?_, ?_⟩⟩
  · apply (Nat.cast_le (α := ℤ)).1
    rw [Int.natCast_natAbs]
    exact w826361.trans (w683248 _ (by omega))
  · rw [Matrix.smul_mul, Matrix.mul_assoc, adjugate_mul, smul_smul, w404064, Nat.cast_smul_eq_nsmul]
  · exact (hA i j).trans (w683248 _ (by omega))
  · rw [Matrix.smul_apply, smul_eq_mul, abs_mul, hσ, one_mul]
    refine (w954770 _ aᵀ hadj (fun i j => hA j i) j i).trans ?_
    calc (card ι : ℤ) * ((X + 2 : ℤ) ^ (R * R + (R + (b + b)) * R) * (X + 2 : ℤ) ^ b)
        ≤ (X + 2 : ℤ) ^ R * ((X + 2 : ℤ) ^ (R * R + (R + (b + b)) * R) * (X + 2 : ℤ) ^ b) := by gcongr
      _ = (X + 2 : ℤ) ^ (R + (R * R + (R + (b + b)) * R) + b) := by ring
      _ ≤ _ := w683248 _ le_rfl

end w872523.P.v893965

theorem w872523.P.gen : w872523.w802107 := w872523.P.v893965.v044035
