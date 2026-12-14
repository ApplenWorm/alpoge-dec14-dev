module
public import P.M26443
public import P.M00413

@[expose] public section

noncomputable section

namespace w439130.w250134

open NumberField w351061

section w199437

variable {F : Type} [Field F] [NumberField F]

private def w768701 (n : ℕ) : ℝ := Real.log n.factorial + n.factorial * n

private theorem w366670 (n : ℕ) : 0 ≤ w768701 n :=
  add_nonneg (Real.log_nonneg (by exact_mod_cast n.factorial_pos)) (by positivity)

private theorem w915946 {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n F) {B : ℝ} (hB : 0 ≤ B)
    (hM : ∀ i j, ht (M i j) ≤ B) : ht M.det ≤ w768701 (Fintype.card n) * (B + 1) := by
  have w220495 : ∀ σ : Equiv.Perm n, ht (Equiv.Perm.sign σ • ∏ i, M (σ i) i) ≤ Fintype.card n * B := by
    intro σ
    have hp : ht (∏ i, M (σ i) i) ≤ Fintype.card n * B :=
      (w523381 _ _).trans (by simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hM (σ i) i)
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simpa [h] using hp
  rw [Matrix.det_apply]
  refine (w718574 _ _).trans ?_
  have hs := Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) => w220495 σ
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul] at hs
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ (Fintype.card n).factorial by exact_mod_cast Nat.factorial_pos _)
  rw [Finset.card_univ, Fintype.card_perm]
  unfold w768701
  nlinarith [mul_nonneg hl hB,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card n).factorial) (Nat.cast_nonneg (α := ℝ) (Fintype.card n))]

private theorem w302659 {r m : Type*} [Fintype r] [Finite m] (A : Matrix m r F) (b : m → F)
    (c : r → F) {B : ℝ} (hB : 0 ≤ B) (hA : LinearIndependent F A.col) (hAB : ∀ i j, ht (A i j) ≤ B)
    (hb : ∀ i, ht (b i) ≤ B) (h : A.mulVec c = b) (j : r) :
    ht (c j) ≤ 2 * w768701 (Fintype.card r) * (B + 1) := by
  classical
  obtain ⟨I, hI⟩ := w693691 A hA
  set M := A.submatrix I id
  have w406952 : M.mulVec c = fun i => b (I i) := by
    ext i; rw [← h]; rfl
  have hc : M.det • c = M.cramer (fun i => b (I i)) := by
    rw [Matrix.cramer_eq_adjugate_mulVec, ← w406952, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have hcj : c j = (M.updateCol j fun i => b (I i)).det / M.det := by
    rw [← Matrix.cramer_apply, ← hc, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hI]
  have h1 := w915946 M hB fun i k => hAB (I i) k
  have h2 := w915946 (M.updateCol j fun i => b (I i)) hB fun i k => by
    rw [Matrix.updateCol_apply]; split_ifs
    exacts [hb _, hAB _ _]
  rw [hcj]
  linarith [w879351 (M.updateCol j fun i => b (I i)).det M.det]

end w199437

theorem w709872 (r : Type*) [Fintype r] : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F : Type) [Field F] [NumberField F] (m : Type) [Finite m] (A : Matrix m r F) (b : m → F) (c : r → F) (B : ℝ),
      0 ≤ B → LinearIndependent F A.col → (∀ i j, ht (A i j) ≤ B) → (∀ i, ht (b i) ≤ B) → A.mulVec c = b →
      ∀ j, ht (c j) ≤ C * (B + 1) :=
  ⟨2 * w768701 (Fintype.card r), by linarith [w366670 (Fintype.card r)],
    fun _ _ _ _ _ A b c _ hB hA hAB hb h j => w302659 A b c hB hA hAB hb h j⟩

variable {Ω : Type*} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {H : Ω → ℝ}

theorem w314732.w847748 {m r : Type*} [Finite m] [Fintype r] (A : Matrix m r (w314732 F H))
    (b : m → w314732 F H) (c : r → ∀ o, F o)
    (h : ∀ o, (∀ j, c j o = 0) ∨ (LinearIndependent (F o) (A.map (w314732.v080867 o)).col ∧
      (A.map (w314732.v080867 o)).mulVec (fun j => c j o) = fun i => (b i).1 o)) (j : r) :
    c j ∈ w314732 F H := by
  obtain ⟨K, hK, hx⟩ := w314732.v983619 (Sum.elim (fun p : m × r => A p.1 p.2) b)
  set C := 2 * w768701 (Fintype.card r)
  have hC : 0 ≤ C := by linarith [w366670 (Fintype.card r)]
  refine w314732.v674953.2 ⟨C * (K + 1), fun o => ?_⟩
  have hM : 1 ≤ max 1 (H o) := le_max_left _ _
  rcases h o with h0 | ⟨hA, w539986⟩
  · rw [h0 j, w158926]; positivity
  · have := w302659 _ _ _ (by positivity) hA (fun i k => hx (Sum.inl (i, k)) o)
      (fun i => hx (Sum.inr i) o) w539986 j
    refine this.trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hM hC]

end w439130.w250134
