import P.M85888

noncomputable section
namespace w439130.F
open NumberField Module

section
variable {F : Type} [Field F] [NumberField F]

private theorem w551920 : w351061.ht (0 : F) = 0 := by
  simp [w351061.ht]

private theorem w433927 : w351061.ht (1 : F) = 0 := by
  simp [w351061.ht]

private theorem w204827 : w351061.ht (-1 : F) = 0 := by
  simp [w351061.ht, Height.logHeight₁_neg, Height.logHeight₁_one]

private theorem w022686 (X : F) (h : 5 ≤ w351061.ht X) : X ≠ 0 ∧ X ≠ 1 ∧ X ≠ -1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · rw [w551920] at h; norm_num at h
  · rw [w433927] at h; norm_num at h
  · rw [w204827] at h; norm_num at h

private theorem w329556 (φ : F →+* ℂ) (X : F) : φ (v034202 X) = w249760 (φ X) := by
  simp only [v034202, w249760, map_div₀, map_mul, map_pow, map_add, map_one, map_ofNat]

private theorem w900412 (φ : F →+* ℂ) (k : ℕ) (X : F) : φ (v034202^[k] X) = w249760^[k] (φ X) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', w329556, ih]

private theorem w939858 : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
  have h := Fintype.card_le_of_surjective (fun φ : F →+* ℂ => InfinitePlace.mk φ)
    (fun w => ⟨w.embedding, InfinitePlace.mk_embedding w⟩)
  rwa [Embeddings.card] at h

private theorem w807910 (x : F) (hC : w332918) : ∃ k ≤ finrank ℚ F, ∀ w : InfinitePlace F,
    ‖w249760^[k] (w.embedding x)‖ ≤ (2 : ℝ) * 16 ^ finrank ℚ F := by
  by_contra w713276
  push_neg at w713276
  choose g hg using fun i : Fin (finrank ℚ F + 1) => w713276 (i : ℕ) (Nat.lt_succ_iff.mp i.isLt)
  have hinj : Function.Injective g := by
    intro i j hij
    by_contra hij'
    have w573381 : (i : ℕ) ≠ (j : ℕ) := fun h => hij' (Fin.ext h)
    have hi := i.isLt
    have hj := j.isLt
    rcases Nat.lt_or_gt_of_ne w573381 with h | h
    · have h1 := hC (finrank ℚ F) ((g i).embedding x) i j h (by omega) (hg i)
      have h2 := hg j
      rw [← hij] at h2
      linarith
    · have h1 := hC (finrank ℚ F) ((g j).embedding x) j i h (by omega) (hg j)
      have h2 := hg i
      rw [hij] at h2
      linarith
  have h1 := Fintype.card_le_of_injective g hinj
  rw [Fintype.card_fin] at h1
  have h2 := w939858 (F := F)
  omega

end

private theorem w250144 (d : ℕ) : (2 : ℝ) * 16 ^ d ≤ Real.exp (3 * d + 1) := by
  have e1 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have w694113 : (16 : ℝ) ≤ Real.exp 3 := by
    have w353514 : (2.7 : ℝ) ≤ Real.exp 1 := by
      have := Real.exp_one_gt_d9; linarith
    have h3 : Real.exp 1 ^ 3 = Real.exp 3 := by
      rw [Real.exp_one_pow]; norm_num
    rw [← h3]
    calc (16 : ℝ) ≤ 2.7 ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := by gcongr
  have h : Real.exp (3 * d + 1) = Real.exp 3 ^ d * Real.exp 1 := by
    rw [Real.exp_add, mul_comm (3 : ℝ), Real.exp_nat_mul]
  rw [h]
  calc (2 : ℝ) * 16 ^ d = 16 ^ d * 2 := by ring
    _ ≤ Real.exp 3 ^ d * Real.exp 1 := by gcongr

section
variable {F : Type} [Field F] [NumberField F]

private theorem w733986 (hH : w645534) (hN : w678830) (x : F) (hx : 5 ≤ w351061.ht x) (k : ℕ) :
    5 ≤ w351061.ht (v034202^[k] x) ∧ w351061.ht x ≤ w351061.ht (v034202^[k] x) ∧
    w351061.ht (v034202^[k] x) + 5 ≤ 2 ^ k * (w351061.ht x + 5) ∧
    w351061.ht x - w351061.w647290 x - 7 * k ≤ w351061.ht (v034202^[k] x) - w351061.w647290 (v034202^[k] x) := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul, Nat.cast_zero, mul_zero, sub_zero]
    exact ⟨hx, le_rfl, le_rfl, le_rfl⟩
  | succ k ih =>
    obtain ⟨h5, hle, w974735, w799057⟩ := ih
    obtain ⟨h0, h1, hm1⟩ := w022686 _ h5
    have w837062 := hH F _ hm1
    have hN' := hN F _ h0 h1 hm1
    rw [Function.iterate_succ_apply']
    push_cast
    refine ⟨by linarith [w837062.1], by linarith [w837062.1], ?_, by linarith [w837062.1, hN']⟩
    rw [pow_succ]
    linarith [w837062.2]

end

theorem w215868 : w959243 := by
  unfold w959243 v992012
  intro hH hN hC F _ _ x δ w522544 hδ1 w062432 hx
  obtain ⟨k, hk, hw⟩ := w807910 x hC
  obtain ⟨h5, hle, w974735, w799057⟩ := w733986 hH hN x hx k
  obtain ⟨h0, h1, -⟩ := w022686 _ h5
  refine ⟨v034202^[k] x, h0, h1, ?_, hle, ?_⟩
  · intro w
    rw [← InfinitePlace.norm_embedding_eq w (v034202^[k] x), w900412]
    exact (hw w).trans (w250144 _)
  · have hk' : (k : ℝ) ≤ finrank ℚ F := by exact_mod_cast hk
    have hx0 : 0 ≤ w351061.ht x + 5 := by linarith
    have w186242 : (2 : ℝ) ^ k ≤ 2 ^ finrank ℚ F := pow_le_pow_right₀ (by norm_num) hk
    have hX : w351061.ht (v034202^[k] x) ≤ 2 ^ finrank ℚ F * (w351061.ht x + 5) := by
      nlinarith [mul_le_mul_of_nonneg_right w186242 hx0]
    have hc : δ / 2 ^ (finrank ℚ F + 2) * w351061.ht (v034202^[k] x) ≤ δ * (w351061.ht x + 5) / 4 := by
      calc δ / 2 ^ (finrank ℚ F + 2) * w351061.ht (v034202^[k] x)
          ≤ δ / 2 ^ (finrank ℚ F + 2) * (2 ^ finrank ℚ F * (w351061.ht x + 5)) :=
            mul_le_mul_of_nonneg_left hX (by positivity)
        _ = δ * (w351061.ht x + 5) / 4 := by
            rw [pow_add]; field_simp <;> ring
    have hp : 0 ≤ δ * w351061.ht x := mul_nonneg w522544 (by linarith)
    nlinarith

end w439130.F
