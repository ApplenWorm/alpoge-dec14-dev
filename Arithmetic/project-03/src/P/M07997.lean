module
public import P.M70594

@[expose] public section

noncomputable section
namespace w439130.v875870.w110534
open NumberField Module w439130.v875870

variable {F : Type} [Field F] [NumberField F]

private lemma w532168 (w : w877358 F) (N : ℕ+) : 0 < w.norm ((N : ℕ) : F) := by
  have hx : ((N : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 N.ne_zero
  rcases w with v | v
  · exact pow_pos (v.pos_iff.2 hx) _
  · exact FinitePlace.pos_iff.2 hx

private lemma w155177 (w : w877358 F) (N : ℕ+) :
    Real.log (w.bound N) = |Real.log (w.norm ((N : ℕ) : F))| := by
  have ha := w532168 w N
  rw [w877358.bound, abs_eq_max_neg, ← Real.log_inv]
  rcases le_total (w.norm ((N : ℕ) : F)) (w.norm ((N : ℕ) : F))⁻¹ with h | h
  · rw [max_eq_right h, max_eq_right (Real.log_le_log ha h)]
  · rw [max_eq_left h, max_eq_left (Real.log_le_log (inv_pos.2 ha) h)]

private lemma w744874 (v : InfinitePlace F) (N : ℕ+) :
    Real.log (w877358.norm (Sum.inl v : w877358 F) ((N : ℕ) : F)) = v.mult * Real.log (N : ℕ) := by
  simp only [w877358.norm, InfinitePlace.map_natCast, Real.log_pow]

private lemma v991347 (v : FinitePlace F) (N : ℕ+) : w877358.norm (Sum.inr v : w877358 F) ((N : ℕ) : F) ≤ 1 := by
  simp only [w877358.norm]
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding]
  apply HeightOneSpectrum.adicAbv_natCast_le_one

private lemma w822575 (N : ℕ+) :
    ∑ v : InfinitePlace F, Real.log (w877358.norm (Sum.inl v : w877358 F) ((N : ℕ) : F)) =
      finrank ℚ F * Real.log (N : ℕ) := by
  simp only [w744874]
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]

theorem w888389 (N : ℕ+) :
    ∑ᶠ w : w877358 F, Real.log (w.bound N) = 2 * finrank ℚ F * Real.log (N : ℕ) := by
  have hx : ((N : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 N.ne_zero
  have hfin : {v : FinitePlace F | w877358.norm (Sum.inr v : w877358 F) ((N : ℕ) : F) ≠ 1}.Finite :=
    (w683560 hx).preimage Sum.inr_injective.injOn
  have hsupp : (fun v : FinitePlace F => Real.log (w877358.norm (Sum.inr v : w877358 F) ((N : ℕ) : F))).support.Finite :=
    hfin.subset fun v w573381 h => w573381 (by beta_reduce; rw [h, Real.log_one])
  have w759049 : (fun v : FinitePlace F => Real.log (w877358.bound (Sum.inr v : w877358 F) N)).support.Finite :=
    hfin.subset fun v w573381 h => w573381 (by beta_reduce; rw [w155177, h, Real.log_one, abs_zero])
  have w728137 := w075626 hx
  rw [w603624 _ hsupp, w822575] at w728137
  have hinl : ∀ v : InfinitePlace F, Real.log (w877358.bound (Sum.inl v : w877358 F) N) =
      Real.log (w877358.norm (Sum.inl v : w877358 F) ((N : ℕ) : F)) := fun v => by
    rw [w155177, abs_of_nonneg]
    rw [w744874]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (Nat.one_le_cast.2 N.pos))
  have hinr : ∀ v : FinitePlace F, Real.log (w877358.bound (Sum.inr v : w877358 F) N) =
      -Real.log (w877358.norm (Sum.inr v : w877358 F) ((N : ℕ) : F)) := fun v => by
    rw [w155177, abs_of_nonpos (Real.log_nonpos (w532168 _ N).le (v991347 v N))]
  rw [w603624 _ w759049]
  simp only [hinl, hinr, w822575, finsum_neg_distrib]
  linarith
end w439130.v875870.w110534
