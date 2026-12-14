import P.M70909
import P.M64882
import P.M17749
import P.M82500

noncomputable section

namespace w403962.w487073.v801307

open NumberField Module _root_.w351061

theorem w796135 (n : ℤ) : 0 ≤ w439130.v023688 n := Real.log_nonneg (le_max_left _ _)

theorem w553513 (n : ℤ) : |(n : ℝ)| ≤ Real.exp (w439130.v023688 n) := by
  rw [w439130.v023688, Real.exp_log (by positivity)]
  exact le_max_right _ _

theorem w089074 {m n : ℤ} (h : |(m : ℝ)| ≤ |(n : ℝ)|) : w439130.v023688 m ≤ w439130.v023688 n :=
  Real.log_le_log (by positivity) (max_le_max le_rfl h)

theorem w850587 {n : ℤ} {B : ℝ} (hB : 1 ≤ B) (h : |(n : ℝ)| ≤ B) : w439130.v023688 n ≤ Real.log B :=
  Real.log_le_log (by positivity) (max_le hB h)

theorem w903329 {n : ℤ} {E : ℝ} (hE : 0 ≤ E) (h : |(n : ℝ)| ≤ Real.exp E) :
    w439130.v023688 n ≤ E := by
  simpa using w850587 (Real.one_le_exp hE) h

theorem w291279 (m n : ℤ) : w439130.v023688 (m * n) ≤ w439130.v023688 m + w439130.v023688 n := by
  have hm : (1 : ℝ) ≤ max 1 |(m : ℝ)| := le_max_left _ _
  have hn : (1 : ℝ) ≤ max 1 |(n : ℝ)| := le_max_left _ _
  rw [w439130.v023688, w439130.v023688, w439130.v023688, ← Real.log_mul (by positivity) (by positivity), Int.cast_mul,
    abs_mul]
  refine Real.log_le_log (by positivity) (max_le (one_le_mul_of_one_le_of_one_le hm hn) ?_)
  gcongr <;> exact le_max_right _ _

theorem w154764 {w : ℕ} (hw : 1 ≤ w) : w439130.v023688 (w : ℤ) = Real.log w := by
  rw [w439130.v023688, Int.cast_natCast, Nat.abs_cast, max_eq_right (by exact_mod_cast hw)]

variable {F : Type} [Field F] [NumberField F]

theorem w421693 : 1 ≤ w439130.v896959.w627752 F :=
  le_add_of_nonneg_right <| Real.log_nonneg <| by exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem w779849 (x : 𝓞 F) : 0 ≤ w439130.v896959.w168457 x := Real.log_nonneg (le_max_left _ _)

theorem w214858 : w439130.v896959.w168457 (0 : 𝓞 F) = 0 := by
  simpa [w439130.v023688] using w403962.w525494.w337652 (F := F) 0

private theorem w976161 (x : 𝓞 F) (w : InfinitePlace F) :
    w (x : F) ≤ Real.exp (w439130.v896959.w168457 x) := by
  rw [w439130.v896959.w168457, Real.exp_log (by positivity), ← w.norm_embedding_eq]
  exact (norm_embedding_le_house _ _).trans (le_max_right _ _)

theorem w726462 (x : 𝓞 F) : ht (x : F) ≤ w439130.v896959.w168457 x := by
  have h := w403962.w525494.w411532 F x 1 one_ne_zero
  have w477261 : Ideal.span ({x, 1} : Set (𝓞 F)) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) isUnit_one
  simp only [w477261, Ideal.absNorm_top, Nat.cast_one, Real.log_one, add_zero,
    w403962.w525494.w370835, map_one, Int.cast_one, abs_one, zero_add, div_one] at h
  have hle : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w (x : F))) ≤
      ∑ w : InfinitePlace F, (w.mult : ℝ) * w439130.v896959.w168457 x := by
    refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Real.log_le_iff_le_exp (by positivity)]
    exact max_le (Real.one_le_exp (w779849 x)) (w976161 x w)
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, ← h] at hle
  exact le_of_mul_le_mul_left hle (by exact_mod_cast Module.finrank_pos)

private theorem w347384 {x : 𝓞 F} (hx : x ≠ 0) :
    w439130.v023688 (Algebra.norm ℤ x) = w403962.w525494.w370835 x :=
  w403962.w525494.w269138 _ (Algebra.norm_ne_zero_iff.mpr hx)

theorem w047811 (x : 𝓞 F) : w439130.v023688 (Algebra.norm ℤ x) ≤ finrank ℚ F * w439130.v896959.w168457 x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [w439130.v023688, w214858]
  · exact w347384 hx ▸ (w403962.w525494.w408138 x hx).2

theorem w561220 (x : 𝓞 F) (hx : x ≠ 0) :
    w439130.v023688 (Algebra.norm ℤ x) = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F)) := by
  rw [w347384 hx, w403962.w525494.w742402 x hx]

theorem w763320 (x : 𝓞 F) {L : ℝ} (hL : 0 ≤ L) :
    w439130.v896959.w168457 x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L :=
  ⟨fun h w => (w976161 x w).trans (Real.exp_le_exp.2 h),
    w403962.w525494.w130867 x hL⟩

theorem w102211 (n : ℤ) (x : 𝓞 F) : w439130.v896959.w168457 (n • x) ≤ w439130.v023688 n + w439130.v896959.w168457 x := by
  rw [zsmul_eq_mul, ← w403962.w525494.w337652 (F := F)]
  exact w403962.w525494.w137327 _ _

theorem w571427 {w : ℕ} (hw : 1 ≤ w) (x : 𝓞 F) :
    w439130.v896959.w168457 x ≤ w439130.v896959.w168457 ((w : 𝓞 F) * x) := by
  rw [w439130.v896959.w168457, w439130.v896959.w168457]
  push_cast
  rw [house_nat_mul]
  gcongr
  exact le_mul_of_one_le_left (house_nonneg _) (by exact_mod_cast hw)

theorem w119883 {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, w439130.v896959.w168457 (g i) ≤ B) : w439130.v896959.w168457 (∑ i ∈ s, g i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w214858, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ]
    have hs := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hga := h a (Finset.mem_insert_self a s)
    have hmax : max (w439130.v896959.w168457 (g a)) (w439130.v896959.w168457 (∑ i ∈ s, g i)) ≤ B + s.card :=
      max_le (hga.trans (le_add_of_nonneg_right s.card.cast_nonneg)) hs
    linarith [w403962.w525494.w608365 (g a) (∑ i ∈ s, g i)]

theorem w312348 (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (t : InfinitePlace F → ℝ)
    (ht : ∀ w, 0 < t w) (hN : (Ideal.absNorm I : ℝ) ≤ ∏ w, t w ^ w.mult) :
    ∃ u ∈ I, u ≠ 0 ∧ ∀ w : InfinitePlace F, w (u : F) ≤ Real.exp (w439130.v896959.w627752 F) * t w :=
  w403962.w525494.w371637 I hI t ht hN

def w291650 : Prop := ∀ (F : Type) [Field F] [NumberField F],
  1 ≤ w439130.v896959.w627752 F ∧ ∀ x y : 𝓞 F,
  w439130.v896959.w168457 (x * y) ≤ w439130.v896959.w168457 x + w439130.v896959.w168457 y ∧
  w439130.v896959.w168457 (x + y) ≤ max (w439130.v896959.w168457 x) (w439130.v896959.w168457 y) + 1 ∧ w439130.v896959.w168457 (-x) = w439130.v896959.w168457 x ∧
  0 ≤ w439130.v896959.w168457 x ∧
  (y ≠ 0 → w439130.v896959.w168457 x ≤ w439130.v896959.w168457 (x * y) + ((finrank ℚ F : ℝ) - 1) * w439130.v896959.w168457 y) ∧
  ht (x : F) ≤ w439130.v896959.w168457 x ∧ w439130.v023688 (Algebra.norm ℤ x) ≤ finrank ℚ F * w439130.v896959.w168457 x ∧
  (x ≠ 0 → w439130.v023688 (Algebra.norm ℤ x) = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F))) ∧
  (∀ L : ℝ, 0 ≤ L → (w439130.v896959.w168457 x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L)) ∧
  ∀ n : ℤ, w439130.v896959.w168457 (n : 𝓞 F) = w439130.v023688 n

theorem w692435 : w291650 := fun _ _ _ =>
  ⟨w421693, fun x y => ⟨w403962.w525494.w137327 x y, w403962.w525494.w608365 x y,
    w403962.w525494.w223511 x, w779849 x, w403962.w525494.w196034 x y, w726462 x,
    w047811 x, w561220 x, fun _ hL => w763320 x hL, w403962.w525494.w337652⟩⟩

end w403962.w487073.v801307
