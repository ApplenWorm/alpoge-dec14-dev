module
public import P.M68474
public import P.M99264

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

open w439130.w056416

private theorem w108468 (M : ℕ) : w794249 M ∈ w528260 M :=
  (IntermediateField.mem_toSubfield _ _).2 (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))

private def w056877 (M : ℕ) (c : w935068 g M) (n : Fin g → ℤ) (j : Fin g) : ℤ :=
  M * n j + ((c.1 j : ℕ) : ℤ)

private def w760794 (M : ℕ) (c : w935068 g M) (n : Fin g → ℤ) (p : w574215 g) : ℤ :=
  w056877 M c n p.1.1 * w056877 M c n p.1.2

private def w976323 (s : Multiset (Fin g)) (M : ℕ) (c : w935068 g M) (n : Fin g → ℤ) : ℂ :=
  w223043 s (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) *
    w794249 M ^ (8 * ∑ j, w056877 M c n j * ((c.2 j : ℕ) : ℤ))

private theorem w865882 {M : ℕ} (hM : 0 < M) (c : w935068 g M) (n : Fin g → ℤ) (j : Fin g) :
    (w056877 M c n j : ℂ) = M * (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  simp only [w056877]
  push_cast
  field_simp

private theorem w548077 {M : ℕ} (s : Multiset (Fin g)) (c : w935068 g M) (n : Fin g → ℤ) :
    w976323 s M c n ∈ w528260 M := by
  refine mul_mem ?_ (zpow_mem (w108468 M) _)
  induction s using Multiset.induction_on with
  | empty =>
    simp only [w223043, Multiset.map_zero, Multiset.prod_zero]
    exact one_mem _
  | cons j s ih =>
    rw [w897502]
    refine mul_mem ?_ ih
    have h : (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ) = (((n j : ℚ) + ((c.1 j : ℕ) : ℚ) / M : ℚ) : ℂ) := by
      push_cast
      ring
    rw [h]
    exact SubfieldClass.ratCast_mem _ _

private theorem w670019 (M : ℕ) (c : w935068 g M) (n : Fin g → ℤ) :
    w249429 (w760794 M c n) := by
  intro p
  simp only [w760794, w897838, abs_mul]
  have h := two_mul_le_add_sq |w056877 M c n p.1.1| |w056877 M c n p.1.2|
  rw [sq_abs, sq_abs] at h
  nlinarith [h]

private theorem w955327 {M : ℕ} (hM : 0 < M) (c : w935068 g M) (B : ℕ) :
    {n : Fin g → ℤ | w474517 (w760794 M c n) ≤ B}.Finite := by
  refine (Set.finite_Icc (fun _ => -((B : ℤ) + M)) fun _ => (B : ℤ) + M).subset fun n hn => ?_
  have hn : w474517 (w760794 M c n) ≤ B := hn
  simp only [w474517, w760794, w897838] at hn
  have hj : ∀ j, w056877 M c n j * w056877 M c n j ≤ B := fun j =>
    (Finset.single_le_sum (f := fun i => w056877 M c n i * w056877 M c n i)
      (fun i _ => mul_self_nonneg _) (Finset.mem_univ j)).trans hn
  refine ⟨fun j => ?_, fun j => ?_⟩ <;>
  · have h := hj j
    have ha : (((c.1 j : ℕ) : ℤ)) < M := Nat.cast_lt.2 (c.1 j).isLt
    have ha0 : (0 : ℤ) ≤ ((c.1 j : ℕ) : ℤ) := Nat.cast_nonneg _
    have hM1 : (1 : ℤ) ≤ M := Nat.one_le_cast.2 hM
    have hB : (0 : ℤ) ≤ B := Nat.cast_nonneg _
    have h1 := Int.le_self_sq (w056877 M c n j)
    have h2 := Int.le_self_sq (-w056877 M c n j)
    simp only [w056877] at h h1 h2
    rcases le_or_gt 0 (n j) with w143865 | w143865
    · nlinarith [mul_le_mul_of_nonneg_right hM1 w143865]
    · nlinarith [mul_le_mul_of_nonpos_right hM1 w143865.le]

private theorem w693318 {M : ℕ} (hM : 0 < M) (s : Multiset (Fin g)) (c : w935068 g M)
    (n : Fin g → ℤ) (x : w594081 g → ℂ) :
    w976323 s M c n * w410844 M 0 (w760794 M c n) x =
      w223043 s (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) *
        w745677 (w144437 x) (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
          (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hA := w865882 hM c n
  have h1 : 2 * Real.pi * I * ∑ p, (w760794 M c n p : ℂ) * x (some p) / (M : ℂ) ^ 2 =
      Real.pi * I * ∑ p, x (some p) * (2 * ((((n p.1.1 : ℝ) + ((c.1 p.1.1 : ℕ) : ℝ) / M : ℝ) : ℂ) *
        (((n p.1.2 : ℝ) + ((c.1 p.1.2 : ℕ) : ℝ) / M : ℝ) : ℂ))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [w760794, Int.cast_mul, hA, hA]
    field_simp
  have h2 : ((8 * ∑ j, w056877 M c n j * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) =
      2 * Real.pi * I * ((fun j => (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ)) ⬝ᵥ
        fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M) := by
    simp only [dotProduct, Pi.zero_apply, zero_add, Int.cast_mul, Int.cast_sum, Int.cast_ofNat, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hA]
    push_cast
    field_simp
  rw [w976323, w410844, w745677, w144437, w888679, pow_zero, one_mul,
    Complex.exp_add, w794249, ← Complex.exp_int_mul]
  rw [h1, h2]
  ring

theorem w727981 {M : ℕ} (hM : 0 < M) (s : Multiset (Fin g)) (c : w935068 g M) :
    w395818 (w528260 M) M (w616038 s M c) := by
  refine ⟨Fin g → ℤ, fun _ => 0, w760794 M c, w976323 s M c, w548077 s c,
    w670019 M c, fun D B => ?_, fun x => ?_⟩
  · simp only [zero_le, true_and]
    exact w955327 hM c B
  · have hs := w153136 s (τ := w144437 x.1) x.2 (fun j => ((c.1 j : ℕ) : ℝ) / M)
      (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
    simp only [w693318 hM]
    exact ⟨hs.of_norm.hasSum, hs⟩

theorem w980476 {M : ℕ} (hM : 0 < M) {F : w034115 g} (hF : F ∈ w070339 g M) :
    w395818 (w528260 M) M F := by
  unfold w070339 at hF
  induction hF using Algebra.adjoin_induction with
  | mem F hF =>
    rcases hF with rfl | rfl | ⟨p, rfl⟩
    · exact w995490 M (w108468 M)
    · exact w509163 _ M
    · exact w727981 hM p.1 p.2
  | algebraMap r =>
    have h : algebraMap ℚ (w034115 g) r = algebraMap ℂ (w034115 g) (r : ℂ) := by
      rw [← eq_ratCast (algebraMap ℚ ℂ) r, ← RingHom.comp_apply,
        RingHom.ext_rat (algebraMap ℚ (w034115 g)) ((algebraMap ℂ (w034115 g)).comp (algebraMap ℚ ℂ))]
    rw [h]
    exact w995490 M (SubfieldClass.ratCast_mem _ r)
  | add F G _ _ hF hG => exact hF.add hG
  | mul F G _ _ hF hG => exact hF.mul hG

end w439130.w611278
