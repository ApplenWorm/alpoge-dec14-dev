module

public import P.M91130
public import P.M09247
public import P.M34069
public import P.M43701
public import P.M23067
public import P.M00916
public import P.M11926
public import P.M05341
public import P.M10658
public import P.M34013
public import P.M72443
public import P.M45505


@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.Base.v476997.w492903

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w648824 w920300.v599355 w920300.Filter

private theorem w783386 {m : ℕ} (hm : 1 ≤ m) {η : ℝ} (hη : 0 < η) (kl i : ℕ) :
    (w920300.v599355.w929785 m η (-(kl : ℤ)) i).v364617 m (-(kl : ℤ)) ⌈Real.log 2 / η⌉ := by
  have hr0 : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have hE : (0 : ℤ) ≤ ⌈Real.log 2 / η⌉ :=
    Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)
  refine ⟨fun k j₁ j₂ hj => ?_, fun j k => ?_, fun j k hj => ?_, fun j k w713276 => ?_⟩
  · have hj' : (j₁ : ℝ) ≤ j₂ := by exact_mod_cast hj
    simp only [w920300.v599355.w929785, w920300.v599355.v407895]
    split_ifs <;> first
      | exact le_rfl
      | exact zero_le _
      | exact zero_le_one
      | (exfalso; omega)
      | (apply Real.toNNReal_le_toNNReal; gcongr)
      | norm_num
  · simp only [w920300.v599355.w929785, w920300.v599355.v407895]
    split_ifs <;> first
      | exact zero_le_one
      | exact le_rfl
      | (calc _ ≤ Real.toNNReal 1 := Real.toNNReal_le_toNNReal
                (by have : (0 : ℝ) ≤ ((i : ℝ) + j) / m := by positivity
                    linarith)
            _ = 1 := Real.toNNReal_one)
  · have w693883 : (m : ℝ) ≤ j := by exact_mod_cast hj
    have w802658 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    simp only [w920300.v599355.w929785, w920300.v599355.v407895]
    split_ifs <;> first
      | (rw [Real.toNNReal_eq_zero,   sub_nonpos, one_le_div hr0]; linarith)
      | (exfalso; omega)
      | rfl
  · simp only [w920300.v599355.w929785] at w713276
    split_ifs at w713276 with h1 h2
    all_goals first
      | exact absurd rfl w713276
      | exact ⟨by omega, h1.2⟩
      | exact ⟨h2.1, lt_of_lt_of_le h2.2 hE⟩

private theorem w562801 {P : w189047} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.v364617 m k₀ k₁) (s : ℤ) :
    (P.shift s).v364617 m (k₀ + s) (k₁ + s) := by
  refine ⟨fun k => hP.1 (k - s), fun j k => hP.2.1 j (k - s), fun j k hj => hP.2.2.1 j (k - s) hj,
    fun j k w713276 => ?_⟩
  have := hP.2.2.2 j (k - s) w713276
  constructor <;> omega

private theorem w149466 {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) (hε' : ε ≤ 1 / 10) {kl w202795 : ℕ}
    (w407437 : w202795 = ⌈Real.log 2 / η⌉₊) (w794563 : kl = ⌈Real.log ε⁻¹ / η⌉₊) :
    ((kl + w202795 : ℕ) : ℝ) * η < Real.log ε⁻¹ + Real.log 2 + 2 * η := by
  have h2 : 0 ≤ Real.log 2 / η := div_nonneg (Real.log_nonneg one_le_two) hη.le
  have hl : 0 ≤ Real.log ε⁻¹ := by
    rw [Real.log_inv]
    exact neg_nonneg.2 (Real.log_nonpos hε.le (by linarith))
  have he : 0 ≤ Real.log ε⁻¹ / η := div_nonneg hl hη.le
  have c1 : (kl : ℝ) < Real.log ε⁻¹ / η + 1 := by rw [w794563]; exact Nat.ceil_lt_add_one he
  have c2 : (w202795 : ℝ) < Real.log 2 / η + 1 := by rw [w407437]; exact Nat.ceil_lt_add_one h2
  have d1 := mul_lt_mul_of_pos_right c1 hη
  have d2 := mul_lt_mul_of_pos_right c2 hη
  rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at d1 d2
  push_cast
  rw [add_mul]
  linarith

theorem w658109 {h η ε : ℝ} (hh : 0 < h) (hη : 0 < η) (w018422 : η ≤ 1 / 50) (hε : 0 < ε) (hε' : ε ≤ 1 / 10)
    {m kl w202795 : ℕ} (hm : 1 ≤ m) (w407437 : w202795 = ⌈Real.log 2 / η⌉₊) (w794563 : kl = ⌈Real.log ε⁻¹ / η⌉₊) (i : ℕ) :
    (w539914 h η hh hη w018422 kl w202795).w616240 ((w929785 m η (-(kl : ℤ)) i).w321324 h η) ∧
      w883580.w849085 m ((w929785 m η (-(kl : ℤ)) i).w321324 h η) ∧
      (∀ j μ, (w929785 m η (-(kl : ℤ)) i).w321324 h η j μ ≤ 1) ∧
      ∀ n : ℕ, m ≤ n → w081091 n ((w929785 m η (-(kl : ℤ)) i).w321324 h η) ((w929785 m η (-(kl : ℤ)) i).w321324 h η) ≤
        m * (Real.log ε⁻¹ + 2) := by
  have hP : (w929785 m η (-(kl : ℤ)) i).v364617 m (-(kl : ℤ)) ⌈Real.log 2 / η⌉ := w783386 hm hη kl i
  have h0 : 0 ≤ Real.log 2 / η := div_nonneg (Real.log_nonneg one_le_two) hη.le
  have w951106 : (⌈Real.log 2 / η⌉ : ℤ) = (w202795 : ℤ) := by
    rw [w407437]
    first
      | exact (Int.natCast_ceil_eq_ceil h0).symm
      | exact (Nat.w228298 h0).symm
  have hβ : (0 : ℝ) < h * Real.exp (-(kl * η)) := mul_pos hh (Real.exp_pos _)
  have hst : (w929785 m η (-(kl : ℤ)) i).w321324 h η =
      ((w929785 m η (-(kl : ℤ)) i).shift (kl : ℤ)).w321324 (h * Real.exp (-(kl * η))) η := by
    rw [← w189047.w368757 _ hβ hη (kl : ℤ)]
    congr 1
    rw [mul_assoc, ← Real.exp_add]
    have e0 : -((kl : ℝ) * η) + (((kl : ℤ) : ℝ)) * η = 0 := by push_cast; ring
    rw [e0, Real.exp_zero, mul_one]
  have w800729 := w562801 hP (kl : ℤ)
  have w782733 : (w539914 h η hh hη w018422 kl w202795).w616240 ((w929785 m η (-(kl : ℤ)) i).w321324 h η) := by
    rw [hst]
    refine w189047.w744601 w800729 (w539914 h η hh hη w018422 kl w202795) (by omega) ?_
    show ⌈Real.log 2 / η⌉ + (kl : ℤ) ≤ ((kl + w202795 : ℕ) : ℤ)
    rw [w951106]
    push_cast
    omega
  have hIs := w189047.w984150 hP h η
  have h1 : ∀ j μ, (w929785 m η (-(kl : ℤ)) i).w321324 h η j μ ≤ 1 := by
    intro j μ
    unfold w189047.w321324
    split_ifs
    · exact hP.2.1 _ _
    · exact zero_le_one
  refine ⟨w782733, hIs, h1, fun n hn => ?_⟩
  have w592256 : w081091 n ((w929785 m η (-(kl : ℤ)) i).w321324 h η) ((w929785 m η (-(kl : ℤ)) i).w321324 h η) =
      w081091 m ((w929785 m η (-(kl : ℤ)) i).w321324 h η) ((w929785 m η (-(kl : ℤ)) i).w321324 h η) := by
    unfold w081091
    symm
    refine Finset.sum_subset (Finset.range_mono hn) fun j _ hj => ?_
    have hj' : m ≤ j := by simpa using hj
    have hz : ∀ μ, (w929785 m η (-(kl : ℤ)) i).w321324 h η j μ = 0 := by
      intro μ
      unfold w189047.w321324
      split_ifs
      · exact hP.2.2.1 j _ hj'
      · rfl
    simp [hz]
  rw [w592256]
  refine (w796912 w782733 h1 hIs.1).trans ?_
  show (m : ℝ) * (((kl + w202795 : ℕ) : ℝ) * η) ≤ m * (Real.log ε⁻¹ + 2)
  have hl := w149466 hη hε hε' w407437 w794563
  have h2 := Real.log_two_lt_d9
  exact mul_le_mul_of_nonneg_left (by norm_num at h2; linarith) (Nat.cast_nonneg m)

theorem w683519 {η ε : ℝ} (hη : 0 < η) (w018422 : η ≤ 1 / 50) (hε : 0 < ε) (hε' : ε ≤ 1 / 10) {kl w202795 : ℕ}
    (w407437 : w202795 = ⌈Real.log 2 / η⌉₊) (w794563 : kl = ⌈Real.log ε⁻¹ / η⌉₊) :
    Real.exp (((kl + w202795 : ℕ) : ℝ) * η) ≤ 3 / ε := by
  have hl := w149466 hη hε hε' w407437 w794563
  have h32 : 1 - (3 / 2 : ℝ)⁻¹ ≤ Real.log (3 / 2) := Real.one_sub_inv_le_log_of_pos (by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num)] at h32
  norm_num at h32
  calc Real.exp (((kl + w202795 : ℕ) : ℝ) * η) ≤ Real.exp (Real.log ε⁻¹ + Real.log 3) :=
        Real.exp_le_exp.2 (by linarith)
    _ = 3 / ε := by
        rw [Real.exp_add, Real.exp_log (inv_pos.2 hε), Real.exp_log (by norm_num)]
        ring

end w920300.Base.v476997.w492903
