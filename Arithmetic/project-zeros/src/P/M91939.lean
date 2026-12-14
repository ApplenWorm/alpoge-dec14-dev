module

public import P.M19487
public import P.M34132

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w651662

open w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857 w920300.v493898

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def v633381 (a : ℝ≥0) (U : Set ℝ) (e' : ℕ) (μ : ℝ) : ℝ≥0 := U.indicator (fun μ => (min (a : ℝ) (e' * μ)).toNNReal) μ

def w915658 (r : ℕ) (a : ℝ≥0) (U : Set ℝ) (e' : ℕ) (b : ℕ → ℝ → ℝ≥0) : w228079 r := fun i j μ =>
  ((r - (i : ℕ) : ℕ) : ℝ≥0) * v633381 a U e' μ * b j μ

def w713380 (r : ℕ) (a : ℝ≥0) (U : Set ℝ) (e' : ℕ) (b c : ℕ → ℝ → ℝ≥0) : w228079 r := fun i j μ =>
  ((r - (i : ℕ) : ℕ) : ℝ≥0) * (a - v633381 a U e' μ) * b j μ + a * c j μ

end w920300.w651662

namespace w920300.w651662.w834353

open w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857 w920300.v493898 w920300.w651662

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem w812038 (a : ℝ≥0) (U : Set ℝ) (e' : ℕ) (μ : ℝ) : v633381 a U e' μ ≤ a := by
  classical
  unfold v633381
  by_cases hμ : μ ∈ U
  · simp only [Set.indicator_apply, if_pos hμ]
    exact Real.toNNReal_le_iff_le_coe.2 (min_le_left _ _)
  · simp [Set.indicator_apply, hμ]

theorem w186813 (a : ℝ≥0) (U : Set ℝ) (e' : ℕ) (μ : ℝ) : v633381 a U e' μ ≤ ((e' : ℝ) * μ).toNNReal := by
  classical
  unfold v633381
  by_cases hμ : μ ∈ U
  · simp only [Set.indicator_apply, if_pos hμ]
    exact Real.toNNReal_le_toNNReal (min_le_right _ _)
  · simp [Set.indicator_apply, hμ]

theorem w748824 (a : ℝ≥0) {U : Set ℝ} (hU : MeasurableSet U) (e' : ℕ) : Measurable (v633381 a U e') := by
  unfold v633381
  exact (Measurable.real_toNNReal (measurable_const.min (measurable_const.mul measurable_id))).indicator hU

theorem w860601 (L : w325693 p n) {U : Set ℝ} (hU : MeasurableSet U) (r e' : ℕ) :
    w192414 n (w915658 r L.a U e' L.b) := by
  intro i
  refine ⟨fun j => ?_, ⟨(r : ℝ≥0) * L.a, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · exact (measurable_const.mul (w748824 L.a hU e')).mul (L.w118035.1 j)
  · simp only [w915658]
    calc ((r - (i : ℕ) : ℕ) : ℝ≥0) * v633381 L.a U e' μ * L.b j μ ≤ (r : ℝ≥0) * L.a * 1 :=
          mul_le_mul' (mul_le_mul' (Nat.cast_le.2 (Nat.sub_le r i)) (w812038 _ _ _ _)) (L.w478416 j μ)
      _ = (r : ℝ≥0) * L.a := mul_one _
  · simp only [w915658]
    exact mul_le_mul' le_rfl (L.w118035.2.2.1 j μ)
  · funext μ
    simp [w915658, L.w118035.2.2.2 j (L.w795644.trans hj)]

theorem w950055 (L : w325693 p n) {U : Set ℝ} (hU : MeasurableSet U) (r e' : ℕ) :
    w192414 n (w713380 r L.a U e' L.b L.c) := by
  intro i
  obtain ⟨w708367, hBc⟩ := L.w510227.2.1
  refine ⟨fun j => ?_, ⟨(r : ℝ≥0) * L.a + L.a * w708367, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · exact ((measurable_const.mul (measurable_const.sub (w748824 L.a hU e'))).mul
      (L.w118035.1 j)).add (measurable_const.mul (L.w510227.1 j))
  · simp only [w713380]
    refine add_le_add ?_ (mul_le_mul' le_rfl (hBc j μ))
    calc ((r - (i : ℕ) : ℕ) : ℝ≥0) * (L.a - v633381 L.a U e' μ) * L.b j μ ≤ (r : ℝ≥0) * L.a * 1 :=
          mul_le_mul' (mul_le_mul' (Nat.cast_le.2 (Nat.sub_le r i)) tsub_le_self) (L.w478416 j μ)
      _ = (r : ℝ≥0) * L.a := mul_one _
  · simp only [w713380]
    exact add_le_add (mul_le_mul' le_rfl (L.w118035.2.2.1 j μ)) (mul_le_mul' le_rfl (L.w510227.2.2.1 j μ))
  · funext μ
    simp [w713380, L.w118035.2.2.2 j (L.w795644.trans hj), L.w510227.2.2.2 j (L.w795644.trans hj)]

theorem w754240 (r : ℕ) (i : Fin r) : w920300.w047857.w687699 r i.succ = w920300.w047857.w687699 r i.castSucc - 1 := by
  simp only [w920300.w047857.w687699, Fin.val_succ, Fin.coe_castSucc]
  push_cast
  ring

end w920300.w651662.w834353

namespace w920300.w651662

open w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857 w920300.v493898

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem w599409 (L : w325693 p n) {B : Set ℝ} (hB : w129042 L B) {r : ℕ} (hrp : r < p) {e : ℕ} (he : Odd e)
    (e' : ℕ) :
    w192414 n (w915658 r L.a (w861882 L.a B e) e' L.b) ∧ w192414 n (w713380 r L.a (w861882 L.a B e) e' L.b L.c) ∧
      w518834 p (w915658 r L.a (w861882 L.a B e) e' L.b) ∧ w518834 p (w713380 r L.a (w861882 L.a B e) e' L.b L.c) ∧
      (w915658 r L.a (w861882 L.a B e) e' L.b + w713380 r L.a (w861882 L.a B e) e' L.b L.c = L.a • w631223 r L.b L.c) ∧
      (e' = 0 → w915658 r L.a (w861882 L.a B e) e' L.b = 0) ∧
      (∀ (i : Fin r) (j : ℕ), ∀ μ ∈ w357961.w560388.v383305 p,
        w915658 r L.a (w861882 L.a B e) e' L.b i.castSucc j μ ≤
          w915658 r L.a (w861882 L.a B e) e' L.b i.succ j μ + ((e' : ℝ) * μ).toNNReal) ∧
      w948984 p (w130026 r L.a L.c L.w675108 B e) := by
  classical
  have hU : MeasurableSet (w861882 L.a B e) := w283786.w418294 _ hB.1 e
  refine ⟨w834353.w860601 L hU r e', w834353.w950055 L hU r e', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j μ _
    simp only [w915658]
    refine mul_le_mul' (mul_le_mul' (Nat.cast_le.2 (Nat.sub_le_sub_left ?_ r)) le_rfl) le_rfl
    simp [Fin.val_succ]
  · intro i j μ _
    simp only [w713380]
    refine add_le_add (mul_le_mul' (mul_le_mul' (Nat.cast_le.2 (Nat.sub_le_sub_left ?_ r)) le_rfl) le_rfl) le_rfl
    simp [Fin.val_succ]
  · funext i j μ
    have h := add_tsub_cancel_of_le (w834353.w812038 L.a (w861882 L.a B e) e' μ)
    simp only [w915658, w713380, w631223, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc _ = ((r - (i : ℕ) : ℕ) : ℝ≥0) * (v633381 L.a (w861882 L.a B e) e' μ + (L.a - v633381 L.a (w861882 L.a B e) e' μ)) *
          L.b j μ + L.a * L.c j μ := by ring
      _ = _ := by rw [h]; ring
  · rintro rfl
    funext i j μ
    simp [w915658, v633381, Set.indicator_apply, min_eq_right L.a.coe_nonneg]
  · intro i j μ _
    simp only [w915658]
    have hi : r - (i.castSucc : ℕ) = r - (i.succ : ℕ) + 1 := by
      have := i.isLt
      simp only [Fin.val_succ, Fin.coe_castSucc]
      omega
    rw [hi, Nat.cast_add, Nat.cast_one, add_mul, add_mul, one_mul, add_le_add_iff_left]
    calc v633381 L.a (w861882 L.a B e) e' μ * L.b j μ ≤ v633381 L.a (w861882 L.a B e) e' μ * 1 :=
          mul_le_mul' le_rfl (L.w478416 j μ)
      _ = v633381 L.a (w861882 L.a B e) e' μ := mul_one _
      _ ≤ _ := w834353.w186813 _ _ _ _
  · refine ⟨fun i j μ _ => ?_, fun i j μ _ => ?_⟩
    · by_cases hμ : μ ∈ w861882 (L.a : ℝ) B e
      · by_cases hj : j < L.w675108
        · simp only [w130026, Set.indicator_apply, if_pos hμ, if_pos hj]
          refine Real.toNNReal_le_toNNReal (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (le_max_left _ _)))
          rw [w834353.w754240]
          linarith
        · simp [w130026, Set.indicator_apply, hμ, hj]
      · simp [w130026, Set.indicator_apply, hμ]
    · by_cases hμ : μ ∈ w861882 (L.a : ℝ) B e
      · by_cases hj1 : j + 1 < L.w675108
        · have hj : j < L.w675108 := by omega
          simp only [w130026, Set.indicator_apply, if_pos hμ, if_pos hj, if_pos hj1]
          apply Real.toNNReal_le_toNNReal
          have hB' : μ ∈ B := hμ.1.1
          have hhi : μ ∉ w118222 (L.a    : ℝ) := hμ.1.2
          have hb1 : L.b j μ = 1 :=      by rw [hB.2 j μ hhi, if_pos ⟨hj, hB'⟩]
          have w764736 := L.w898692 j μ
          rw [hb1] at w764736
          have hc : (1 : ℝ) + (L.c (j    + 1) μ : ℝ) ≤ (L.c j μ : ℝ) := by exact_mod_cast w764736
          have hlt : μ < 0.76 * (L.a     : ℝ) := by
            simp only [w118222, Set.mem_setOf_eq, not_le] at hhi
            exact hhi
          have ha : (0 : ℝ) < L.a :=     L.a_pos
          have hg : w778375 (L.a : ℝ) e μ ≤ 3 * L.a := by
            refine max_le (by positivity) ?_
            have := abs_nonneg ((L.a     : ℝ) - e * μ)
            linarith
          rw [w834353.w754240]
          nlinarith
        · simp [w130026, Set.indicator_apply, hμ, hj1]
      · simp [w130026, Set.indicator_apply, hμ]

end w920300.w651662
