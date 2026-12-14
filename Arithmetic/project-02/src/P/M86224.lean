import P.M98008

noncomputable section

open scoped LaurentSeries

namespace w439130.w705092.w541206.w911996.w047029

open w267896

variable {k : Type} [Field k]

theorem v560693 {g : ℕ} (hn : ∀ n : ℕ, 0 < n → n ≤ 4 * g + 1 → (n : k) ≠ 0) (Y : ℕ → k⸨X⸩)
    (hY : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), w371391 j (Y j))
    (hrel : ∀ j ∈ Set.Icc (2 * g) (4 * g), Y (j + 1) ^ j = Y j ^ (j + 1)) :
    ∃ T : k⸨X⸩, w371391 1 T ∧ ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), T ^ j = Y j := by
  have h0 : 2 * g ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨le_rfl, by omega⟩
  have h1 : 2 * g + 1 ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨by omega, by omega⟩
  have w597482 := hY _ h0
  have w722820 := hY _ h1
  have w741114 : Y (2 * g) ≠ 0 := (w532035.mp w597482).1
  set T := Y (2 * g + 1) * (Y (2 * g))⁻¹ with w954161
  have hT : T * Y (2 * g) = Y (2 * g + 1) := by rw [w954161, mul_assoc, inv_mul_cancel₀ w741114, mul_one]
  have hTm : w371391 1 T := by
    have := w760046 (a := 2 * g + 1) (b := 2 * g) (by omega) (hT ▸ w722820) w597482
    simpa using this
  have w404670 : T ≠ 0 := (w532035.mp hTm).1
  have w944431 : T ^ (2 * g) = Y (2 * g) := by
    have e := hrel _ ⟨le_rfl, by omega⟩
    have : T ^ (2 * g) * Y (2 * g) ^ (2 * g) = Y (2 * g) * Y (2 * g) ^ (2 * g) := by
      rw [← mul_pow, hT, e, pow_succ, mul_comm]
    exact mul_right_cancel₀ (pow_ne_zero _ w741114) this
  have w828013 : T ^ (2 * g + 1) = Y (2 * g + 1) := by rw [pow_succ, w944431, mul_comm, hT]
  have step : ∀ j, 2 * g + 1 ≤ j → j ≤ 4 * g + 1 → T ^ j = Y j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _; exact w828013
    | succ j hj ih =>
      intro hj'
      have ih := ih (by omega)
      have w295639 := hY (j + 1) ⟨by omega, hj'⟩
      have w022437 : w371391 (j + 1) (T ^ (j + 1)) := by simpa using w510329 hTm (j + 1)
      have w833161 : T ^ (j + 1) ≠ 0 := pow_ne_zero _ w404670
      set e := Y (j + 1) * (T ^ (j + 1))⁻¹ with w768611
      have he : e * T ^ (j + 1) = Y (j + 1) := by rw [w768611, mul_assoc, inv_mul_cancel₀ w833161, mul_one]
      have hem : w371391 0 e := by
        have := w760046 (a := j + 1) (b := j + 1) le_rfl (he ▸ w295639) w022437
        simpa using this
      have w462571 : e ^ j = 1 := by
        have h := hrel j ⟨by omega, by omega⟩
        rw [← he, ← ih, mul_pow, ← pow_mul, ← pow_mul, mul_comm (j + 1) j] at h
        exact (mul_eq_right₀ (pow_ne_zero _ w404670)).mp h
      rw [← he, w753154 hem (hn j (by omega) (by omega)) w462571, one_mul]
  refine ⟨T, hTm, fun j hj => ?_⟩
  rcases Nat.eq_or_lt_of_le hj.1 with h | h
  · rw [← h]; exact w944431
  · exact step j h hj.2

theorem w591062 {g : ℕ} (A : Subalgebra k k⸨X⸩) (hn : ∀ n : ℕ, 0 < n → n ≤ 4 * g + 1 → (n : k) ≠ 0)
    (Y : ℕ → k⸨X⸩) (hY : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Y j ∈ A ∧ w371391 j (Y j))
    (hrel : ∀ j ∈ Set.Icc (2 * g) (4 * g), Y (j + 1) ^ j = Y j ^ (j + 1)) :
    ∃ T : k⸨X⸩, w371391 1 T ∧ ∀ j ≥ 2 * g, T ^ j ∈ A := by
  obtain ⟨T, hT, hTY⟩ := v560693 hn Y (fun j hj => (hY j hj).2) hrel
  refine ⟨T, hT, fun j hj => ?_⟩
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases hj' : j ≤ 4 * g + 1
    · rw [hTY j ⟨hj, hj'⟩]; exact (hY j ⟨hj, hj'⟩).1
    · have e : j = (2 * g + 1) + (j - (2 * g + 1)) := by omega
      rw [e, pow_add]
      exact A.mul_mem (by rw [hTY _ ⟨by omega, by omega⟩]; exact (hY _ ⟨by omega, by omega⟩).1)
        (ih _ (by omega) (by omega))

end w439130.w705092.w541206.w911996.w047029
