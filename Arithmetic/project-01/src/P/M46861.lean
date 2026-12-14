import P.M10298
import P.M11732
set_option autoImplicit false

theorem w249175.P.w708351 : w249175.w371328 := by
  intro ι Z _ y S k₀ m N J hy hS
  have : Infinite w249175.Q := Infinite.of_injective (Nat.cast : ℕ → w249175.Q) Nat.cast_injective
  have : Nonempty S := hS.to_subtype
  have hy' : ∀ z : S, (fun z : S => y z) z ≠ 0 := fun z => hy z
  have hr : ∀ e, w249175.v857391 e y S = Module.finrank w249175.Q (w249175.P.w939117.w690019 e fun z : S => y z) := fun e => rfl
  have w047994 := fun e => w249175.P.w939117.w881154 (fun z : S => y z) hy' e
  refine ⟨fun e => ?_, fun hN w513829 => ?_⟩
  · simp only [hr]
    exact w047994 e
  · obtain ⟨i, hi, h⟩ := w249175.P.w939117.w251543 (fun i => w249175.v857391 (k₀ + i * m) y S) N J hN
      (by simp only [hr]; exact (w047994 _).1)
      (lt_of_le_of_lt (by simp only [hr]; exact (w047994 _).2.2) w513829)
    refine ⟨i, hi, ?_⟩
    have h' : N * w249175.v857391 (k₀ + (i + 1) * m) y S ≤ (N + 1) * w249175.v857391 (k₀ + i * m) y S := h
    have e1 : k₀ + (i + 1) * m = k₀ + i * m + m := by ring
    rw [e1] at h'
    exact h'
