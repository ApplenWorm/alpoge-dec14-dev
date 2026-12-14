import Mathlib
import P.M33870
import P.M36118
import P.M62525

namespace v648205

namespace w507089

namespace v043024

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

open scoped Classical in
noncomputable def v396254 (χ : w471688 K M m →* ℂˣ) (I : Ideal (𝓞 K)) : ℂ :=
  if h : I ≠ ⊥ ∧ IsCoprime I m then (χ (w840589 h) : ℂ) else 0

noncomputable def w056587 (χ : w471688 K M m →* ℂˣ) : Finset {v : InfinitePlace K // v.IsReal} :=
  (w272782 χ).choose

theorem w418709 (χ : w471688 K M m →* ℂˣ) : v396254 χ ⊤ = 1 := by
  unfold v396254
  rw [dite_eq_left (w067565 m), w533712, map_one, Units.val_one]

theorem w726776 (χ : w471688 K M m →* ℂˣ) (I J : Ideal (𝓞 K)) :
    v396254 χ (I * J) = v396254 χ I * v396254 χ J := by
  unfold v396254
  by_cases hI : I ≠ ⊥ ∧ IsCoprime I m
  · by_cases w513829 : J ≠ ⊥ ∧ IsCoprime J m
    · rw [dite_eq_left (w272714 hI w513829), dite_eq_left hI, dite_eq_left w513829, w368251 hI w513829, map_mul,
        Units.val_mul]
    · rw [dite_eq_left hI, dite_eq_right w513829, mul_zero, dite_eq_right]
      rintro ⟨h0, hc⟩
      apply w513829
      refine ⟨?_, (IsCoprime.mul_left_iff.mp hc).2⟩
      rintro rfl
      exact h0 (by rw [Ideal.mul_bot])
  · rw [dite_eq_right hI, zero_mul, dite_eq_right]
    rintro ⟨h0, hc⟩
    apply hI
    refine ⟨?_, (IsCoprime.mul_left_iff.mp hc).1⟩
    rintro rfl
    exact h0 (by rw [Ideal.bot_mul])

theorem w462620 [Finite (w471688 K M m)] (χ : w471688 K M m →* ℂˣ) (I : Ideal (𝓞 K)) :
    ‖v396254 χ I‖ ≤ 1 := by
  have := w590937 K M m
  unfold v396254
  split_ifs with h
  · exact (w184596 _ _).le
  · rw [norm_zero]
    exact zero_le_one

theorem w181467 (χ : w471688 K M m →* ℂˣ) (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    v396254 χ I = 0 ↔ ¬ IsCoprime I m := by
  unfold v396254
  constructor
  · intro h hc
    rw [dite_eq_left ⟨hI, hc⟩] at h
    exact Units.ne_zero _ h
  · intro hc
    rw [dite_eq_right]
    rintro ⟨_, h⟩
    exact hc h

theorem w675343 (χ : w471688 K M m →* ℂˣ) (a : 𝓞 K) (ha : a ≠ 0) (h1 : a - 1 ∈ m) :
    v396254 χ (Ideal.span {a}) = ∏ v ∈ w056587 χ, w527396 (embedding_of_isReal v.2 (a : K)) := by
  unfold v396254 w056587
  rw [dite_eq_left (w901511 ha h1)]
  exact (w272782 χ).choose_spec a ha h1

end v043024

end w507089

end v648205
