import P.M29773

noncomputable section
namespace w439130.w208215
open Classical w439130.w469703 w439130.w057554

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem w751248 (a : Fin 4 → F) (ζ : F) (hc : D ζ = 0) (i j : Fin 4) :
    v132842 D ![a 0, ζ * a 3, a 2, ζ * a 1] i j = ![1, ζ, 1, ζ] i * ![1, ζ, 1, ζ] j * v132842 D a (![0, 3, 2, 1] i) (![0, 3, 2, 1] j) := by
  fin_cases i <;> fin_cases j <;> simp [v132842, Derivation.leibniz, hc] <;> ring

theorem w359689 {a : Fin 4 → F} (s : w376741.w897359 D a) : w376741.w897359 D ![a 0, a 2, a 1, a 3] := by
  obtain ⟨e, n, ⟨w802905, w538570, w179563⟩, m⟩ := s
  refine ⟨?_, fun k => ?_, ⟨w538570, w802905, ?_⟩, fun k l w794563 => ?_⟩
  · simp; linear_combination e
  · fin_cases k <;> simp [n]
  · simpa using w179563
  · have : v132842 D ![a 0, a 2, a 1, a 3] k l = v132842 D a (![0, 2, 1, 3] k) (![0, 2, 1, 3] l) := by
      fin_cases k <;> fin_cases l <;> simp [v132842]
    rw [this]; apply m
    fin_cases k <;> fin_cases l <;> simp_all

theorem w862565 {a : Fin 4 → F} {ζ : F} (hz : ζ ^ 8 = -1) (hc : D ζ = 0) (s : w376741.w897359 D a) :
    w376741.w897359 D ![a 0, ζ * a 3, a 2, ζ * a 1] := by
  obtain ⟨e, n, ⟨w802905, w538570, w179563⟩, m⟩ := s
  have w333658 : ζ ≠ 0 := by rintro rfl; norm_num at hz
  have w734877 : ∀ x : F, (ζ * x) ^ 8 = -x ^ 8 := fun x => by rw [mul_pow, hz]; ring
  refine ⟨?_, fun k => ?_, ⟨?_, by simpa using w538570, ?_⟩, fun k l w794563 => ?_⟩
  · simp [w734877]; linear_combination e
  · fin_cases k <;> simp [n, w333658]
  · simp [w734877]; intro h; exact w179563 (by linear_combination h)
  · simp [w734877]; intro h; exact w802905 (by linear_combination h)
  · rw [w751248 a ζ hc]
    have w573381 : ∀ k : Fin 4, ![1, ζ, 1, ζ] k ≠ 0 := fun k => by fin_cases k <;> simp [w333658]
    refine mul_ne_zero (mul_ne_zero (w573381 k) (w573381 l)) (m _ _ ?_)
    fin_cases k <;> fin_cases l <;> simp_all

theorem w332847 {a : Fin 4 → F} {ζ : F} (hz : ζ ^ 8 = -1) (hc : D ζ = 0) (s : w376741.w897359 D a) (i : Fin 3) :
    w376741.w897359 D (w376741.w002935 ζ i a) := by
  fin_cases i
  · exact s
  · exact w359689 s
  · exact w862565 hz hc s

theorem w231913 [CharZero K] {a : Fin 4 → F} (hf : v078632 D) (w : w376741.w208598) (s : w376741.w897359 D a) :
    w376741.w103961 K a := by
  obtain ⟨e, n, ⟨w802905, w538570, w179563⟩, m⟩ := s
  have h := w K F D ![1, -1, -1, 1] a hf (fun i => ⟨by fin_cases i <;> simp, n i⟩)
    (by simp [Fin.sum_univ_four]; linear_combination e)
    (fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
      all_goals first
        | exact fun h => w802905 (by linear_combination h)
        | exact fun h => w538570 (by linear_combination h)
        | exact fun h => w179563 (by linear_combination h)
        | exact fun h => w802905 (by linear_combination -h)
        | exact fun h => w538570 (by linear_combination -h)
        | exact fun h => w179563 (by linear_combination -h)
        | exact fun h => w802905 (by linear_combination e + h)
        | exact fun h => w538570 (by linear_combination e + h)
        | exact fun h => w179563 (by linear_combination e + h)
        | exact fun h => w802905 (by linear_combination h - e)
        | exact fun h => w538570 (by linear_combination h - e)
        | exact fun h => w179563 (by linear_combination h - e)
        | exact fun h => w802905 (by linear_combination -h - e)
        | exact fun h => w538570 (by linear_combination -h - e)
        | exact fun h => w179563 (by linear_combination -h - e)
        | exact fun h => w802905 (by linear_combination e - h)
        | exact fun h => w538570 (by linear_combination e - h)
        | exact fun h => w179563 (by linear_combination e - h))
    ⟨0, 1, m 0 1 (by decide)⟩
  exact h.2.1

end
end w439130.w208215
