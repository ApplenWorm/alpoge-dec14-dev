module
public import P.M51302
public import P.M01621

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

theorem w613624 (w : w178017) (ω : v052466) {k : ℕ} (E : v746865.w494126 w.A k) (Q : ℕ) {M : ℝ}
    (w083861 : w.d.w387067 2000 E ((Q : ℤ), 1) ≤ M)
    (w975856 : ∀ v : Fin k, w.d.w387067 2000 E (-((v : ℕ) : ℤ), 1) ≤ M) :
    ω.w953472 (((k : ℝ) + 1) * (4 * ((E.w492462 : ℝ) + 1) * M / ω.Λ)) fun P =>
      ∀ E' : w904492.v999155 (w.A.res P).M k, E.w540751 P E' →
        dist (w.A.w420401 P ((E.h w.A.mass).v892529 (v385319 ((Q : ℤ), 1))))
            ((E'.h (w.A.res P).mass).v892529 (((Q : ℤ) : w637941 P), ((1 : ℤ) : w637941 P))) ≤ 1 ∧
        ∀ v : Fin k, dist (w.A.w420401 P ((E.h w.A.mass).v892529 (v385319 (-((v : ℕ) : ℤ), 1))))
            ((E'.h (w.A.res P).mass).v892529 (((-((v : ℕ) : ℤ) : ℤ) : w637941 P), ((1 : ℤ) : w637941 P))) ≤ 1 := by
  classical
  have w181890 : (0 : ℝ) ≤ (E.w492462 : ℝ) := Nat.cast_nonneg _
  set K : ℝ := 1 / (4 * ((E.w492462 : ℝ) + 1)) with w423438
  have w541066 : 0 < K := by rw [w423438]; positivity
  let pt : Option (Fin k) → ℤ × ℤ := fun o => match o with
    | none => ((Q : ℤ), 1)
    | some v => (-((v : ℕ) : ℤ), 1)
  have hM : ∀ o, w.d.w387067 2000 E (pt o) ≤ M := by
    intro o
    cases o with
    | none => exact w083861
    | some v => exact w975856 v
  have key : ∀ o : Option (Fin k), ω.w953472 (4 * ((E.w492462 : ℝ) + 1) * M / ω.Λ) fun P =>
      ∀ E' : w904492.v999155 (w.A.res P).M k, E.w540751 P E' →
        dist (w.A.w420401 P ((E.h w.A.mass).v892529 (v385319 (pt o))))
          ((E'.h (w.A.res P).mass).v892529 (((pt o).1 : w637941 P), ((pt o).2 : w637941 P))) ≤ 1 := by
    intro o
    have hcop : IsCoprime (pt o).1 (pt o).2 := by
      cases o <;> exact isCoprime_one_right
    obtain ⟨-, -, err, w801486, w715613, hdist⟩ := w.w727006.node E (pt o) hcop
    have hB : ∑ P ∈ ω.S, err P * Real.log P ≤ M := (w715613 ω.S).trans (hM o)
    have hm := v052466.w965994 ω err w801486 w541066 hB
    refine v052466.w953472.mono ω hm (le_of_eq ?_) ?_
    · rw [w423438]
      have hΛ : ω.Λ ≠ 0 := ne_of_gt ω.w077387
      have h4 : (4 * ((E.w492462 : ℝ) + 1)) ≠ 0 := by positivity
      field_simp
    · intro P _ hP E' w745764
      have h2 := hdist P E' w745764
      have hlt : 4 * (E.w492462 : ℝ) * err P < 1 := by
        have h1 : 4 * (E.w492462 : ℝ) * err P ≤ 4 * (E.w492462 : ℝ) * K :=
          mul_le_mul_of_nonneg_left hP.le (by positivity)
        have h3 : 4 * (E.w492462 : ℝ) * K < 1 := by
          rw [w423438]
          have hpos : (0 : ℝ) < 4 * ((E.w492462 : ℝ) + 1) := by positivity
          rw [mul_one_div, div_lt_one hpos]
          linarith
        linarith
      have hd := dist_nonneg (x := w.A.w420401 P ((E.h w.A.mass).v892529 (v385319 (pt o))))
        (y := (E'.h (w.A.res P).mass).v892529 (((pt o).1 : w637941 P), ((pt o).2 : w637941 P)))
      nlinarith
  have w264725 := v052466.w600634 ω (Finset.univ : Finset (Option (Fin k)))
    (fun _ => 4 * ((E.w492462 : ℝ) + 1) * M / ω.Λ) _ (fun o _ => key o)
  refine v052466.w953472.mono ω w264725 (le_of_eq ?_) ?_
  · simp [Finset.sum_const, Finset.card_univ, Fintype.card_option]
  · intro P _ hP E' w745764
    refine ⟨?_, fun v => ?_⟩
    · simpa [pt] using hP none (Finset.mem_univ _) E' w745764
    · simpa [pt] using hP (some v) (Finset.mem_univ _) E' w745764

end w883580
