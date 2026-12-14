import P.M55354
import P.M19154
import P.M52257

set_option autoImplicit false
noncomputable section
namespace w258468.w177945
open MvPolynomial Set
open w803620 (w392597 w588642 w106561)

theorem v062926 (w606828 : w258468.w334258) (w170514 : w258468.w786402) (w761743 : w803620.w942037) (w102785 : w803620.w866873) : w258468.w719271 := by
  intro s k K _ _ _ _ fg σ _ _ z D w357546 ac ne M _ x l u x1 top w942729 _ w170323 _ j f hf
  obtain ⟨co, w769232⟩ := w606828 k K fg σ z D w357546 (Fin M) x top ac x1 w942729
  have lv := w761743 k K fg σ z D w357546
  choose p p0 hp using fun q : Fin M × (σ → Fin M) => v050344.den (k := k) (fun a => x (q.2 a) / x q.1) f
  obtain ⟨e, he⟩ : ∃ e, ∀ q, (p q).totalDegree ≤ e :=
    ⟨Finset.univ.sup fun q => (p q).totalDegree, fun q => Finset.le_sup (f := fun q => (p q).totalDegree) (Finset.mem_univ q)⟩
  have w942729 : ∀ O m t γ, w588642 D O m t γ → O.valuation f * γ ≤ 1 → w588642 D O m (f * t) 1 := by
    rintro O m t γ ⟨w, h1, h2⟩ h3
    refine ⟨w, h1, ?_⟩
    rw [map_mul]
    exact (mul_le_mul_right h2 _).trans (by rw [← mul_assoc]; exact mul_le_mul_left h3 _)
  have u1 : u ∈ w392597 D l := w106561.2 fun O o => by
    obtain ⟨w, h1, h2⟩ := w170323.2.2.1 O o
    exact ⟨w, h1, h2.trans (mul_le_mul_left (inv_le_one_of_one_le₀ (le_max_left _ _)) _)⟩
  have un : ∀ n, u ^ n ∈ w392597 D (l * n) := fun n => by
    induction n with
    | zero => exact w106561.2 fun O _ => ⟨fun _ => 0, fun _ => O.zero_mem, by simp⟩
    | succ n ih =>
      rw [pow_succ, Nat.mul_succ]
      exact (lv _).2.1 _ (Submodule.mul_mem_mul ih u1)
  refine (isIntegral_of_smul_mem_submodule (w392597 D (l * j * e)) (fun h => ?_) (lv _).1 f fun t ht => ?_).isAlgebraic
  · have h1 := un (j * e)
    rw [← mul_assoc, h] at h1
    exact pow_ne_zero _ w170323.2.1 h1
  refine w769232 _ _ fun O b pd => ?_
  obtain ⟨w, i, w269440, -⟩ := pd.2.2
  obtain ⟨w726233, -, ⟨π, hπ⟩, -⟩ := w102785 k K fg σ O w i w269440
  rcases hf O b π pd hπ with g | g
  · obtain ⟨J, w160708⟩ := co O b pd
    have h1 := (w170514 k K fg σ z D w357546 O _ w726233.2 w160708).2.2 π hπ _ (p0 (b, J))
    obtain ⟨w223984, D', w605472, -⟩ := w160708
    have h2 := (O.valuation_le_one_iff _).2 (hp (b, J) w605472.tb O w726233.2 w223984)
    rw [map_mul, mul_comm] at h2
    exact w942729 O _ t _ (g e t ht)
      ((mul_le_mul_right ((pow_le_pow_right_of_le_one' hπ.2.1.le (he (b, J))).trans h1) _).trans h2)
  · exact w942729 O _ t _ (w106561.1 ht O w726233) (by rw [mul_one]; exact (O.valuation_le_one_iff _).2 g)

end w258468.w177945
