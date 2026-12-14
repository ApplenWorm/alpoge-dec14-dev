import P.M33989
import P.M19154
import P.M52257

set_option autoImplicit false
noncomputable section
namespace w258468.w069090.W
open MvPolynomial Set
open w803620 (w392597 w588642 w106561)
open w258468.w177945

theorem v062926 (w059429 : w258468.W.w943397) (w170514 : w258468.w786402) (w761743 : w803620.w942037) (w102785 : w803620.w866873) : w258468.W.w719271 := by
  intro s k K _ _ _ _ fg σ _ _ z D w357546 _ _ _ M _ x l u x1 top w769232 rel w170323 _ j f hf
  have lv := w761743 k K fg σ z D w357546
  choose p p0 hp using fun q : Fin M × (σ → Fin M) => v050344.den (k := k) (fun a => x (q.2 a) / x q.1) f
  obtain ⟨e, he⟩ : ∃ e, ∀ q, (s + 1) * (p q).totalDegree ≤ e :=
    ⟨Finset.univ.sup fun q => (s + 1) * (p q).totalDegree, fun q => Finset.le_sup (f := fun q => (s + 1) * (p q).totalDegree) (Finset.mem_univ q)⟩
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
  refine w769232 _ _ fun O b J go => ?_
  obtain ⟨w, i, w269440, -⟩ := go.1.2.2
  obtain ⟨w726233, -, ⟨π, hπ⟩, -⟩ := w102785 k K fg σ O w i w269440
  rcases hf O b J π go hπ with g | g
  · have l := he (b, J)
    rw [add_mul, one_mul] at l
    obtain ⟨tb, h1⟩ : IsTranscendenceBasis k (fun a => x (J a) / x b) ∧ O.valuation π ^ e ≤ O.valuation (aeval (fun a => x (J a) / x b) (p (b, J))) := by
      rcases go.2 with w160708 | ⟨r, i', d⟩
      · exact ⟨w160708.2.elim fun _ h => h.1.tb, (pow_le_pow_right_of_le_one' hπ.2.1.le (le_of_add_le_right l)).trans ((w170514 k K fg σ z D w357546 O _ w726233.2 w160708).2.2 π hπ _ (p0 (b, J)))⟩
      · exact ⟨d.1, (pow_le_pow_right_of_le_one' hπ.2.1.le (le_of_add_le_left l)).trans (((w059429 k K fg σ z D w357546 _ x top s _ i' x1 rel r).2 O π d hπ).1 _ (p0 (b, J)))⟩
    have h2 := (O.valuation_le_one_iff _).2 (hp (b, J) tb O w726233.2 fun a => go.1.2.1 _)
    rw [map_mul, mul_comm] at h2
    exact w942729 O _ t _ (g e t ht) ((mul_le_mul_right h1 _).trans h2)
  · exact w942729 O _ t _ (w106561.1 ht O w726233) (by rw [mul_one]; exact (O.valuation_le_one_iff _).2 g)

end w258468.w069090.W
