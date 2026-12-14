import P.M56867
import P.M69451
import P.M47933

namespace w439130.v262029.w374723.w410618
open w439130.V.w618655 w439130.V.w214750 v879065

private theorem w694009 {A G : ℕ → ℕ} (base : w546638 A) (k : ℕ)
    (hG : ∀ b, w126701^[k] A b ≤ G b) : w704523 G :=
  base.2.1 G fun b => by
    have h := base.1.w375972 0 k b
    rw [Nat.zero_add] at h
    exact h.trans (hG b)

private theorem w975665 {K G : ℕ → ℕ} (hK : w767388 K) (hG : ∀ b, w126701 K b ≤ G b) :
    Lift K^[99] G := by
  refine ⟨hK.iterate (by norm_num), fun b => ?_⟩
  have e : 99 * 99 = 99 ^ 2 := by norm_num
  rw [← Function.iterate_mul, e]
  exact (hK.w111181 (by norm_num) b).trans (hG b)

theorem w976370 : w625715 → w439130.V.w214750.w968718 → w699814 := by
  intro all w290733 A base G' hG'
  have hK : w767388 (w126701^[9] A) := base.1.w812168 9
  have w539001 : w236774 (w126701^[9] A) := all A base _ fun _ => le_rfl
  have w509592 : w704523 (w126701^[9] A) := w694009 base 9 fun _ => le_rfl
  have w089379 : w704523 (w126701^[9] A)^[99] :=
    w694009 base 9 fun b => by
      have h := hK.w324033 (i := 1) (j := 99) (b := b) (b' := b) (by norm_num) le_rfl
      rw [Function.iterate_one] at h
      exact h
  have w084537 : w016661 (w126701^[9] A)^[99] :=
    w374404.w233444.quot _ _ ⟨hK, fun _ => le_rfl⟩ w509592.w505422.2.2.1 w539001.1
  have lift : Lift (w126701^[9] A)^[99] G' := w975665 hK fun b => by
    have h := hG' b
    rw [Function.iterate_succ_apply'] at h
    exact h
  exact w290733 w439130.V.v878938.w448752 _ _ lift w084537 w089379.w683356 w089379.w650267

end w439130.v262029.w374723.w410618
