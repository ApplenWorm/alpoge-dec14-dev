module
public import P.M25131
public import P.M83406
public import P.M42902
public import P.M07097
public import P.M34102

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace w883580.Field
open w357961
namespace w405826
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

theorem w623499 {k : ℕ} (E : h.w555175 k) {Q : ℕ} (hQ : 1 ≤ Q)
    (hg : ∀ v, E.w858857 v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) :
    h.v319926 (E.v892529 ((Q : L), 1)) =
      ∑ j ∈ Finset.range (2 * E.w492462), -h.w445346 ((E.v892529 ((Q : L), 1)).step ((E.w492462 : ℝ) - j)) := by
  have hoff := w904102.w903612 h E hg hQ
  have hI : w904492.w327685 (E.v892529 ((Q : L), 1)) E.w492462 := by
    rw [← E.tov999155.w775319 hoff]
    exact E.tov999155.w093978 hoff.1
  show -∫ a, h.w445346 ((E.v892529 ((Q : L), 1)).step a) = _
  rw [hI.w266065 (fun S => h.w445346 S) h.w896942 h.w415814, Finset.sum_neg_distrib, neg_inj]
  refine Finset.sum_bij' (fun i _ => ((E.w492462 : ℤ) - i).toNat) (fun j _ => (E.w492462 : ℤ) - j) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    simp only [Finset.mem_range]
    omega
  · intro j hj
    simp only [Finset.mem_range] at hj
    simp only [Finset.mem_Ioc]
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    omega
  · intro j _
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    have hz : ((((E.w492462 : ℤ) - i).toNat : ℤ) : ℝ) = (((E.w492462 : ℤ) - i : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg (by omega)]
    have h2 : (E.w492462 : ℝ) - (((E.w492462 : ℤ) - i).toNat : ℝ) = (i : ℝ) := by
      push_cast at hz
      linarith
    rw [h2]

end w405826
end w883580.Field
