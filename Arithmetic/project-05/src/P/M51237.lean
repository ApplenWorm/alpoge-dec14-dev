module
public import P.M03587

@[expose] public section

namespace w387988.w206840

open NumberField Module w351061 Polynomial

section Field

variable {F : Type} [Field F] [NumberField F]

private theorem w445240 (P : MvPolynomial (Fin 2) F) :
    ∃ g : ℕ, ∀ m, ht (P.coeff m) ≤ g := by
  obtain ⟨g, hg⟩ := exists_nat_ge (∑ m ∈ P.support, ht (P.coeff m))
  refine ⟨g, fun m ↦ ?_⟩
  by_cases hm : m ∈ P.support
  · exact (Finset.single_le_sum (fun _ _ ↦ w552000 _) hm).trans hg
  · rw [MvPolynomial.notMem_support_iff.mp hm, w158926]
    exact Nat.cast_nonneg g

private theorem w426947 {d : ℕ} (f : w804548 F d) (β : F) :
    ∃ g : ℕ, finrank ℚ F ≤ g ∧ w163568 g f ∧ ht β ≤ g := by
  choose c hc using fun e ↦ w445240 (f.form e)
  obtain ⟨b, hb⟩ := exists_nat_ge (ht β)
  have hle (e : Fin 2) : (f.form e).totalDegree + c e ≤ ∑ e, ((f.form e).totalDegree + c e) :=
    Finset.single_le_sum (f := fun e ↦ (f.form e).totalDegree + c e)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ e)
  refine ⟨finrank ℚ F + d + b + ∑ e, ((f.form e).totalDegree + c e), by omega,
    ⟨by omega, fun e ↦ ⟨by linarith [hle e], fun m ↦ (hc e m).trans ?_⟩⟩, hb.trans ?_⟩
  · exact_mod_cast (show c e ≤ _ by linarith [hle e])
  · exact_mod_cast (show b ≤ _ by omega)

end Field

private theorem w772986 (f : ℤ[X]) : ∃ g, w694128 g f := by
  refine ⟨f.natDegree + ∑ i ∈ f.support, (f.coeff i).natAbs, Nat.le_add_right _ _, fun i ↦ ?_⟩
  by_cases hi : i ∈ f.support
  · have := Finset.single_le_sum (f := fun i ↦ (f.coeff i).natAbs) (fun _ _ ↦ Nat.zero_le _) hi
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (show (f.coeff i).natAbs ≤ _ by omega)
  · rw [notMem_support_iff.mp hi, abs_zero]
    exact Int.natCast_nonneg _

theorem w952250 : w371991 := by
  refine ⟨fun F _ _ B ↦ ⟨fun h d f α β hd hα hfin w965006 ↦ ?_, fun h d f α β hd hα hfin w266278 ↦ ?_⟩,
    fun B h f α hd hf hinf ↦ ?_⟩
  · obtain ⟨g, hF, hf, hβ⟩ := w426947 f β
    exact ⟨B g, h g hF d f α β hd hf hβ hα hfin w965006⟩
  · obtain ⟨g, hF, hf, hβ⟩ := w426947 f β
    exact ⟨B g, h g hF d f α β hd hf hβ hα hfin w266278⟩
  · obtain ⟨g, hg⟩ := w772986 f
    exact ⟨B g, h g f α hg hd hf hinf⟩

end w387988.w206840
