module
public import P.M15964
import Mathlib.Algebra.MonoidAlgebra.Grading

public section

noncomputable section

namespace w439130.w611278.v100749

open w768258 DirectSum

variable {ι B : Type*} [Fintype ι] [CommRing B]

private def v495627 (ι : Type*) [Fintype ι] : (ι → ℤ) →+ ℤ where
  toFun a := ∑ i, a i
  map_zero' := by simp
  map_add' _ _ := by simp [Finset.sum_add_distrib]

private lemma w032187 {m : ℤ} {f : w529999 ι B} :
    f ∈ AddMonoidAlgebra.gradeBy B (v495627 ι) m ↔ w257541 m f :=
  Iff.rfl

private lemma w298340 (f : w529999 ι B) (d : ℤ) (a : ι → ℤ) :
    (decompose (AddMonoidAlgebra.gradeBy B (v495627 ι)) f d : w529999 ι B).coeff a =
      if v495627 ι a = d then f.coeff a else 0 := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [decompose_add, add_apply, Submodule.coe_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, hf, hg]
    split_ifs <;> simp
  | single b r =>
    rw [AddMonoidAlgebra.GradesBy.decompose_single, of_apply]
    by_cases hb : v495627 ι b = d
    · subst hb
      by_cases hab : b = a
      · subst hab
        simp
      · simp [hab]
    · simp only [hb, dite_false, ZeroMemClass.coe_zero, AddMonoidAlgebra.coeff_zero,
        Finsupp.coe_zero, Pi.zero_apply]
      split_ifs with ha
      · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        split_ifs with h
        · exact absurd (h ▸ ha) hb
        · rfl
      · rfl

private lemma w763921 {J : Finset ι} {f : w529999 ι B} (hf : w964890 J f) (d : ℤ) :
    w964890 J
      (decompose (AddMonoidAlgebra.gradeBy B (v495627 ι)) f d : w529999 ι B) := by
  intro a ha
  rw [Finsupp.mem_support_iff, w298340] at ha
  split_ifs at ha
  · exact hf a (Finsupp.mem_support_iff.2 ha)
  · exact absurd rfl ha

private lemma w374513 {p : MvPolynomial ι B} {n : ℕ} (hp : p.IsHomogeneous n) :
    w257541 n (w663971 ι B p) := by
  intro a ha
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support ha)
  have hn : (e.degree : ℤ) = n := by
    rw [Finsupp.degree_eq_weight_one]
    exact_mod_cast hp (Finsupp.mem_support_iff.1 he)
  rw [Finsupp.degree_eq_sum] at hn
  simpa [w277173] using hn

theorem w514023 : w199100 := by
  intro ι B _ _ C j J m u hu hw
  set 𝒢 := AddMonoidAlgebra.gradeBy B (v495627 ι)
  set D := (C.diff j).map (w663971 ι B)
  have hD : ∀ k l, D k l ∈ 𝒢 (C.twist (j + 1) l - C.twist j k) := by
    intro k l
    by_cases h0 : C.diff j k l = 0
    · simp [D, h0]
    obtain ⟨n, hn, hh⟩ := C.homogeneous j k l h0
    rw [← hn]
    exact w374513 hh
  refine ⟨fun l => decompose 𝒢 (u l) (C.v387757 (j + 1) m l),
    fun l => w763921 (hu l) _, fun l => (decompose 𝒢 (u l) _).2, ?_⟩
  ext k : 1
  have key : ∀ l, (decompose 𝒢 (D k l * u l) (C.v387757 j m k) : w529999 ι B) =
      D k l * decompose 𝒢 (u l) (C.v387757 (j + 1) m l) := by
    intro l
    have w795580 : C.v387757 j m k = (C.twist (j + 1) l - C.twist j k) + C.v387757 (j + 1) m l := by
      simp only [v387757]
      ring
    rw [w795580, coe_decompose_mul_add_of_left_mem 𝒢 (hD k l)]
  rw [← decompose_of_mem_same 𝒢 (w032187.2 (hw k))]
  simp only [Matrix.mulVec, dotProduct, decompose_sum, DirectSum.sum_apply,
    Submodule.coe_sum, key]

end w439130.w611278.v100749
