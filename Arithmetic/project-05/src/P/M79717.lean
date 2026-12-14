module
public import Mathlib
public import P.M51105

@[expose] public section

noncomputable section
namespace w387988.w430892.w122540
open Polynomial w439130.V.w618655

theorem w703167 {g : ℕ} {H : MvPolynomial Unit ℤ} (hH : H ≠ 0) (hb : v992012 g H) :
    ∃ p : ℤ[X], p ≠ 0 ∧ p.natDegree ≤ g ∧ (∀ i, |p.coeff i| ≤ 2 ^ g) ∧
      ∀ (A : Type) [CommRing A] (e : A), MvPolynomial.aeval (fun _ : Unit => e) H = aeval e p := by
  classical
  set p := MvPolynomial.uniqueAlgEquiv ℤ Unit H with hp
  have hc : ∀ i, p.coeff i = H.coeff (Finsupp.single () i) := fun i =>
    MvPolynomial.coeff_uniqueAlgEquiv ℤ H i
  refine ⟨p, fun h => hH ((MvPolynomial.uniqueAlgEquiv ℤ Unit).injective (by rw [map_zero]; exact h)), ?_, ?_, ?_⟩
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [hc]
    by_contra h
    have h1 := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.2 h)
    rw [Finsupp.sum_single_index rfl] at h1
    have h2 := hb.1
    omega
  · intro i
    rw [hc]
    by_cases h : Finsupp.single () i ∈ H.support
    · have h1 : |H.coeff (Finsupp.single () i)| = ((H.coeff (Finsupp.single () i)).natAbs : ℤ) :=
        Int.abs_eq_natAbs _
      rw [h1]
      have h2 : (H.coeff (Finsupp.single () i)).natAbs ≤ ∑ a ∈ H.support, (H.coeff a).natAbs :=
        Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) h
      exact_mod_cast h2.trans hb.2
    · rw [MvPolynomial.notMem_support_iff.1 h]
      positivity
  · intro A _ e
    have h : (aeval e).comp (MvPolynomial.uniqueAlgEquiv ℤ Unit).toAlgHom = MvPolynomial.aeval (fun _ : Unit => e) :=
      MvPolynomial.algHom_ext fun u => by
        rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, MvPolynomial.aeval_X, MvPolynomial.X,
          MvPolynomial.uniqueAlgEquiv_monomial]
        simp
    exact (AlgHom.congr_fun h H).symm

theorem w889867 {p : ℤ[X]} (hp : p ≠ 0) {C : ℝ} (hC : ∀ i, (|p.coeff i| : ℝ) ≤ C) {z : ℂ}
    (hz : aeval z p = 0) : ‖(p.leadingCoeff : ℂ) * z‖ ≤ 2 * C := by
  set q := p.map (algebraMap ℤ ℂ) with hq
  have hinj : Function.Injective (algebraMap ℤ ℂ) := (algebraMap ℤ ℂ).injective_int
  have w190203 : q ≠ 0 := (Polynomial.map_ne_zero_iff hinj).2 hp
  have w432456 : q.IsRoot z := by rw [IsRoot.def, hq, eval_map_algebraMap]; exact hz
  have hlt := w432456.norm_lt_cauchyBound w190203
  have w795580 : q.natDegree = p.natDegree := natDegree_map_eq_of_injective hinj p
  have hlc : q.leadingCoeff = (p.leadingCoeff : ℂ) := by
    rw [hq, leadingCoeff_map_of_injective hinj]; rfl
  have w173639 : ∀ i, ‖q.coeff i‖ ≤ C := fun i => by
    rw [hq, coeff_map]
    simpa using hC i
  have w819175 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have ha0 : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 w190203
  have hsup : (((Finset.range q.natDegree).sup fun x => ‖q.coeff x‖₊ : NNReal) : ℝ) ≤ C := by
    have : (Finset.range q.natDegree).sup (‖q.coeff ·‖₊) ≤ (⟨C, w819175⟩ : NNReal) :=
      Finset.sup_le fun i _ => NNReal.coe_le_coe.1 (w173639 i)
    exact NNReal.coe_le_coe.2 this
  have hb : ‖z‖ ≤ C / ‖q.leadingCoeff‖ + 1 := by
    have h1 : (‖z‖₊ : ℝ) ≤ (cauchyBound q : ℝ) := by exact_mod_cast hlt.le
    simp only [cauchyBound, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, coe_nnnorm] at h1
    refine h1.trans ?_
    gcongr
  have w702062 : 0 < ‖q.leadingCoeff‖ := norm_pos_iff.2 ha0
  rw [← hlc, norm_mul]
  calc ‖q.leadingCoeff‖ * ‖z‖ ≤ ‖q.leadingCoeff‖ * (C / ‖q.leadingCoeff‖ + 1) := by gcongr
    _ = C + ‖q.leadingCoeff‖ := by field_simp
    _ ≤ C + C := by
      gcongr
      rw [leadingCoeff]; exact w173639 _
    _ = 2 * C := by ring

end w387988.w430892.w122540
