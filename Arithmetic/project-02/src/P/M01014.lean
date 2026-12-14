import P.M82316

namespace w439130.w902588.w984841

open Module Polynomial IntermediateField
open scoped NNReal Classical

section Helpers

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [w030724 Ω F]

private theorem w524412 (hC : w325526) (y : w877358 Ω F) {c q : Ω} (hc : c ≠ 0)
    {x : F} (h : ¬y.v494659 0 (algebraMap Ω F c / (x - algebraMap Ω F q))) :
    y.v494659 1 (x - algebraMap Ω F q) := by
  by_cases hd : x - algebraMap Ω F q = 0
  · exact Or.inl hd
  have hc' : algebraMap Ω F c ≠ 0 := (_root_.map_ne_zero _).mpr hc
  have w713276 : algebraMap Ω F c / (x - algebraMap Ω F q) ≠ 0 := div_ne_zero hc' hd
  rw [y.w428718 w713276, y.w620740 hC.w633397 hc' hd, hC.w041664 Ω F y c hc] at h
  exact Or.inr (by omega)

private theorem w651334 (hC : w325526) (y : w877358 Ω F) (c q : Ω) {x : F}
    (hx : ¬y.v494659 0 x) : y.v494659 1 (algebraMap Ω F c / (x - algebraMap Ω F q)) := by
  have hd : ¬y.v494659 0 (x - algebraMap Ω F q) := fun h => hx (by
    have h2 := hC.w252861 Ω F y 0 _ _ h (y.w133803 hC.w041664 q)
    rwa [sub_add_cancel] at h2)
  have w579870 : x - algebraMap Ω F q ≠ 0 := fun h0 => hd (Or.inl h0)
  rw [y.w428718 w579870] at hd
  by_cases hc : c = 0
  · exact Or.inl (by simp [hc])
  have hc' : algebraMap Ω F c ≠ 0 := (_root_.map_ne_zero _).mpr hc
  refine Or.inr ?_
  rw [y.w620740 hC.w633397 hc' w579870, hC.w041664 Ω F y c hc]
  omega

private theorem w599676 (hC : w325526) (y : w877358 Ω F) (c q : Ω) {x : F}
    (hx : y.v494659 0 x) (hq : y.val x ≠ q) :
    y.v494659 0 (algebraMap Ω F c / (x - algebraMap Ω F q)) ∧
      y.val (algebraMap Ω F c / (x - algebraMap Ω F q)) = c / (y.val x - q) := by
  have w496932 : y.v494659 0 (x - algebraMap Ω F q) :=
    y.w305260 hC.w633397 hC.w252861 hx (y.w133803 hC.w041664 q)
  have w378460 : y.val (x - algebraMap Ω F q) = y.val x - q := by
    apply y.v994837 hC.w633397 hC.w252861 hC.w041664 hC.w701526
    have h2 : x - algebraMap Ω F q - algebraMap Ω F (y.val x - q) = x - algebraMap Ω F (y.val x) := by
      rw [map_sub]; ring
    rw [h2]
    exact y.w086193 hC.w701526 hx
  have w713276 : y.val x - q ≠ 0 := sub_ne_zero.mpr hq
  have w135205 : ∀ d : F, y.v494659 1 d → y.val d = 0 := fun d hd =>
    y.v994837 hC.w633397 hC.w252861 hC.w041664 hC.w701526 (by rwa [map_zero, sub_zero])
  have w579870 : x - algebraMap Ω F q ≠ 0 := by
    intro h0
    apply w713276
    rw [← w378460, h0]
    exact w135205 0 (Or.inl rfl)
  have w472461 : y.v121985 (x - algebraMap Ω F q) = 0 := by
    have h0 : 0 ≤ y.v121985 (x - algebraMap Ω F q) := (y.w428718 w579870).mp w496932
    by_contra hne'
    have h1 : y.v494659 1 (x - algebraMap Ω F q) := Or.inr (by omega)
    exact w713276 (w378460 ▸ w135205 _ h1)
  have w112245 : y.v494659 0 (algebraMap Ω F c / (x - algebraMap Ω F q)) := by
    by_cases hc : c = 0
    · exact Or.inl (by simp [hc])
    have hc' : algebraMap Ω F c ≠ 0 := (_root_.map_ne_zero _).mpr hc
    exact Or.inr (by rw [y.w620740 hC.w633397 hc' w579870, hC.w041664 Ω F y c hc, w472461]; norm_num)
  refine ⟨w112245, ?_⟩
  have hmul : algebraMap Ω F c / (x - algebraMap Ω F q) * (x - algebraMap Ω F q) = algebraMap Ω F c :=
    div_mul_cancel₀ _ w579870
  have h3 := y.v939105 hC.w633397 hC.w252861 hC.w041664 hC.w701526 w112245 w496932
  rw [hmul, y.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526, w378460] at h3
  rw [eq_div_iff w713276]
  exact h3.symm

private theorem w110273 (hC : w325526) (y : w877358 Ω F) {ι : Type} (s : Finset ι)
    (f : ι → F) (h : ∀ i ∈ s, y.v494659 0 (f i)) : y.val (∑ i ∈ s, f i) = ∑ i ∈ s, y.val (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using y.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526 0
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      y.v854966 hC.w633397 hC.w252861 hC.w041664 hC.w701526 (h j (Finset.mem_insert_self j s))
        (y.w479887 hC.w252861 s 0 f fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

end Helpers

private theorem w967825 {Ω : Type} [Field Ω] {b : Valuation Ω ℝ≥0} {B : Finset Ω}
    {p : Ω × Ω → Ω} (hp : w476805 b B p) {π π' : Ω × Ω} (hπ : π ∈ B.offDiag)
    (hπ' : π' ∈ B.offDiag) (w713276 : π ≠ π') : p π ≠ p π' := by
  intro h
  have h1 := hp.w278090 π hπ π' hπ' w713276
  rw [h, sub_self, map_zero, nonpos_iff_eq_zero, Valuation.zero_iff, sub_eq_zero] at h1
  exact (Finset.mem_offDiag.mp hπ).2.2 h1.symm

theorem w693587 : w223891 := by
  intro hC L Ω F _ _ _ _ _ b hb _ x B p y hp hx
  have hc : ∀ π ∈ B.offDiag, π.2 - π.1 ≠ 0 := fun π hπ =>
    sub_ne_zero.mpr (Finset.mem_offDiag.mp hπ).2.2.symm
  have w107972 := fun {d : F} {c : Ω} (h : y.v494659 1 (d - algebraMap Ω F c)) =>
    y.v994837 hC.w633397 hC.w252861 hC.w041664 hC.w701526 h
  refine ⟨fun hS π hπ => ?_, fun hB => ?_⟩
  · by_contra w937357
    have w952928 : y.val x = p π := w107972 (w524412 hC y (hc π hπ) w937357)
    have w220781 : ∀ π' ∈ B.offDiag.erase π, y.v494659 0 (v445051 x p π') := by
      intro π' hπ'
      obtain ⟨w713276, w475171⟩ := Finset.mem_erase.mp hπ'
      by_contra h'
      have w832881 : y.val x = p π' := w107972 (w524412 hC y (hc π' w475171) h')
      exact w967825 hp w475171 hπ w713276 (w832881.symm.trans w952928)
    apply w937357
    have hsplit : v445051 x p π = (∑ π ∈ B.offDiag, v445051 x p π) - ∑ π' ∈ B.offDiag.erase π, v445051 x p π' := by
      rw [← Finset.add_sum_erase B.offDiag (v445051 x p) hπ]
      ring
    rw [hsplit]
    exact y.w305260 hC.w633397 hC.w252861 hS (y.w479887 hC.w252861 _ 0 _ w220781)
  · by_cases hx0 : y.v494659 0 x
    · have ha := hB hx0
      have hreg : ∀ π ∈ B.offDiag, y.v494659 0 (v445051 x p π) ∧
          y.val (v445051 x p π) = (π.2 - π.1) / (y.val x - p π) := by
        intro π hπ
        refine w599676 hC y _ _ hx0 fun h => ?_
        have h1 := hp.off π hπ _ ha
        rw [← h, sub_self, map_zero, nonpos_iff_eq_zero, Valuation.zero_iff] at h1
        exact hc π hπ h1
      refine ⟨y.w479887 hC.w252861 _ 0 _ fun π hπ => (hreg π hπ).1, ?_⟩
      rw [w110273 hC y _ _ fun π hπ => (hreg π hπ).1]
      refine Valuation.map_sum_le b fun π hπ => ?_
      rw [(hreg π hπ).2, map_div₀]
      have h1 : b (π.2 - π.1) ≤ b (y.val x - p π) := by
        rw [Valuation.map_sub_swap b (y.val x)]
        exact hp.off π hπ _ ha
      exact div_le_one_of_le₀ h1 zero_le
    · have h1 : y.v494659 1 (∑ π ∈ B.offDiag, v445051 x p π) :=
        y.w479887 hC.w252861 _ 1 _ fun π _ => w651334 hC y _ _ hx0
      refine ⟨y.w826404 (by norm_num) h1, ?_⟩
      have h2 : y.val (∑ π ∈ B.offDiag, v445051 x p π) = 0 := w107972 (by rwa [map_zero, sub_zero])
      rw [h2, map_zero]
      exact zero_le

end w439130.w902588.w984841
