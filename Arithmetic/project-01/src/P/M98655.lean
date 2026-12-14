module
public import P.M48802

@[expose] public section

noncomputable section
namespace w439130.w611278.v274497

public theorem w500059 : w997902 → w941874 → w497107 → w725435 → w783048 := by
  intro k w290733 basis sep
  unfold w783048 w254812 w048449
  intro _ K _ J _ s w T E M hT hE w802460 hM F _ _ g x ζ hx hζ w875972
  obtain ⟨w₀, hw₀⟩ := (k.w827251 K (algebraMap K _)).2.1 s
  have hvc : ∀ c : K, w.comap ζ (algebraMap K F c) = s.v (algebraMap K _ c) := by
    intro c
    rw [Valuation.comap_apply, ← RingHom.comp_apply, hζ]
    exact ((w290733 s J).2 w T hT).2.1 _
  obtain ⟨T', w105785, w226442, w307043⟩ := sep K J s w T E M hT hE w802460 hM F g x ζ hx hζ w875972
  obtain ⟨w107972, -⟩ := basis K J s w T E M hT hE w802460 hM F g x ζ hx hζ w875972
  have heq := (w.comap ζ).isEquiv_valuation_valuationSubring
  have w685657 : w481207 w₀ T' (w.comap ζ).valuationSubring := by
    intro P
    rw [Valuation.mem_valuationSubring_iff, w226442 P, Finset.sup_le_iff]
    constructor
    · intro h d
      by_cases hd : d ∈ P.support
      · have hd' := h d hd
        rw [Valuation.comap_apply, hvc] at hd'
        exact (hw₀ _).1 hd'
      · rw [MvPolynomial.notMem_support_iff.1 hd]
        simp
    · intro h d _
      rw [Valuation.comap_apply, hvc]
      exact (hw₀ _).2 (h d)
  obtain ⟨O', w494166, w003287⟩ := k.w026205 K F g w₀ (w.comap ζ).valuationSubring T' w105785.1
    w105785.2 w685657 (fun y => (w107972 y).imp fun _ hc => heq.eq_iff.1 hc) fun y hy => by
      obtain ⟨q, hq, hlt, w313712⟩ := (w307043 y).2 hy
      exact ⟨q, fun i => ⟨(hq i).2, (hq i).1⟩, heq.lt_one_iff_lt_one.1 hlt, heq.eq_one_iff_eq_one.1 w313712⟩
  refine ⟨O', w003287.smooth, fun y hy => ?_⟩
  have hy' : y ∈ ((w.comap ζ).valuationSubring : Set F) := w494166 ▸ hy
  exact hy'

end w439130.w611278.v274497
