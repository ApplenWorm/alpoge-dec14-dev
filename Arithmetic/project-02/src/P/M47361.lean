import P.M10377

noncomputable section

namespace w439130.w705092.v651840

open w772194 (w566298 w316825 w095509 w823998)

theorem w280938 : w247639 := by
  intro w225748 w190033 w465776 limit
  obtain ⟨c, hc⟩ := w465776
  refine ⟨c, ?_⟩
  intro n Y _ _ C a Δ φ f M hC hbase w905566 hanti hf hM
  obtain ⟨B, w175565, w438867, hB⟩ := w190033 (n + 1) Δ
  have hloc : ∀ k, ∃ F, (C.v243971 (B k)).w750543 F ∧
      (∀ x, C.p x ∈ B k → w282760 a (C.p x) = 0 → F x = f x) ∧
      ∫⁻ x in C.p ⁻¹' B k, wt F (φ k + 2 • C.α) x ∂C.μ ≤
        c * ENNReal.ofReal (1 + w772194.w142498 a) * M := fun k =>
    hc n Y C a (B k) (φ k) f M hC (hB k).1 (hB k).2.1 (by rw [hbase]; exact (hB k).2.2)
      (w905566 k) hf (hM k)
  choose F w134715 w839783 w548380 using hloc
  have w732136 := w225748.germ (n + 1) Y C hC
  have w882616 : Continuous C.α := by
    have hp : Continuous C.p := hC.cont
    refine Continuous.log (by unfold w772194.w142498; fun_prop) (fun x => ?_)
    have : 0 ≤ w772194.w142498 (C.p x) :=
      Finset.sum_nonneg (fun i _ => sq_nonneg ‖C.p x i‖)
    linarith
  have hcont : ∀ k, ContinuousOn (φ k + 2 • C.α) C.v202846 := fun k =>
    ((w732136.smooth ℝ (φ k) (w905566 k).1).1).add (w882616.const_smul 2).continuousOn
  have w019661 : c * ENNReal.ofReal (1 + w772194.w142498 a) * (M : ENNReal) < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) (by simp)) (by simp)
  obtain ⟨G, ν, hν, hG, hlim, hint⟩ := limit (n + 1) Y C B (fun k => φ k + 2 • C.α) F
    (c * ENNReal.ofReal (1 + w772194.w142498 a) * M) hC w175565 (fun k => (hB k).1.1)
    (w438867.trans hbase.symm) hcont (fun i j hij => add_le_add (hanti hij) le_rfl) w019661
    (fun k => ⟨w134715 k, w548380 k⟩)
  refine ⟨G, hG, ?_, hint⟩
  intro x hx h0
  have hx' : C.p x ∈ ⋃ k, B k := by rw [w438867, ← hbase]; exact hx
  obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.1 hx'
  have w000881 : ∀ᶠ j in Filter.atTop, f x = F (ν j) x := by
    filter_upwards [Filter.eventually_ge_atTop k₀] with j hj
    exact (w839783 (ν j) x (w175565 (hj.trans (hν.id_le j)) hk₀) h0).symm
  exact tendsto_nhds_unique (hlim x hx) (tendsto_const_nhds.congr' w000881)

end w439130.w705092.v651840
