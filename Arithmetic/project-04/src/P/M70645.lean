import P.M56308

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857.w129379
open w772194 (v506607 w142498)

variable {X : Type} [TopologicalSpace X] {C : w166840 X 1}

theorem w402313 {Δ : MvPolynomial (Fin 1) ℂ} {r : ℝ}
    (hr : ∀ b : ℂ, MvPolynomial.eval (fun _ => b) Δ = 0 → ‖b‖ + r < r⁻¹ ∧
      ∀ b' : ℂ, MvPolynomial.eval (fun _ => b') Δ = 0 → b' ≠ b → 2 * r < ‖b' - b‖)
    {b : Option ℂ} (hb : ∀ c, b = some c → MvPolynomial.eval (fun _ => c) Δ = 0) {t : ℂ} (ht : t ∈ w940834 1 r) :
    MvPolynomial.eval (fun _ => w946858 b 1 t) Δ ≠ 0 := by
  intro h0
  obtain ⟨w846707, ht⟩ := ht
  rw [pow_one] at ht
  have hpos := norm_pos_iff.2 w846707
  cases b with
  | none =>
    have h1 := (hr _ h0).1
    simp only [w946858, Option.elim, pow_one, norm_inv] at h1
    have h2 := inv_strictAnti₀ hpos ht
    linarith
  | some c =>
    have h1 := (hr c (hb c rfl)).2 _ h0 (by simpa [w946858] using w846707)
    simp only [w946858, Option.elim, pow_one, add_sub_cancel_left] at h1
    linarith

theorem w197291 (pd : w315042) (hC : C.w169128) (b : Option ℂ) {r : ℝ} (hr : 0 < r)
    (hΔ : ∀ t ∈ w940834 1 r, MvPolynomial.eval (fun _ => w946858 b 1 t) C.Δ ≠ 0) :
    ∃ (k : ℕ) (e : Fin k → ℕ) (σ : Fin k → ℂ → X), (∀ i, 0 < e i ∧ ContinuousOn (σ i) (w940834 (e i) r) ∧
      ∀ s ∈ w940834 (e i) r, σ i s ∈ C.Ω ∧ C.p (σ i s) 0 = w946858 b (e i) s) ∧
      ∀ x ∈ C.Ω, v412643 b (C.p x 0) ∈ w940834 1 r →
        ∃! z : Fin k × ℂ, z.2 ∈ w940834 (e z.1) r ∧ σ z.1 z.2 = x := by
  have hd : w940834 1 r = ball 0 r \ {0} := by
    ext t
    simp [w940834, and_comm]
  obtain ⟨k, e, σ, h1, h2⟩ := pd C.Ω (fun x => v412643 b (C.p x 0)) r hr (w223203 hC b hΔ)
    fun t _ => by
      refine Finite.of_finite_image ((hC.2.2.2 fun _ => w946858 b 1 t).subset ?_) Subtype.val_injective.injOn
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨x.2, ?_⟩
      rw [mem_preimage, mem_singleton_iff, ← v728938.w640075 (C.p x),
        (w287358 b 1 _ t).1 (hx.trans (pow_one t).symm)]
  refine ⟨k, e, fun i s => σ i s, fun i => ⟨(h1 i).1, continuous_subtype_val.comp_continuousOn (h1 i).2.1,
    fun s hs => ⟨(σ i s).2, (w287358 b _ _ s).1 ((h1 i).2.2 s hs)⟩⟩, fun x hx hc => ?_⟩
  simpa only [Subtype.ext_iff] using h2 ⟨x, hx⟩ (hd ▸ hc)

theorem w979253 {ι κ : Type} {β : ι → Option ℂ} {e : ι → ℕ} {σ : ι → ℂ → X} {r : ℝ}
    (h : C.w038698 β e σ r) (ε : κ ≃ ι) : C.w038698 (β ∘ ε) (e ∘ ε) (σ ∘ ε) r := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  refine ⟨h0, h1, fun i => h2 (ε i), fun x hx hc => ?_⟩
  exact ((ε.prodCongr (Equiv.refl ℂ)).existsUnique_congr fun _ => Iff.rfl).2 (h3 x hx hc)

end w439130.w705092.v776857.w129379
