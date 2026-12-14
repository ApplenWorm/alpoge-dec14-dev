import P.M65275
import P.M03498

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem w632432 {L Ω K F W σ : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K]
    [Algebra F K] [IsAlgClosed K] [AddCommGroup W] [Module K W] [Fintype σ] {o : w078915 σ} {G : Finset W} {e : Basis σ K W}
    {M : σ → v445937 K} {E : v445937 K} {H : σ → Finset (σ →₀ F)} (h : w638417 L Ω o G e M E H) (S₀ : Finset F) {m : ℕ}
    {α : σ →₀ ℕ} (hα : ∑ i, α i = m) :
    w694117 L Ω (mono M α + (v510590 K S₀ + (m : ℚ) • E)) (w499190 K S₀ (fun i => (H i).image (· i)) α) := fun V hV => by
  rw [add_left_comm, ← hα, ← w810414, w499190, w962835, w962835, w622667, w622667]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [(h i).2.2 V hV]

theorem w893130 : w439796 := by
  intro _ hG w350212 w598609 w895470 w285542 L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy W σ _ _ _ o G e M hc hσ E H hH S₀ hW
  have := hx.closed
  obtain ⟨C, hC⟩ := w285542 L Ω K t x ht hx B hB F y hy σ S₀ _ hW
  refine ⟨C, fun m I hI => ?_⟩
  obtain ⟨-, h⟩ := w350212 L Ω K t x ht hx F W σ o G e M hc m I
  obtain ⟨w005232, hgr⟩ := h (v510590 K S₀ + (m : ℚ) • E)
  choose! φ p1 p2 w042049 using w598609 L Ω K t x ht hx F W σ o G e M hc E H hH S₀ (hW hσ.some).1 m I hI
  obtain ⟨g1, g2⟩ := w818761 hG ht w005232 (I.biUnion fun α => (v347419 S₀ (fun i => (H i).image (· i)) α).image (φ α))
    fun V hV s hs => by
      obtain ⟨α, hα, hs⟩ := Finset.mem_biUnion.mp hs
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
      exact p1 α hα r hr V hV
  let _ := w891159 o I
  obtain ⟨ν', U', e1, e2, k, -⟩ := w895470 L Ω K t x ht hx B hB F y hy _ I _ _ _ _ _ hgr g1
  have key := fun α : I => hC α.1 (ν' α) (U' α) ((k α).1.w118672 (w632432 hH S₀ (hI α α.2).1)) fun s hs => by
    obtain ⟨w087246, w105579⟩ := g2 (φ α s) (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨α, α.2, Finset.mem_image_of_mem _ hs⟩))
    obtain ⟨w358612, w862949⟩ := (k α).2 _ w087246 fun β hβ => p2 α α.2 s hs β hβ
    have : (lcoeff F α.1).restrictScalars Ω (φ α s) = s := w042049 α α.2 s hs
    rw [this] at w358612 w862949
    exact ⟨w358612, fun b => (w862949 b).trans (w105579 b)⟩
  refine ⟨_, _, g1, ?_, ?_⟩
  · rw [e1]
    push_cast
    exact Finset.sum_congr rfl fun α _ => by rw [(key α).1, (w632432 hH S₀ (hI α α.2).1).v957874.v153280 hB]
  · have : C * (m + 1) * I.card = ∑ _α : I, C * (m + 1) := by simp [mul_comm]
    rw [e2, this, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun α _ => ?_
    have s := (w632432 hH S₀ (hI α α.2).1).v957874
    have := (key α).2
    rw [s.v580090 hB s, ← (hI α α.2).1]
    push_cast
    exact this

end w439130.w893729.w657597
