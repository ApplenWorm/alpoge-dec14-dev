import P.M92955
import P.M03498

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem w116163 : w791722 := by
  intro ⟨hC, hA⟩ w525422 L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy E l hL N hP
  have hd := hL.deg N hP.1
  have hg : 2 * (w236986 Ω F : ℤ) ≤ (E N).v957260 := by have := hP.2; rw [hd] at this; exact_mod_cast this
  refine ⟨by rw [v153280, hd]; exact_mod_cast hC.w556807 Ω F _ (by omega), fun ν U hI => ?_⟩
  have key : ∀ (b : w267866 L t), ∀ a ∈ U, a ∈ w169090 Ω (E N) ∧
      ∀ P : w877358 Ω F, b.1 (P.val (a * P.v901826 ^ E N P)) ≤ l N P b * ν b a := fun b a ha => by
    by_cases h0 : a = 0
    · refine ⟨h0 ▸ zero_mem _, fun P => ?_⟩
      rw [h0, zero_mul, ← map_zero (algebraMap Ω F), P.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526]
      simp
    obtain ⟨c, c0, hc⟩ := w460030 (hI.1.1 b) ha h0
    obtain ⟨h1, h2⟩ := hL.val N hP.1 b (c⁻¹ • a) fun V hV => hI.2 b V hV _ (U.smul_mem _ ha) (by
      rw [w586524 (hI.1.1 b) _ ha, ← hc, map_inv₀, inv_mul_cancel₀ (by simpa using c0)])
    refine ⟨by simpa [c0] using (w169090 Ω (E N)).smul_mem c h1, fun P => ?_⟩
    have e : a * P.v901826 ^ E N P = algebraMap Ω F c * (c⁻¹ • a * P.v901826 ^ E N P) := by
      rw [← mul_assoc, ← Algebra.smul_def, smul_inv_smul₀ c0]
    rw [e, P.v939105 hC.w633397 hC.w252861 hC.w041664 hC.w701526 (P.w133803 hC.w041664 c) (w194022 hC h1 P),
      P.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526, map_mul, hc, mul_comm]
    exact mul_le_mul' (h2 P) le_rfl
  obtain ⟨b₀, -⟩ := w525422 L Ω t ht ⊤ fun _ => ValuationSubring.mem_top _
  exact ⟨fun a ha => (key b₀ a ha).1, fun b a ha => (key b a ha).2⟩

theorem w654795 : w706700 := by
  intro ⟨hC, hA⟩ w525422 w940845 w422377 w178182 L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy Y ι _ _ _ _ Λ p N ν U hG hI
  obtain ⟨E, l, hL⟩ := w422377 L Ω K t x ht hx B hB F y hy
  have hD := w178182 L Ω K t x ht hx B hB F y hy E l hL
  obtain ⟨b₀, -⟩ := w525422 L Ω t ht ⊤ fun _ => ValuationSubring.mem_top _
  obtain ⟨ν', U', e1, e2, h⟩ := w940845 L Ω t ht Y F ι ν U p hI.1 fun φ hφ h0 => by
    by_contra hn
    obtain ⟨c, c0, hc⟩ := w460030 (hI.1.1 b₀) hφ hn
    have := hI.2 b₀ ⊤ (fun _ _ => ValuationSubring.mem_top _) _ (U.smul_mem c⁻¹ hφ) (by
      rw [w586524 (hI.1.1 b₀) _ hφ, ← hc, map_inv₀, inv_mul_cancel₀ (by simpa using c0)])
    have := (hG ⊤ w109430 _ this).1 fun i => by rw [map_smul, h0, smul_zero]
    exact hn (by simpa [c0] using this)
  have w660186 : ∀ i, v061018 (v532100 F (N i)) (ν' i) (U' i) := fun i => ⟨(h i).1, fun b V hV a ha hn => by
    obtain ⟨φ, m1, w066881, rfl, w894543⟩ := (h i).2.2 b a ha
    exact (hG V hV.over φ (hI.2 b V hV φ m1 (w894543 ▸ hn))).2 i w066881⟩
  refine ⟨ν', U', e1, e2, fun i => ⟨w660186 i, (h i).2.1⟩, fun hP => ?_⟩
  have le : ∀ i, (finrank Ω (U' i) : ℝ) ≤ v153280 t y B (N i) := fun i => by
    have := hC.w581873 Ω F (E (N i))
    rw [← (hD _ (hP i)).1]
    exact_mod_cast Submodule.finrank_mono ((hD _ (hP i)).2 _ _ (w660186 i)).1
  rw [e1]
  push_cast
  exact ⟨Finset.sum_le_sum fun i _ => le i, fun e i =>
    (Finset.sum_eq_sum_iff_of_le fun i _ => le i).mp e i (Finset.mem_univ i)⟩

end w439130.w893729.w657597
