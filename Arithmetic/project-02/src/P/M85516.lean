import P.M28374
import P.M34340
import P.M29902
import P.M98773

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857.w866033
open w772194 (v506607 w142498)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : w166840 X n} {f : Fin n → X → ℂ} {g h : X → ℂ}

private theorem w327283 (sh : w742713) (hU : U.w712291) (hg : U.w418478 g) (hh : U.w418478 h)
    (g₀ : ∃ x ∈ U.Ω, g x ≠ 0) (h₀ : ∃ x ∈ U.Ω, h x ≠ 0) : ∃ x ∈ U.Ω, g x * h x ≠ 0 :=
  (w221499 sh hU hg.1 hh.1 g₀ h₀).imp fun _ hx => ⟨hx.1, mul_ne_zero hx.2.1 hx.2.2⟩

theorem w469986 (hl : w772194.w316825) (sh : w742713) (w097175 : w110100) (al : v864631)
    (pa : w462537) (hU : U.w712291) (hg : U.w418478 g) (g₀ : ∃ x ∈ U.Ω, g x ≠ 0) (hf : ∀ i, U.w418478 (f i))
    (hh : U.w418478 h) (hi : U.Indep f h) :
    ∃ V J, U.w575226 V J ∧ (V.p = fun x i => f i x / h x) ∧ ∀ x ∈ V.Ω, g x ≠ 0 ∧ h x ≠ 0 := by
  obtain ⟨K, hK, w557112⟩ := w256866 pa hU.1 hf hh
  obtain ⟨w848696, σ₀, w645331, w545084, w315680, hh₀, hd₀⟩ := w486278 sh al hU hf hh hi
  have K₀ : ∃ x ∈ U.Ω, K x ≠ 0 :=
    ⟨σ₀ w545084, (w645331.2.2 _ w315680).1, fun e => hd₀ (by rw [w557112 w848696 σ₀ w645331 w545084 w315680 hh₀, e, zero_mul])⟩
  have hH : U.w418478 fun x => h x * (g x * K x) := w234660 hh (w234660 hg hK)
  have H₀ : ∃ x ∈ U.Ω, h x * (g x * K x) ≠ 0 := w327283 sh hU hh (w234660 hg hK)
    ⟨σ₀ w545084, (w645331.2.2 _ w315680).1, hh₀⟩ (w327283 sh hU hg hK g₀ K₀)
  obtain ⟨D, C, M, hD, hc⟩ := w665997 al hU hf hh hi hH H₀
  obtain ⟨N, G, hG, w415612⟩ := w585461 hf hh D
  have G₀ : ∃ x ∈ U.Ω, G x ≠ 0 := by
    obtain ⟨x, hx, h₁, h₂⟩ := hi D hD
    exact ⟨x, hx, by rw [w415612 x hx h₁]; exact mul_ne_zero (pow_ne_zero _ h₁) h₂⟩
  let V : w166840 X n := ⟨{x ∈ U.Ω | h x * (g x * K x) * G x ≠ 0}, fun x i => f i x / h x, D⟩
  have w976298 : V.Ω = {x ∈ U.Ω | h x * (g x * K x) ≠ 0 ∧ MvPolynomial.eval (V.p x) V.Δ ≠ 0} := by
    refine Set.ext fun x => and_congr_right fun hx => mul_ne_zero_iff.trans (and_congr_right fun h₁ => ?_)
    rw [w415612 x hx (left_ne_zero_of_mul h₁), mul_ne_zero_iff, and_iff_right (pow_ne_zero _ (left_ne_zero_of_mul h₁))]
  have w837062 : ∀ x ∈ V.Ω, h x * (g x * K x) ≠ 0 := fun x hx => left_ne_zero_of_mul hx.2
  have hh' : ∀ x ∈ V.Ω, h x ≠ 0 := fun x hx => left_ne_zero_of_mul (w837062 x hx)
  have hK' : ∀ x ∈ V.Ω, K x ≠ 0 := fun x hx => right_ne_zero_of_mul (right_ne_zero_of_mul (w837062 x hx))
  have w513829 : ∀ x ∈ V.Ω, K x * (h x)⁻¹ ^ (2 * n) ≠ 0 := fun x hx =>
    mul_ne_zero (hK' x hx) (pow_ne_zero _ (inv_ne_zero (hh' x hx)))
  have hs : V.Ω ⊆ U.Ω := fun x hx => hx.1
  have hE : w940079 U V :=
    { subset := hs
      mem_nhdsWithin := fun x hx => w779605 sh hU.1 (w234660 hH hG).1 hx.1 hx.2
      w298642 := fun i => w811651 (w772980 (w822934 hs (hf i).1) (w433509 (w822934 hs hh.1) hh'))
        fun x _ => (div_eq_mul_inv _ _).symm
      det_ne_zero := fun O σ hσ ξ hξ hx => (w557112 O σ hσ ξ hξ (hh' _ hx)).trans_ne (w513829 _ hx) }
  have hC : ∀ x ∈ V.Ω, w807706 U (fun x => h x * (g x * K x)) V.Δ C M (V.p x) x := fun x hx =>
    hc x hx.1 (hh' x hx) (w837062 x hx)
  have hcont : ∀ u, U.w418478 u → ContinuousOn u U.Ω := fun u hu => (sh n X U hU.1).2.2.2.2.2.1 u hu.1
  have hV : V.w169128 := w011615 sh hU.1 hH.1 hD w976298
    (fun x hx h₁ => continuousWithinAt_pi.2 fun i =>
      (hcont _ (hf i) x hx).div (hcont _ hh x hx) (left_ne_zero_of_mul h₁))
    (hE.v574320 hl sh hU.1) hC
  have w245098 : ∀ u, U.w418478 u → V.w418478 u := fun u hu => w339571 hs
    (fun x hx => hU.1.2.1 x hx.1)
    (fun j => w978597 (a := 1) (hE.w809105 sh hU.1 j) fun x hx => by
      rw [pow_one]; exact (hC x hx).1 j)
    (w978597 (a := 1) (hE.w499379 sh hU.1 (w865337 hU.1.2.1).1) fun x hx => by
      rw [pow_one]; exact (hC x hx).2.1) hu (hE.w499379 sh hU.1 hu.1)
  refine ⟨V, fun x => K x * (h x)⁻¹ ^ (2 * n), ⟨hV, w327283 sh hU hH hG H₀ G₀,
    ⟨_, w234660 hH hG, rfl, fun i => ⟨fun x => f i x * (g x * K x * G x),
      w234660 (hf i) (w234660 (w234660 hg hK) hG), fun x hx => ?_⟩⟩, w245098,
    w234660 (w245098 K hK) (w852067 ((w097175 n X V hV).2.2.2.2.1 h (w245098 h hh) hh') _), w513829,
    fun O σ hσ ξ hξ hx => w557112 O σ hσ ξ hξ (hh' _ hx)⟩, rfl,
    fun x hx => ⟨left_ne_zero_of_mul (right_ne_zero_of_mul (w837062 x hx)), hh' x hx⟩⟩
  change f i x / h x * (h x * (g x * K x) * G x) = f i x * (g x * K x * G x)
  rw [mul_assoc (h x), ← mul_assoc, div_mul_cancel₀ _ (hh' x hx)]

end w439130.w705092.v776857.w866033
