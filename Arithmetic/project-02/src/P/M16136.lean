import P.M76460
import P.M51342

noncomputable section

namespace w439130.w893729.v024315

open Module w902588 IntermediateField
open scoped NNReal Classical

namespace w615236

variable {Ω K : Type} [Field Ω] [Field K] [Algebra Ω K]

theorem w479011 (f : K) (h : ∀ V : ValuationSubring K, (∀ a : Ω, algebraMap Ω K a ∈ V) → f ∈ V) :
    IsIntegral Ω f := by
  have hmem : f ∈ (⨅ V : {V : ValuationSubring K // Set.range (algebraMap Ω K) ⊆ V.toSubring},
      V.1.toSubring) := Subring.mem_iInf.2 fun V => h V.1 fun a => V.2 ⟨a, rfl⟩
  rw [iInf_valuationSubring_superset] at hmem
  have e : Subring.closure (Set.range (algebraMap Ω K)) = (algebraMap Ω K).range := by
    rw [← RingHom.coe_range]; exact Subring.closure_eq _
  have hI : IsIntegral (Subring.closure (Set.range (algebraMap Ω K))) f := hmem
  rw [e] at hI
  let φ : Ω ≃+* (algebraMap Ω K).range := RingEquiv.ofBijective (algebraMap Ω K).rangeRestrict
    ⟨fun a b hab => (algebraMap Ω K).injective (congrArg Subtype.val hab),
      (algebraMap Ω K).rangeRestrict_surjective⟩
  exact (RingEquiv.isIntegral_iff φ (by ext a; rfl) f).2 hI

theorem w673977 {W : Type} [AddCommGroup W] [Module K W] {V : ValuationSubring K} {u : K} (hu : u ≠ 0)
    {ι : Type} (g : ι → W) (S : Set ι) {y : W} (hy : y ∈ Submodule.span V ((fun f => u • g f) '' S)) :
    u⁻¹ • y ∈ Submodule.span V (g '' S) := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨f, hf, rfl⟩ := hz
    rw [inv_smul_smul₀ hu]
    exact Submodule.subset_span ⟨f, hf, rfl⟩
  | zero => simp
  | add a b _ _ ha hb => rw [smul_add]; exact add_mem ha hb
  | smul a z _ hz =>
    rw [smul_comm]
    exact Submodule.smul_mem _ a hz

def w762895 {ρ : ℕ} (V : ValuationSubring K) (u σ : K) (w' : Fin ρ → K) : Submodule V (w467740 K ρ) where
  carrier := {z | z.2 / σ ∈ V ∧ ∀ j, (z.1 j - z.2 / σ * w' j) / u ∈ V}
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨by simpa [add_div] using add_mem ha hb, fun j => ?_⟩
    have : ((a + b).1 j - (a + b).2 / σ * w' j) / u =
        (a.1 j - a.2 / σ * w' j) / u + (b.1 j - b.2 / σ * w' j) / u := by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
    rw [this]; exact add_mem (ha' j) (hb' j)
  zero_mem' := by simp
  smul_mem' := by
    rintro c z ⟨hz, hz'⟩
    refine ⟨?_, fun j => ?_⟩
    · have : (c • z).2 / σ = (c : K) * (z.2 / σ) := by
        have h2 : (c • z).2 = (c : K) * z.2 := rfl
        rw [h2, mul_div_assoc]
      rw [this]; exact mul_mem c.2 hz
    · have : ((c • z).1 j - (c • z).2 / σ * w' j) / u = (c : K) * ((z.1 j - z.2 / σ * w' j) / u) := by
        have h1 : (c • z).1 j = (c : K) * z.1 j := rfl
        have h2 : (c • z).2 = (c : K) * z.2 := rfl
        rw [h1, h2]; ring
      rw [this]; exact mul_mem c.2 (hz' j)

end w615236

open w615236 in
theorem w605818 : w356976 := by
  intro w537204 w265582 w733344 nb L Ω K _ _ _ _ _ t x hL w976298 A A' hD r κ ν P G D w859874 w418122 hS
  have := w976298.closed
  intro w hw m hm s hs H
  by_cases hρ : w687699 κ w = 0
  ·
    have w503105 : w.2 = 0 := (Prod.ext_iff.1 hρ).2
    obtain ⟨j, hj⟩ : ∃ j, w.1 j ≠ 0 := by
      by_contra! h
      exact hw (Prod.ext (funext h) w503105)
    obtain ⟨b, hb⟩ := w386809 w537204 hL hS.flat
    have key : ∀ V : ValuationSubring K, (∀ a : Ω, algebraMap Ω K a ∈ V) →
        s * w.1 j ^ m ∈ V ∧ s * w.1 j ^ m * x ∈ V := by
      intro V w491845
      have hH : w165908 b.1 V := fun a _ => w491845 a
      obtain ⟨c, u, hc, hu, hwl, h1, -, h3⟩ := H V (w200391 hH)
      obtain ⟨u', θ, x', hu', hθ, hx', -, p, -, ⟨c', p₀, -, rfl⟩, w', w477261⟩ := hS.shape b V hH
      obtain ⟨-, hgen, -⟩ := w733344 K V
      have hu0 := (hgen D u hu).1
      have w343311 := (hgen D u' hu').1
      have w965683 := (hgen w859874 θ hθ).1
      have w235660 := (hgen (-w418122) x' hx').1
      have hvx : V.valuation x' = 1 := by
        have h := (hgen w418122 1 (hb V hH)).2.1
        simpa using ((hgen (-w418122) _ h).2.2.1 x').1 hx'
      have w852013 : x'⁻¹ ∈ V := by
        rw [← V.valuation_le_one_iff, map_inv₀, hvx, inv_one]
      have hσ : u' * θ * x' ≠ 0 := mul_ne_zero (mul_ne_zero w343311 w965683) w235660
      have hle : w502884 G V ≤ w762895 V u' (u' * θ * x') w' := by
        unfold w502884
        rw [w477261, Submodule.span_le]
        rintro z (⟨e, -, rfl⟩ | hz)
        · refine ⟨by simp [up], fun i => ?_⟩
          simpa [up, w343311] using w491845 (e i)
        · rcases hz with rfl | rfl
          · refine ⟨by simp [up], fun i => ?_⟩
            have : (((u' / x') • up K (c' • p₀)).1 i - ((u' / x') • up K (c' • p₀)).2 / (u' * θ * x') * w' i) / u' =
                algebraMap Ω K ((c' • p₀) i) * x'⁻¹ := by
              simp only [up, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_zero, zero_div,
                zero_mul, sub_zero]
              field_simp
            rw [this]; exact mul_mem (w491845 _) w852013
          · exact ⟨by simp [div_self hσ], fun i => by simp [div_self hσ]⟩
      have hz := hle hwl
      have hwc : w.1 j / c ∈ V := by
        have h4 := hz.2 j
        have e1 : ((u / c) • w).1 j - ((u / c) • w).2 / (u' * θ * x') * w' j = u / c * w.1 j := by
          simp [w503105]
        rw [e1] at h4
        have h5 : u' / u ∈ V := by
          rw [← v759039 V hu0, ((hgen D u hu).2.2.1 u').1 hu']
        have : w.1 j / c = u / c * w.1 j / u' * (u' / u) := by field_simp
        rw [this]; exact mul_mem h4 h5
      have e2 : s * w.1 j ^ m = s * c ^ m * (w.1 j / c) ^ m := by rw [div_pow]; field_simp
      refine ⟨?_, ?_⟩
      · rw [e2]; exact mul_mem h1 (pow_mem hwc m)
      · rw [e2, mul_right_comm]; exact mul_mem h3 (pow_mem hwc m)
    have hf : s * w.1 j ^ m ≠ 0 := mul_ne_zero hs (pow_ne_zero _ hj)
    have w674330 := w479011 (Ω := Ω) _ fun V hV => (key V hV).1
    have w399631 := w479011 (Ω := Ω) _ fun V hV => (key V hV).2
    have : x = s * w.1 j ^ m * x * (s * w.1 j ^ m)⁻¹ := by field_simp
    exact w976298.trans (this ▸ (w399631.mul w674330.inv).isAlgebraic)
  ·
    obtain ⟨Ψ, hΨ⟩ := hS.log
    refine nb L Ω K t x hL w976298 A A' hD Ψ (w687699 κ w) m s hρ hm hs fun V hV => ?_
    obtain ⟨c, u, hc, hu, hwl, h1, h2, h3⟩ := H V hV
    have hu0 := ((w733344 K V).2.1 D u hu).1
    refine ⟨c, hc, ?_, h1, h2, h3⟩
    have w119982 : ∀ z ∈ w502884 G V, w687699 κ z ∈ Submodule.span V ((fun f => u • v231836 A A' f) '' (Ψ : Set K)) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem g hg => exact hΨ V hV u hu g hg
      | zero =>
        have : w687699 κ (0 : w467740 K (r + 1)) = 0 := by rw [← w584171, map_zero]
        rw [this]; exact Submodule.zero_mem _
      | add a b _ _ ha hb => rw [← w584171, map_add, w584171, w584171]; exact add_mem ha hb
      | smul a z _ hz =>
        have : w687699 κ (a • z) = (a : K) • w687699 κ z := by
          rw [← w584171, ← w584171]; exact (w731036 κ).map_smul (a : K) z
        rw [this]; exact Submodule.smul_mem _ a hz
    have h := w673977 hu0 (v231836 A A') (Ψ : Set K) (w119982 _ hwl)
    have e : u⁻¹ • w687699 κ ((u / c) • w) = c⁻¹ • w687699 κ w := by
      rw [← w584171, map_smul, w584171, smul_smul]
      congr 1; field_simp
    rwa [e] at h

end w439130.w893729.v024315
