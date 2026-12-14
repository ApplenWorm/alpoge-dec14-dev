module
public import P.M53833
public import P.M33533
public import P.M93059
public import P.M69471
public import P.M95343

noncomputable section
namespace w439130.w611278.w561494
open Dual
open scoped NNReal ENNReal
open NumberField w681870 Module

public theorem w351583 : w881213 := by
  intro K₀ hB hG hD hU K _ A m 𝒩 hm h H
  obtain ⟨F, _, _, ψ, hψ, w511153, bound⟩ := hB K A m hm
  have : IsLocalization (⊥ : Submonoid (𝓞 K)) (𝓞 K) := IsLocalization.self bot_le
  have loc := w965191 K (𝓞 K) ⊥ A 𝒩
  obtain ⟨B, -⟩ := w150362.w687197 _ m.isTranscendenceBasis.1
    (IntermediateField.isAlgebraic_adjoin_iff_top.2 m.isTranscendenceBasis.isAlgebraic)
  have sub : w170831 K (𝓞 K) (m.w876779 K A.v777681) ⊆ 𝒩.w036980 (m.w876779 K A.v777681) :=
    fun c hc z => by
      obtain ⟨O, hO, e, hR⟩ := loc z
      rw [e]
      exact w044064 K _ _ O _ (by rw [finrank_eq_card_basis B, Fintype.card_fin]) hO fun O' w494166 le =>
        hc O' w494166 fun r => le (hR r)
  have ne := hG K _ F _ ψ hψ _ m w511153
  refine ⟨hU _ K _ m _ H (K₀.w161278 K _ F _ ψ hψ _ m w511153) ne sub, fun st => ?_⟩
  let 𝔞 : Submodule (𝓞 K) K :=
    { carrier := 𝒩.w036980 (m.w876779 K A.v777681)
      zero_mem' := fun z => by rw [map_zero, zero_smul]; exact w087402.w783390 _
      add_mem' := fun ha hb z => by rw [map_add, add_smul]; exact w087402.w084006 (ha z) (hb z)
      smul_mem' := fun r c hc z => by
        obtain ⟨O, -, e, hR⟩ := loc z
        have := hc z
        rw [Algebra.smul_def, map_mul, mul_smul]
        rw [e] at this ⊢
        exact w087402.w123169 (fun _ hx _ hy => O.mul_mem hx hy) (hR r) this }
  obtain ⟨c, hc, c₀⟩ := ne
  exact hD K _ F _ ψ hψ _ m 𝔞 H ((Submodule.ne_bot_iff _).2 ⟨c, sub hc, c₀⟩) (bound 𝒩 h) st

end w439130.w611278.w561494
