import P.M91223

noncomputable section
namespace w439130.V.w121505.w416015.w139989
open MvPolynomial NumberField Module Matrix w439130.V.w121505

theorem w669639 (dim : w908360) (coord : w792970) (basis : w527279) (ext : w085139)
    (val : w928414) (w580392 : w206330) (ready : w371569) (lift : w767359) (level : w453498)
    (short : w233527) (w045661 : w939605) (reindex : v299431) (mono : w976010) (w992543 : w819753) :
    w072897 := by
  intro hreg w855606 w098827 hph hra hll hfb hpr F σ _ _ _ a β X L r J 𝒢 𝒢' ε c ξ hcard w845670 hT hc hsurj w459090 halg
  obtain ⟨hs, hγ⟩ := dim ℚ 𝒢 σ (finrank ℚ F) a c hcard hT
  have hd : 0 < finrank ℚ F := Module.finrank_pos
  have ha : 1 ≤ a := by omega
  have hX : 2 ≤ X := w845670.2.2.2.1
  have w748681 : w442725 a β ≤ L := w845670.2.1
  obtain ⟨m, hm, -⟩ := w845670.2.2.2.2
  obtain ⟨w513829, w587115, hΛ⟩ := w992543 w098827 a β X L m (finrank ℚ F) J ha (by omega) hX w748681 hm
  obtain ⟨w651797, w794042⟩ := ready hreg w098827 𝒢 a β X L J hs w845670
  obtain ⟨N, τ, hτ, hU, hli, hlifts⟩ := lift hll hra hreg w855606 coord basis F σ a β X L r 𝒢 𝒢' ε c ξ hX hs hγ
    w651797 hT (fun k => (hc k).1) hsurj w459090 halg
  obtain ⟨w523915, w540390, w107972, hrows⟩ := level hreg w580392 ext val F σ a β X L N J 𝒢 𝒢' ε c τ hph w513829 hs hγ w748681
    w794042 hc hτ hU hli
  obtain ⟨e₀, w557112, hball⟩ := short hreg hfb 𝒢 a β X L N J _ ha hs w845670 w523915 w540390
  obtain ⟨e, w750772, he⟩ := reindex F 𝒢.s 𝒢'.s (σ ⊕ Fin r) ε.e (𝒢'.w581994 𝒢'.D ξ) e₀ ⟨ε.e.injective, hsurj⟩ w557112
  refine ⟨e, w750772, fun s I => ?_⟩
  obtain ⟨I₀, hI⟩ := he s I
  have hM : 2 ≤ X ^ size (L + w353121 (w442725 a β) 1 + w353121 (w442725 a β) 6) :=
    hX.trans (Nat.le_self_pow (by unfold size; positivity) X)
  obtain ⟨N', hN', w463900, w937357⟩ := w045661 hpr F 𝒢' (σ ⊕ Fin r) 𝒢.s N (w442725 a β) _ _ ξ _ (𝒢'.D ∘ ε.e) _ _ e₀ hM
    hlifts (fun l => ⟨(w523915.1.2 l).2, w107972 l⟩) hrows hball s I₀
  refine ⟨N', hN', w463900.trans w587115, ?_⟩
  rw [hI]
  exact mono F s (σ ⊕ Fin r) N' _ _ _ _ hΛ w937357

end w439130.V.w121505.w416015.w139989
