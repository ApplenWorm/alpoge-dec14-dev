import P.M20961

noncomputable section
namespace w439130.w078010
open NumberField w439130.V.v817492 w439130.v274497
open w439130.One (w255620)

theorem w313323 (hz : w199031) (hh : w982268)
    (hb : w075433) (hfc : w660634) (hn : w331427) (hfi : w933053)
    (hu : w780491) (he : w595611) (hrel : w315998) (hinf : w874957)
    (hfin : w220652) (w936555 : w483049) (hg : w055978) (hm : w515276)
    (hx : w361406) (w890221 : w860843) (w615261 : w014904) : w057685 := by
  intro hF hB hBD hQ hP hD hC F _ _ K k s r D W T θ y g 𝓛 c x V A J u w568087 κ₁ S ν L hk hs hK w432260
    w602375 hKW hθ hT w948687 hL w552858 w513829 hxJ w401429 w070712 w459355 w159613 w862522
  obtain ⟨w105152, hsg, w632629⟩ := hb F K k s r W T y g 𝓛.γ c J hk hs hK w602375 hKW hT w948687 w513829
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact absurd (hz F s x V (J / k) hs (div_nonneg w632629 (Nat.cast_nonneg _)) w552858.ne_zero w552858.dual)
      w401429
  obtain ⟨l₁, hl₁⟩ := hh hF hBD hQ F k s r g 𝓛 c x V A J hk hs w105152 hsg w552858 w070712 w513829 w401429
  let d : w329416 F s r := ⟨K, D, W, T, y, v538031 0 2 g, J, x, ν, L, u, w568087, κ₁⟩
  obtain ⟨π, hπ⟩ := hfc F s r d V w552858.ne_zero w552858.dual w159613.1
  obtain ⟨φ, hφ, κ, τ, hcard, w068746, hsurj⟩ := hC s r K W hs hK hKW
  classical
  have w468858 : (⟨0, false, 0, .inl ⟨0, hs⟩⟩ : v088177 (Fin s ⊕ Fin r)).w225876 W :=
    ⟨fun _ => by simp, fun _ => rfl, fun h => absurd h (by simp)⟩
  have w713276 : Nonempty φ := ⟨(hsurj _ w468858 fun _ => finSumFinEquiv.symm).choose⟩
  let cls : v088177 (Fin s ⊕ Fin r) → (Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)) → φ :=
    fun κ' τ' => if h : κ'.w225876 W then (hsurj κ' h τ').choose else Classical.choice w713276
  let ch : w486665 s r φ := ⟨π, l₁, κ, τ, cls⟩
  have hp : w120622 d k θ g 𝓛 c V A S :=
    ⟨hk, hs, hr, hK, w432260, w602375, hKW, hθ, hT, w948687, hL, w552858, w513829, hxJ, w401429, w070712, w459355, w159613, w862522,
      rfl⟩
  have hc : w364175 d g ch := by
    refine ⟨w068746, fun κ' h τ' => ?_, hπ, hl₁⟩
    have w394419 : cls κ' τ' = (hsurj κ' h τ').choose := by
      have h' : κ'.w225876 W := h
      simp only [cls]
      split_ifs
      rfl
    show κ (cls κ' τ') = κ' ∧ τ (cls κ' τ') = τ'
    rw [w394419]
    exact (hsurj κ' h τ').choose_spec
  refine ⟨φ, hφ, d.w758493 ch, hcard, hn hF hQ F s r φ d k θ g 𝓛 c V A S ch hp hc, fun e =>
    ⟨d.v157218 ch e, d.w546580 ch, d.w074855 ch, rfl,
      hfi hD F s r φ d k θ g 𝓛 c V A S ch hp hc e, hu hD F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      he hF hQ hD F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      hrel F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      hinf hP hD F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      hfin hP hD F s r φ d k θ g 𝓛 c V A S ch hp hc e, fun j hj => ?_⟩⟩
  cases j with
  | none => exact w890221 w615261 F s r φ d k θ g 𝓛 c V A S ch hp hc e
  | some j' => exact w936555 hP hD hg hm hx F s r φ d k θ g 𝓛 c V A S ch hp hc e j' (hj j' rfl)

end w439130.w078010
