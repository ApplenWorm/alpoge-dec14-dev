import P.M48317
import P.M31374
set_option autoImplicit false

theorem w249175.P.w938532 : w249175.w956105 := by
  intro g I G _ _ e Λ u H ϑ y F g' I' G' _ _ e' Λ' u' H' w769879 y' F' w221971
  subst w221971
  obtain ⟨Φ, hΦ⟩ := w249175.P.w442059.split g g'
  obtain ⟨H₂, s⟩ := w249175.P.w442059.w865537 Φ (⟨⟨ϑ, F.w589363, F.ne, F.val⟩⟩ : w249175.w911996 e' Λ u H y)
    (⟨⟨w769879, F'.w589363, F'.ne, F'.val⟩⟩ : w249175.w911996 e' Λ' u' H' y')
  refine ⟨_, _, H₂, w249175.P.w442059.w391009 Φ F.base F'.base, s, fun z z' => ⟨?_, fun p => ?_⟩⟩
  · rw [w249175.P.w442059.w143064, hΦ]
  · rw [w249175.P.w442059.w993272, hΦ]
