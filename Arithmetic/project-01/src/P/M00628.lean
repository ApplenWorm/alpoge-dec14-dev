import P.M48317
import P.M31374
set_option autoImplicit false

open Matrix in
theorem w249175.P.w396612 (hk : w249175.w678707) (w530000 : w249175.w020474) (w582676 : w249175.w385617) (alg : w249175.w655437) : w249175.w324977 := by
  refine ⟨?_, ?_⟩
  · intro g I G _ _ e Λ u H ϑ y F g' I' G' _ _ e' Λ' u' H' w769879 y' F' w221971 N hN
    subst w221971
    obtain ⟨f, hf⟩ := w249175.P.w442059.hom F.base F'.base N hN fun z a m => by
      obtain ⟨c, η, k⟩ := alg g G e' Λ u F.base I I' H _ ϑ (fun z => w769879 (N *ᵥ z)) y F.w589363 (w249175.P.w442059.w498068 F'.w589363 N hN)
        (fun z => ⟨F.ne z, F'.ne _⟩) F.val F.inj (fun z n hn l => by
          obtain ⟨a', ha'⟩ := F'.base.tor (N *ᵥ z) n hn (by
            have k := hN _ l
            have k' : N *ᵥ (n • z) = n • N *ᵥ z := map_nsmul (Matrix.mulVecLin N) n z
            rwa [k'] at k)
          obtain ⟨c, hc⟩ := F'.val _ _ ha'
          exact ⟨c, _, hc⟩) z a m
      exact F'.all _ c η k
    exact ⟨f, hf, w249175.P.w442059.w953156 ⟨⟨w769879, F'.w589363, F'.ne, F'.val⟩⟩ N hN f hf⟩
  · intro g G _ e Λ u B I I' _ _ H H' y y' s s'
    exact ⟨w249175.P.w442059.w307322 s s', w249175.P.w442059.v258391 hk w530000 w582676 B s s'⟩
