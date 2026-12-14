import P.M48317
import P.M42163
import P.M11127
set_option autoImplicit false

theorem w249175.P.w279251 (w938532 : w249175.w956105) (hul : w249175.w488032) (sub : w249175.w456900) (w884758 : w249175.w214240) (w482155 : w249175.w357598) : w249175.w447751 := by
  intro g I G _ _ e Λ u H ϑ x f L s g' Λ' u' H' w769879 Γ w144888 f' den w776711
  obtain ⟨Λ₂, w188269, H₂, bs, w419095, hp⟩ := w938532 g I G e Λ u H ϑ x f g' I G e Λ' u' H' w769879 _ f' rfl
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : AddSubgroup (G × G), (Δ : Set (G × G)) = w249175.v201174 Γ 0 := ⟨Γ.map ((AddMonoidHom.id G).prod (AddMonoidHom.id G)),
    congrArg (· '' (Γ : Set G)) (funext fun a => congrArg (Prod.mk a) (add_zero a).symm)⟩
  have m : ∀ a ∈ Γ, (a, a) ∈ Δ := fun a q => hΔ.ge ⟨a, q, congrArg (Prod.mk a) (add_zero a)⟩
  obtain ⟨U, n, n0, w022064, hU⟩ := hul _ _ e Λ₂ w188269 bs _ H₂ _ Δ w419095
  obtain ⟨L', w307732⟩ := (w482155 I G x L s w144888).1
  obtain ⟨Y, hY⟩ := (w884758 _ _ _ L' w307732).1 Δ
  obtain ⟨b, hb⟩ := w249175.P.w523590.v072991 Λ f.base.w502884.1 f.base.w502884.2
  obtain ⟨b', hb'⟩ := w249175.P.w523590.v072991 Λ' f'.base.w502884.1 f'.base.w502884.2
  exact w249175.P.w705450.v076777 b hb b' hb' f.base.w069986 f'.base.w069986 f.base.ker.1 f'.base.ker f'.base.tor hp Γ Y (fun a q => hY.ge fun _ _ h => h _ (m a q))
    (fun c q => w776711 c ((congrArg (w249175.v510590 (w249175.w351761 x s)) hΔ).le (hY.le q))) U n0 w022064 (fun z p q v => hY.ge ((hU z p q).1 v)) (fun z a q v => (hU z _ v).2 (m a q))
    fun V r d => sub g G e Λ u f.base I H ϑ x V n f.w589363 f.ne f.val f.inj n0 r fun c j p h => den c j p fun a q => h a (d a q)
