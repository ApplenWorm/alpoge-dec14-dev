import P.M32608
import P.M57966
import P.M21504

set_option autoImplicit false
namespace w803620
theorem v062926 : w719271 := by
  intro p k Ω R τ κ _ _ _ _ _ _ _ _ _ _ _ _ _ t y D₀ D C pp f₀ f c E V K ρ J w249025 r w144364 w537404 ch cl ld
  have := Fact.mk pp
  have := charP_of_injective_algebraMap (algebraMap k R).injective p
  have := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  obtain ⟨C₀, c₀⟩ := w740347.w196953.w023119 p k Ω τ t D₀ pp f₀
  have := f₀.sep
  have e : ∀ i j, D i (algebraMap Ω R (t j)) = if i = .inl j then 1 else 0 := fun i j => f.dual i (.inl j)
  obtain ⟨h2, h3, h4, h5, w911673⟩ := w409063.hyp rfl rfl c.lin c.mon f.dual c.gen c₀.gen fun a b =>
    ⟨D₀ a b, ((w740347.w196953.J.v113546 f₀.dual (IsScalarTower.toAlgHom k Ω R) (D (.inl a)) b).trans (by simp [e])).symm⟩
  obtain ⟨F, n, a, b⟩ := w409063.v062926 c.lin h2 h3 (fun a => D (.inl a)) h4 h5 w911673 w249025 r w144364 w537404 ch cl ((w409063.lead c.lin).1 ld)
  exact ⟨F, n, a, fun i => ⟨(b i).1, (b i).2.1, (b i).2.2.1, ⟨(b i).2.2.2.1.1, (w409063.lead c.lin).2 (b i).2.2.2.1.2⟩, (b i).2.2.2.2⟩⟩
end w803620
