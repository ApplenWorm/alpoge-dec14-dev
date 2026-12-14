import P.M49059
import P.M87827
import P.M21504

set_option autoImplicit false
namespace w232442.w897264
open w803620
theorem w280832 : w232442.w123404 := by
  intro p k Ω R τ κ _ _ _ _ _ _ _ _ _ _ _ _ _ t y D₀ D C pp f₀ f c
  refine ⟨fun η w512593 => ?_, fun W V K ρ J w249025 r w144364 ch cl => ?_⟩
  · obtain ⟨h, e⟩ := c.gen η
    obtain ⟨β, hβ⟩ : ∃ β, h β ≠ 0 := by
      by_contra! z
      exact w512593 (e.trans (Finset.sum_eq_zero fun α _ => by rw [z, zero_pow pp.ne_zero, zero_mul]))
    have := c.v010477 h β
    rw [← e] at this
    refine ⟨∏ l, t l ^ (β (.inl l)).rev.1, fun i => (β (.inr i)).rev, fun z => hβ (this.symm.trans (Eq.trans (congrArg C ?_) z))⟩
    simp only [Fintype.prod_sum_type, Algebra.smul_def, map_prod, map_pow, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
    ring
  have := Fact.mk pp
  have := charP_of_injective_algebraMap (algebraMap k R).injective p
  have := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  obtain ⟨C₀, c₀⟩ := w740347.w196953.w023119 p k Ω τ t D₀ pp f₀
  have := f₀.sep
  have e : ∀ i j, D i (algebraMap Ω R (t j)) = if i = .inl j then 1 else 0 := fun i j => f.dual i (.inl j)
  obtain ⟨-, -, h4, h5, w911673⟩ := w409063.hyp rfl rfl c.lin c.mon f.dual c.gen c₀.gen fun a b =>
    ⟨D₀ a b, ((w740347.w196953.J.v113546 f₀.dual (IsScalarTower.toAlgHom k Ω R) (D (.inl a)) b).trans (by simp [e])).symm⟩
  obtain ⟨n, l, h⟩ := stop c.lin (fun a => D (.inl a)) h4 h5 w911673 w249025 r w144364 ch cl
  exact ⟨n, l, w409063.w143419 c.lin _, fun _ ⟨g, m, e⟩ => e ▸ cl n l g m, fun g m => ⟨g, m, rfl⟩, (w409063.lead c.lin).2 h⟩
end w232442.w897264
