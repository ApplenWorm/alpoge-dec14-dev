import P.M91512
import P.M39504
set_option autoImplicit false

namespace w675311.F
open MvPolynomial w675311.F.w263788

theorem w808933 : w345249 → w877269 → v150027 := by
  intro _ w662402 N n K _ _ O π I w269440 pi w942729 st hom s' pr
  have w837908 : π.1 ≠ 0 := fun z => pi.ne_zero (Subtype.ext z)
  obtain ⟨l, hl⟩ : ∃ l, X l ∉ v609327 (I.comap (map O.subtype) ⊔ Ideal.span {C π}) := not_forall.1 fun h => pr.ne_top ((Ideal.eq_top_iff_one _).2 fun l =>
    (h l l).elim fun e q => ⟨e + 1, by rwa [mul_one, pow_succ]⟩)
  obtain ⟨j₀, h⟩ := w662402 N n K O π I w269440 pi w942729 st hom s' _ ⟨pr, fun f q m l => (q l).imp fun e p => by
      obtain ⟨j, c, a, -, b⟩ := v804236 hom p (e + m)
      rw [← w672386 (isHomogeneous_X_pow l e), b]
      exact add_mem (Submodule.mem_sup_left a) (Submodule.mem_sup_right (Ideal.mem_span_singleton.2 ⟨c, rfl⟩)),
    fun f q l => ⟨0, by rwa [pow_zero, one_mul]⟩, ⟨l, hl⟩, 0, fun _ => 1, fun l => ⟨isHomogeneous_one _ _, by rw [pow_zero, sub_self]; exact zero_mem _,
      fun f q => by rwa [one_mul]⟩⟩ 1
  obtain ⟨P, -, p1, p2⟩ := w942729.integral K (RingHom.id K)
  obtain ⟨g, g1, g2, w731638⟩ := v469795 (pow_ne_zero j₀ w837908) fun a => bound (l := l) pi hom
    (fun f q => p2 f ((p1 f).2 fun l => ⟨0, by rw [pow_zero, one_mul]; exact (congrArg (· ∈ _) (map_id f)).mp (Ideal.mem_map_of_mem _ q)⟩))
    fun f e j u v => h f _ j u v fun w => hl (pr.mem_of_pow_mem e w)
  exact ⟨g, ⟨g1, g2⟩, fun a q i => ⟨⟨_, w731638 _ (v105279 w837908 hom g1 g2 q) i⟩, Subtype.ext (mul_inv_cancel_left₀ w837908 _).symm⟩⟩

end w675311.F
