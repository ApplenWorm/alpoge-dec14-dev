import P.M42459
import P.M47427
import P.M73764
import P.M73764
import P.M83603
import P.M66285
set_option autoImplicit false

theorem w249175.P.w026343 : w249175.w284246 := by
  intro h e W c ε θ w457948 T _ x τ ρ P
  obtain ⟨a1, a2, a3, w560602, w531508⟩ := w249175.P.w621890.v537254 e (F := w242173.K.v821038 4 W)
    (continuous_pi fun b => (w242173.K.w750543.v887515 (w242173.K.w750543.v159054 w457948.sg (w242173.K.w421579.w499379 w457948.sg) (w242173.K.v749107 b))).comp (continuous_const_smul _)) (w239205.T.w993465 w457948.sg).ne (r := w123946.v382633)
    (w249175.P.w621890.den (Fin h)) (fun a b => ⟨Prod.ext (funext fun i => Rat.cast_add _ _) (funext fun i => Rat.cast_add _ _),
      Prod.ext (funext fun i => Rat.cast_sub _ _) (funext fun i => Rat.cast_sub _ _)⟩) (fun t v => ρ t = v)
    (fun t => (QuotientAddGroup.mk_surjective (ρ t)).imp fun _ k => k.symm)
    (fun a b v v' p q => ⟨(map_add ρ a b).trans (congrArg₂ (· + ·) p q), (map_sub ρ a b).trans (congrArg₂ (· - ·) p q)⟩) P.val
    (fun a b v v' s p q k => P.inj (by
      obtain ⟨l, rfl⟩ := w239205.T.w407663.inj w457948.sg k
      exact (p.trans (QuotientAddGroup.mk_add_of_mem _ (AddSubgroup.subset_closure ⟨l, rfl⟩))).trans q.symm)) P.tor
    (ξ := w123946.w972854 4 ε θ) (c := c) fun a => funext (w357067.w173335.w038077 w457948 a)
  have k : ∀ (L : w249175.w403676 (w242173.K.w529675 (Fin h) 4)) y y', w249175.v008408 L y y' = fun q => ∑ w, L q w * ((∏ i, y (w.1 i)) * ∏ i, y' (w.2 i)) := fun L y y' => funext fun q => by
    simp only [w249175.v008408, Matrix.mulVec, dotProduct, w249175.w401430, w249175.v454453]
  refine ⟨a1, a2, fun b n p t => a3 b n p fun a => t _ ⟨a, rfl⟩, fun L t => ⟨w560602, fun a b => ?_⟩⟩
  rw [k]
  exact w531508 L (fun a b => congrFun ((k L _ _).symm.trans (t a b))) a b
