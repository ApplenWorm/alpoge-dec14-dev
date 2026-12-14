import P.M62199
import P.M04370

namespace w675311.w776185
open Filter Topology Complex MeasureTheory
open scoped ContDiff

theorem w323477 : v285448 → w305097 := by
  intro C n V _ _ _ G Z K Ω w976298
  have ev : ∀ c : w289150 n Z.M, w660551 c → ∀ y ∈ c.target, G.rep (fun x => Ω x • G.top) c =ᶠ[𝓝 y] fun z => w229792 Ω c z • G.top :=
    fun c h y m => (c.open_target.eventually_mem m).mono fun z q => ((C.w033410 n V G Z).2.2.1 c h z q).2.2.2.2.2.2.2.2 Ω
  have w942729 : w789560 (G.rep fun x => Ω x • G.top) := (C.D2 n V G Z).2.1 _ fun x => by
    obtain ⟨c, h, m, a⟩ := w976298 x
    obtain ⟨O, hO, w968591, w958869⟩ := eventually_nhds_iff.1 a
    exact ⟨c, ((C.D1 n Z).1 c h).1, m, w774718.v811181 ((C.w160042 _ _ _ O w968591 fun z q => (hO z q).differentiableWithinAt).contDiffAt (w968591.mem_nhds w958869))
      (ev c h _ (c.map_source m))⟩
  have op := C.w655658 n V G Z K
  have e1 : K.ι (K.top Ω) = fun x => Ω x • G.top := op.2.2.1 _ w942729
  have loc : ∀ x : Z.M, G.w323049 (G.rep (fun x => Ω x • G.top) (chartAt (E n) x)) (chartAt (E n) x x) = 0 ∧
      G.w317159 (G.rep (fun x => Ω x • G.top) (chartAt (E n) x)) (chartAt (E n) x x) = 0 := fun x => by
    have h := ((C.w525505 n Z _ _ x (Z.w499379 x) (Z.w499379 x) (mem_chart_source _ x) (mem_chart_source _ x)).2.2.1 Ω w976298).self_of_nhds
    have e := ev _ (Z.w499379 x) _ (mem_chart_target _ x)
    refine ⟨Finset.sum_eq_zero fun j _ => ?_, Finset.sum_eq_zero fun j _ => ?_⟩
    · rw [w044465, w774718.v460242 h e, w774718.v460242 h e, smul_smul, ← sub_smul, smul_smul, map_smul, ((C.w792351 n V G).2.2.2.2.2.2.2.2.2.2.1 j).1, smul_zero]
    · rw [v024928, w774718.v054026 h e, smul_zero, map_zero]
  have w568198 := fun x => (C.w172155 n V G _ (Z.pos x)).2.2.2.2.2.2.1
  refine ⟨e1, K.inj ?_, K.inj ?_, K.inj (funext fun x => ?_), w774718.w225675 ((K.inner _ _).trans (integral_congr_ae (.of_forall fun x => ?_)))⟩
  · rw [K.d_eq, e1, map_zero]
    exact funext fun x => (congrArg₂ (· + ·) (loc x).1 (loc x).2).trans (add_zero _)
  · rw [map_zero]
    refine funext fun x => ((C.D2 n V G Z).1 _ x).1.symm.trans ((op.2.2.2.2.2.2.2.2 _ _ (Z.w499379 x) _ (mem_chart_target _ x)).1.trans ?_)
    rw [e1]
    exact (loc x).2
  · refine (op.2.2.2.2.2.1 _ x).trans ?_
    rw [map_smul K.ι, e1]
    exact (map_smul _ _ _).trans ((congrArg (Ω x • ·) (w568198 x)).trans (smul_comm _ _ _))
  · obtain ⟨ρ, hρ⟩ := w774718.w687699 V
    have s := ((C.A1 _ n (G.T (Z.g x))).2.2.2 V ρ 0 G.top (Nat.zero_le _) (by rw [hρ, w568198 x]; simp [v272779])).2
    rw [hρ, pow_zero, one_smul] at s
    have s' : G.σ (Z.g x) (Ω x • G.top) = Ω x • G.top := (map_smul _ _ _).trans (congrArg (Ω x • ·) s)
    rw [e1]
    exact (congrArg₂ (fun a b => G.q (Ω x • G.top) a / b) s' ((C.w400965 n).2.1 _ (Z.pos x)).2.1).trans (w774718.v728589 G.q G.w243277 _ _)

end w675311.w776185
