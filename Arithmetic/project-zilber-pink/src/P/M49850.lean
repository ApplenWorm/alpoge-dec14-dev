import P.M23222
import P.M57893

set_option autoImplicit false
noncomputable section
namespace w581521.w240050.S
open Matrix Complex Filter Topology MvPolynomial
open w964983 (v930430)
open w964983.P (E w902096 w171605 w667821 w611667 w893910 w350410)
variable {D : w063846} (K : w151962 D) {x y : w295602 D.n ℝ} {f : w585939 D} {k m r : ℕ} {S : Set (w295602 D.n ℝ)} {s : ℂ}

theorem w729444 {M : ℕ} {θ : w295602 D.n ℝ → Fin r → ℂ} {𝒯} (b : D.Base M θ 𝒯) (hy : y ∈ D.X)
    (a : ∀ i, AnalyticAt ℂ (fun v => θ (K.pt v) i) (K.cd y)) {v : Fin K.N → ℂ}
    (h : ∀ i, s * θ y i + fderiv ℂ (fun v => θ (K.pt v) i) (K.cd y) v = 0) : v = 0 := by_contra fun n => by
  obtain ⟨a1, a2, -⟩ := K.bij.2 y hy
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff_ball.1 ((Continuous.tendsto' (f := fun t : ℂ => K.cd y + t • v)
    (by fun_prop) 0 _ (by simp)).eventually (K.op.1.eventually_mem a1))
  have e0 : (ε : ℂ) ≠ 0 := ofReal_ne_zero.2 ε0.ne'
  have m : ∀ t ∈ Metric.ball (0 : ℂ) 1, K.cd y + t • (ε : ℂ) • v ∈ K.Ω := fun t u => smul_smul t (ε : ℂ) v ▸ hε _ (by
    simpa [abs_of_pos ε0, ε0] using u)
  have c : ∀ i, ∀ t ∈ Metric.ball (0 : ℂ) 1, D.co D.y₀ (K.pt (K.cd y + t • (ε : ℂ) • v)) i =
      (K.B *ᵥ K.cd y) i + t * (K.B *ᵥ (ε : ℂ) • v) i := fun i t u => by
    rw [← (K.bij.2 _ (K.bij.1 _ (m t u)).1).2.2, (K.bij.1 _ (m t u)).2, mulVec_add, mulVec_smul]
    rfl
  have z : K.cd y = K.cd y + (0 : ℂ) • (ε : ℂ) • v := by simp
  have := b.w729444 (fun t => K.pt (K.cd y + t • (ε : ℂ) • v)) ⟨fun i => DifferentiableOn.congr (by fun_prop) (c i),
    fun t u => (K.bij.1 _ (m t u)).1, 2⁻¹, by norm_num, fun e => by
      have := ((K.bij.1 _ (m 2⁻¹ (by norm_num))).2.symm.trans (congrArg K.cd e)).trans (K.bij.1 _ (m 0 (by norm_num))).2
      simp [ε0.ne', n] at this⟩ (-(ε * s)) fun i => by
    refine ((a i).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
      (((hasDerivAt_id (0 : ℂ)).smul_const ((ε : ℂ) • v)).const_add _) z).deriv.trans ?_
    simp only [← z, a2, one_smul, map_smul, smul_eq_mul]
    linear_combination ε * h i
  refine smul_ne_zero e0 n (K.op.2.2.2.1 (funext fun i => ?_))
  rw [mulVec_zero]
  exact ((((hasDerivAt_id (0 : ℂ)).mul_const _).const_add _).congr_of_eventuallyEq (Eventually.mono
    (Metric.ball_mem_nhds 0 one_pos) (c i))).deriv.trans (one_mul _) |>.symm.trans (this i)

theorem w392110 (w924829 : F.w311857) : D.w496948 ⊤ D.y₀ ∧ D.w457948 ⊤ D.y₀ = K.N := by
  have n : D.w496948 ⊤ D.y₀ := ⟨w350410, fun _ _ _ _ => trivial, fun _ _ => L.w889875⟩
  have e : D.slice ⊤ D.y₀ = LinearMap.range K.B.mulVecLin := le_antisymm
    (fun _ ⟨_, v, a⟩ => ⟨K.A *ᵥ v, (mulVec_mulVec v K.B K.A).trans ((congrArg (· *ᵥ v) K.w085426.2).trans a)⟩) fun _ ⟨v, a⟩ =>
      ⟨L.w101330.2 fun _ => trivial, K.B *ᵥ v, (mulVec_mulVec v (D.pm D.y₀) K.B).trans ((congrArg (· *ᵥ v) K.op.2.2.2.2).trans a)⟩
  refine ⟨n, (w924829 D ⊤ _ n).2.2.2.2.2.2.1.symm.trans ?_⟩
  rw [e, LinearMap.finrank_range_of_inj K.op.2.2.2.1, Module.finrank_fin_fun]

theorem v066965 (w924829 : F.w311857) (it : w291498) (rk : v568754.w946046) : w584885 := by
  intro D K k r θ bs y hy
  obtain ⟨𝒯, b, -⟩ := bs.1
  have h := fun i => (it D _).1.1 (b.w499379 i).1 y hy
  have a := fun i => (Ab.w821142 K.tow122178 hy).1 (h i)
  have e : Module.finrank ℂ (ℂ × (Fin K.N → ℂ)) = K.N + 1 := by simp [add_comm]
  obtain ⟨I, hI⟩ := v918387 e (fun i => (fderiv ℂ (K.hat 1 (θ · i)) (1, K.cd y)).toLinearMap) fun z u => by
    have u' := fun i => (w956462 (a i) z).symm.trans (u i)
    simp only [(K.bij.2 y hy).2.1] at u'
    have v := w729444 K b hy a u'
    simp only [v, map_zero, add_zero] at u'
    exact Prod.ext ((smul_eq_zero.1 (funext u' : z.1 • θ y = 0)).resolve_right (b.model.ne y hy)) v
  obtain ⟨w802905, w538570⟩ := w955998 e (fun a => w151830 K hy (h (I a))) hI
  refine ⟨I, w802905, fun i => ?_⟩
  have q := rk D 3 _ θ 𝒯 three_pos dvd_rfl b ⊤ _ (w392110 K w924829).1
  rw [(w392110 K w924829).2] at q
  obtain ⟨R, w669257, hR⟩ := q fun a => X ((finSuccEquiv _ a).elim i I)
  obtain ⟨j, P, p1, p2, _, ⟨x, hx, rfl⟩, w042049⟩ := rel (S := (fun x a => θ x (a.elim i I)) '' D.X) (R := rename (finSuccEquiv _) R)
    (w538570.ge (mem_map.2 (mem_of_superset (w791361 K w889667 hy one_ne_zero) (by
      rintro ⟨s, _⟩ ⟨-, x, hx, rfl⟩
      exact ⟨s ^ 1, _, ⟨x, hx, rfl⟩, funext fun a => w553587 K (f := (θ · (I a))) hx⟩))))
    (mt (map_eq_zero_iff _ (rename_injective _ (Equiv.injective _))).1 w669257) (by
      rintro s s0 _ ⟨x, hx, rfl⟩
      have := hR (s • θ x) ⟨s, s0, x, ⟨hx, L.w889875⟩, fun _ => by rw [pow_one]; rfl⟩
      rw [comp_aeval_apply] at this
      simp only [aeval_X] at this
      rw [eval_rename]
      exact this)
  exact ⟨j, P, p1, fun x hx => p2 _ ⟨x, hx, rfl⟩, x, hx, w042049⟩

end w581521.w240050.S
