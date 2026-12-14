import Mathlib
import P.M20025
import P.M70275

set_option autoImplicit false
noncomputable section
namespace w581521.w873567
open Matrix MvPolynomial Filter Topology Asymptotics

section w139151
open Complex Metric
open w692049 (v166931)
open w581521.v783488 (w122178)
variable {N m : ℕ} {φ ψ : (Fin N → ℂ) → ℂ} {v : Fin N → ℂ}

theorem w613602 {A E ι : Type} [Fintype ι] [SeminormedAddCommGroup E] {l : Filter A} {f : ι → A → E} {g : A → ℝ}
    (h : ∀ i, f i =O[l] g) : (fun w => ∑ i, f i w) =O[l] g :=
  (IsBigO.sum fun i _ => h i).congr_left fun _ => Finset.sum_apply _ _ _
def w764382 (φ : (Fin N → ℂ) → ℂ) (v : Fin N → ℂ) (m : ℕ) : Prop := φ =O[𝓝 v] fun w => ‖w - v‖ ^ m
theorem w764382.mul (h : w764382 φ v m) (c : ContinuousAt ψ v) : w764382 (fun w => ψ w * φ w) v m :=
  ((c.tendsto.isBigO_one ℝ).mul h).congr_right fun _ => one_mul _
theorem w764382.v964276 (h : w764382 (fun w => ψ w * φ w) v m) (c : ContinuousAt ψ v) (n : ψ v ≠ 0) : w764382 φ v m :=
  (h.mul (c.inv₀ n)).congr' ((c.eventually_ne n).mono fun _ z => inv_mul_cancel_left₀ z _) .rfl
theorem w764382.v771214 (h : w764382 φ v (m + 1)) : w764382 φ v m := h.trans (((isBigO_refl (fun w => ‖w - v‖ ^ m) _).mul
  ((by fun_prop : ContinuousAt (fun w => ‖w - v‖) v).tendsto.isBigO_one ℝ)).congr (fun _ => (pow_succ _ _).symm) fun _ => mul_one _)
theorem w781825 (a : AnalyticAt ℂ φ v) {E : Type} [NormedAddCommGroup E] {g : (Fin N → ℂ) → E}
    (h : g =O[𝓝 v] fun w => ‖w - v‖ ^ m) : ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ w ∈ ball v r, DifferentiableAt ℂ φ w ∧
      ∀ ρ, ‖w - v‖ ≤ ρ → ‖g w‖ ≤ C * ρ ^ m := by
  obtain ⟨C, C0, h⟩ := h.exists_pos
  obtain ⟨r, w575353, b⟩ := Metric.eventually_nhds_iff_ball.1 (h.bound.and a.eventually_analyticAt)
  exact ⟨r, C, w575353, C0, fun w q => ⟨(b w q).2.differentiableAt, fun ρ l => (b w q).1.trans (mul_le_mul_of_nonneg_left
    ((norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) ((norm_norm _).trans_le l) m)) C0.le)⟩⟩
theorem w799986 (a : AnalyticAt ℂ φ v) :
    w764382 φ v (m + 1) ↔ φ v = 0 ∧ ∀ i, w764382 (fun w => fderiv ℂ φ w (Pi.single i 1)) v m := by
  refine ⟨fun h => ⟨h.eq_zero_imp.self_of_nhds (by simp), fun i => ?_⟩, fun ⟨z, h⟩ => ?_⟩
  · obtain ⟨r, C, w575353, C0, b⟩ := w781825 a h
    refine .of_bound (2 * C * 2 ^ (m + 1)) (mem_of_superset (ball_mem_nhds v (half_pos w575353)) fun w q => ?_)
    refine ((fderiv ℂ φ w).le_opNorm _).trans ?_
    rw [Pi.norm_single, norm_one, mul_one, norm_pow, norm_norm]
    refine ge_of_tendsto (((by fun_prop : Continuous fun ρ : ℝ => 2 * C * 2 ^ (m + 1) * ρ ^ m).tendsto ‖w - v‖).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi ‖w - v‖))) (mem_of_superset (Ioo_mem_nhdsGT (mem_ball_iff_norm.1 q)) fun ρ l => ?_)
    have w873201 := (norm_nonneg _).trans_lt l.1
    have s : ∀ u ∈ ball w ρ, ‖u - v‖ ≤ 2 * ρ := fun u e => by
      linarith [norm_sub_le_norm_sub_add_norm_sub u w v, mem_ball_iff_norm.1 e, l.1]
    have t := fun u e => b u (mem_ball_iff_norm.2 ((s u e).trans_lt (by linarith [l.2])))
    refine (norm_fderiv_le_div_of_mapsTo_ball (fun u e => (t u e).1.differentiableWithinAt) (fun u e =>
      mem_closedBall_iff_norm.2 (norm_sub_le_of_le ((t u e).2 _ (s u e)) ((t w (mem_ball_self w873201)).2 _
        (s w (mem_ball_self w873201))))) w873201).trans_eq ?_
    field_simp
    ring
  · have : fderiv ℂ φ =O[𝓝 v] fun w => ‖w - v‖ ^ m := (IsBigO.of_norm_le (g := fun w => ∑ i, ‖fderiv ℂ φ w (Pi.single i 1)‖)
      fun w => ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun u => by
        conv_lhs => rw [pi_eq_sum_univ' u, map_sum]
        rw [Finset.sum_mul]
        exact norm_sum_le_of_le _ fun i _ => by
          rw [map_smul, norm_smul, mul_comm]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) (norm_nonneg _)).trans
      (w613602 fun i => (h i).norm_left)
    obtain ⟨r, C, w575353, C0, b⟩ := w781825 a this
    refine .of_bound C (mem_of_superset (ball_mem_nhds v w575353) fun w q => ?_)
    have s := closedBall_subset_ball (x := v) (mem_ball_iff_norm.1 q)
    have := (convex_closedBall v ‖w - v‖).norm_image_sub_le_of_norm_fderiv_le (fun u e => (b u (s e)).1)
      (fun u e => (b u (s e)).2 _ (mem_closedBall_iff_norm.1 e)) (mem_closedBall_self (norm_nonneg _))
      (mem_closedBall_iff_norm.2 le_rfl)
    rw [z, sub_zero, mul_assoc, ← pow_succ] at this
    exact this.trans_eq (by rw [norm_pow, norm_norm])

variable {D : w063846} (c : w122178 D) (hc : Lie.w725101) (ce : Lie.w264051) {f : w295602 D.n ℝ → ℂ} {v : Fin c.N → ℂ}
include hc ce in
theorem w294160 (h : v ∈ c.Ω) : v166931 D f (c.pt v) m ↔ w764382 (fun w => f (c.pt w)) v m := by
  obtain ⟨x, e⟩ := c.bij.1 v h
  refine ⟨fun o => (o.comp_tendsto (tendsto_nhdsWithin_iff.2 ⟨(c.w464246.1 v h).continuousAt, (c.op.1.eventually_mem h).mono
    fun w q => (c.bij.1 w q).1⟩)).trans ((c.w464246.1 v h).differentiableAt.isBigO_sub.norm_norm.pow m), fun o => ?_⟩
  obtain ⟨F, -, hF⟩ := v783488.w309628.left c
  have d := ((v783488.w690583.v957874 (F.restrictScalars ℝ) _).comp (v783488.w690583.w360852 hc ce (mem_connectedComponentIn D.mem)
    x)).differentiableAt.isBigO_sub.norm_norm.pow m
  have t := (c.w464246.2 _ x).tendsto
  rw [e] at t
  exact ((o.comp_tendsto t).congr' (eventually_mem_nhdsWithin.mono fun y q => congrArg f (c.bij.2 y q).2.1)
    (eventually_mem_nhdsWithin.mono fun y q => congrArg₂ (‖· - ·‖ ^ m) (hF y q).symm ((hF _ x).trans e).symm)).trans
      (d.mono nhdsWithin_le_nhds)
end w139151

section w684453
variable {D : w063846}

theorem w738825 (γ : w473129 D.n) (y : w295602 D.n ℝ) : v089970 γ⁻¹ (v089970 γ y) = y := by
  unfold v089970
  rw [mulVec_mulVec]
  have e : (γ⁻¹).1.map (Int.cast : ℤ → ℝ) * γ.1.map (Int.cast : ℤ → ℝ) = 1 := by
    have := (Matrix.map_mul (L := (γ⁻¹).1) (M := γ.1) (f := Int.castRingHom ℝ)).symm
    rw [Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)] at this
    exact this
  rw [e, one_mulVec]

theorem w325474 (ch : v783488.w122178 D) (hc : Lie.w725101) (ce : Lie.w264051) {β : Fin (W.v426578 D) → w295602 D.n ℂ} (hβ : W.w053045 D β)
    {ω : Fin (W.v426578 D) → Fin ch.N → ℂ} (hω : ∀ a, ch.B *ᵥ ω a = β a) (z : Fin ch.N → ℂ) :
    ∃ c : Fin (W.v426578 D) → ℂ, z = ∑ b, c b • ω b := by
  obtain ⟨li, hN⟩ := w416108 ch hc ce hβ hω
  let w518088 : (Fin (W.v426578 D) → ℂ) →ₗ[ℂ] (Fin ch.N → ℂ) := Fintype.linearCombination ℂ ω
  have inj : Function.Injective w518088 := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    rw [Fintype.linearCombination_apply] at hu
    funext a
    exact Fintype.linearIndependent_iff.1 li u hu a
  obtain ⟨c, hc'⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hN])).1 inj z
  exact ⟨c, by rw [← hc']; exact Fintype.linearCombination_apply ℂ ω c⟩

theorem w460135 {N : ℕ} (L : (Fin N → ℂ) →L[ℂ] ℂ) (x : Fin N → ℂ) : L x = ∑ i, x i * L (Pi.single i 1) := by
  conv_lhs => rw [pi_eq_sum_univ' x]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]

theorem w601261 (ch : v783488.w122178 D) (hc : Lie.w725101) (ce : Lie.w264051) (w088230 : w228282.w468798.w005369) {β : Fin (W.v426578 D) → w295602 D.n ℂ}
    (hβ : W.w053045 D β) {f : w295602 D.n ℝ → ℂ} (hf : D.w750543 f) {y : w295602 D.n ℝ} (hy : y ∈ D.X) :
    w692049.v166931 D f y 0 ∧ ∀ j, w692049.v166931 D f y (j + 1) ↔ f y = 0 ∧ ∀ a, w692049.v166931 D (W.v592540 D (β a) f) y j := by
  obtain ⟨ω, hω⟩ := w852555 ch hc ce hβ
  have w573381 := (ch.bij.2 y hy).1
  have w445233 := (ch.bij.2 y hy).2.1
  have w975834 := (v783488.w309628.w499379 ch w088230 f).1 hf
  have ord : ∀ (g : w295602 D.n ℝ → ℂ) m, w692049.v166931 D g y m ↔ w764382 (fun w => g (ch.pt w)) (ch.cd y) m := fun g m => by
    rw [← w294160 ch hc ce w573381 (f := g) (m := m), w445233]
  have w345407 : ∀ a, (fun w => W.v592540 D (β a) f (ch.pt w)) =ᶠ[𝓝 (ch.cd y)]
      fun w => fderiv ℂ (fun w => f (ch.pt w)) w (ω a) := fun a => by
    filter_upwards [ch.op.1.mem_nhds w573381] with w hw
    have hw' := ch.bij.1 w hw
    rw [← hω a, w966316 ch hw'.1 _ (by rw [hw'.2]; exact (w975834 w hw).differentiableAt), hw'.2]
  refine ⟨?_, fun j => ?_⟩
  · rw [ord]
    exact ((w975834 _ w573381).continuousAt.tendsto.isBigO_one ℝ).congr_right fun w => (pow_zero _).symm
  · rw [ord, w799986 (w975834 _ w573381)]
    simp only [ord, w445233]
    refine and_congr Iff.rfl ⟨fun h a => ?_, fun h i => ?_⟩
    · refine (isBigO_congr (w345407 a) EventuallyEq.rfl).2 ?_
      have e : (fun w => fderiv ℂ (fun w => f (ch.pt w)) w (ω a)) =
          fun w => ∑ i, ω a i * fderiv ℂ (fun w => f (ch.pt w)) w (Pi.single i 1) :=
        funext fun w => w460135 _ _
      rw [e]
      exact w613602 fun i => (h i).mul continuousAt_const
    · obtain ⟨c, hc'⟩ := w325474 ch hc ce hβ hω (Pi.single i 1)
      have e : (fun w => fderiv ℂ (fun w => f (ch.pt w)) w (Pi.single i 1)) =
          fun w => ∑ b, c b * fderiv ℂ (fun w => f (ch.pt w)) w (ω b) := funext fun w => by
        rw [hc', map_sum]; exact Finset.sum_congr rfl fun b _ => by rw [map_smul, smul_eq_mul]
      rw [e]
      exact w613602 fun b => w764382.mul ((isBigO_congr (w345407 b) EventuallyEq.rfl).1 (h b)) continuousAt_const

theorem w708202 (ch : v783488.w122178 D) (hc : Lie.w725101) (ce : Lie.w264051) (w088230 : w228282.w468798.w005369) {f : w295602 D.n ℝ → ℂ}
    (hf : D.w750543 f) {y : w295602 D.n ℝ} (hy : y ∈ D.X) (h : ∀ j, w692049.v166931 D f y j) : ∀ x ∈ D.X, f x = 0 := by
  have w573381 := (ch.bij.2 y hy).1
  have w975834 := (v783488.w309628.w499379 ch w088230 f).1 hf
  have w824485 : ∀ j, w764382 (fun w => f (ch.pt w)) (ch.cd y) j := fun j => by
    have := (w294160 ch hc ce w573381 (f := f) (m := j)).1
    rw [(ch.bij.2 y hy).2.1] at this
    exact this (h j)
  obtain ⟨p, hp⟩ := w975834 _ w573381
  have w044465 : ∀ n (z : Fin ch.N → ℂ), (p n fun _ => z) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ k hk =>
      have w380220 : p.partialSum (k + 1) = fun z => p k fun _ => z := by
        funext z
        refine Finset.sum_eq_single _ (fun b hb hnb => ?_) fun hn => ?_
        · have := Finset.mem_range_succ_iff.mp hb
          simp only [hk b (this.lt_of_ne hnb)]
        · exact False.elim (hn (Finset.mem_range.mpr (lt_add_one k)))
      have h1 := hp.isBigO_sub_partialSum_pow (k + 1)
      rw [w380220] at h1
      have t : Tendsto (fun z : Fin ch.N → ℂ => ch.cd y + z) (𝓝 0) (𝓝 (ch.cd y)) := by
        have := (tendsto_const_nhds (x := ch.cd y)).add (tendsto_id (x := 𝓝 (0 : Fin ch.N → ℂ)))
        rw [add_zero] at this
        exact this
      have h2 : (fun z => f (ch.pt (ch.cd y + z))) =O[𝓝 0] fun z => ‖z‖ ^ (k + 1) := by
        exact ((w824485 (k + 1)).comp_tendsto t).congr (fun _ => rfl) fun z => by simp
      have h3 := h2.sub h1
      simp only [sub_sub_cancel] at h3
      exact h3.continuousMultilinearMap_apply_eq_zero
  have ev : (fun w => f (ch.pt w)) =ᶠ[𝓝 (ch.cd y)] 0 := by
    filter_upwards [hp.eventually_hasSum_sub] with w hw
    have : HasSum (fun n => p n fun _ => w - ch.cd y) 0 := by simp only [w044465]; exact hasSum_zero
    exact hw.unique this
  have eq := w975834.eqOn_zero_of_preconnected_of_eventuallyEq_zero ch.op.2.1.isPreconnected w573381 ev
  intro x hx
  have := eq (ch.bij.2 x hx).1
  simpa [(ch.bij.2 x hx).2.1] using this

theorem w249468 (ch : v783488.w122178 D) {Γ : Subgroup (w473129 D.n)} (hΓ : Γ ≤ D.w499190 3) {k : ℕ} {f : w295602 D.n ℝ → ℂ}
    (hf : w209888.w212964 D Γ k f) {γ : w473129 D.n} (hγ : γ ∈ Γ) {y : w295602 D.n ℝ} (hy : y ∈ D.X) {j : ℕ} (h : w692049.v166931 D f y j) :
    w692049.v166931 D f (v089970 γ y) j := by
  have gi := v783488.w851393.w206181 (hΓ (inv_mem hγ))
  have g := v783488.w851393.w206181 (hΓ hγ)
  have back := w738825 γ y
  have cont : Continuous (v089970 γ⁻¹) := by
    unfold v089970; exact continuous_const.matrix_mulVec continuous_id
  have w578772 : Tendsto (v089970 γ⁻¹) (𝓝[D.X] (v089970 γ y)) (𝓝[D.X] y) := by
    have := tendsto_nhdsWithin_iff.2 ⟨(cont.continuousAt (x := v089970 γ y)).tendsto.mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun z hz => v783488.w851393.w893910 gi hz⟩
    rwa [back] at this
  have w121925 : ContinuousWithinAt (fun x => D.w825404 (γ.1.map (Int.cast : ℤ → ℂ)) x) D.X y := by
    have w464246 := w487670 ch γ (ch.bij.2 y hy).1
    refine (w464246.continuousAt.comp_continuousWithinAt (ch.w464246.2 y hy)).congr (fun x hx => ?_) ?_
    · simp only [Function.comp_apply, (ch.bij.2 x hx).2.1, w281648]
    · simp only [Function.comp_apply, (ch.bij.2 y hy).2.1, w281648]
  have w001209 : ∀ z ∈ D.X, f z = D.w825404 (γ.1.map (Int.cast : ℤ → ℂ)) (v089970 γ⁻¹ z) ^ k * f (v089970 γ⁻¹ z) := fun z hz => by
    have := hf.2 γ hγ _ (v783488.w851393.w893910 gi hz)
    rw [show v089970 γ (v089970 γ⁻¹ z) = z by simpa using w738825 γ⁻¹ z] at this
    exact this
  let M := (γ⁻¹).1.map (Int.cast : ℤ → ℝ)
  have lin : (fun z => v089970 γ⁻¹ z - y) =O[𝓝[D.X] (v089970 γ y)] fun z => z - v089970 γ y := by
    have := (LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)).isBigO_comp (fun z => z - v089970 γ y) (𝓝[D.X] (v089970 γ y))
    refine this.congr_left fun z => ?_
    conv_rhs => rw [← back]
    simp [M, v089970, mulVec_sub]
  have w747348 := ((w121925.tendsto.comp w578772).pow k).isBigO_one ℝ
  have w583709 := (h.comp_tendsto w578772).trans (lin.norm_norm.pow j)
  refine ((w747348.mul w583709).congr' ?_ (Eventually.of_forall fun z => one_mul _)).trans (isBigO_refl _ _)
  filter_upwards [eventually_mem_nhdsWithin] with z hz
  rw [w001209 z hz]; rfl

end w684453

theorem w896169 (hc : Lie.w725101) (ce : Lie.w264051) (w088230 : w228282.w468798.w005369) : w079843 := fun D => by
  obtain ⟨ch⟩ := v783488.w690583.ex hc ce w088230 D
  refine ⟨fun β f hβ hf y hy => w601261 ch hc ce w088230 hβ hf hy, fun f hf y hy h => w708202 ch hc ce w088230 hf hy h,
    fun Γ hΓ k f hf γ hγ y hy j => ⟨fun h => ?_, fun h => w249468 ch hΓ hf hγ hy h⟩⟩
  have := w249468 ch hΓ hf (inv_mem hγ) (v783488.w851393.w893910 (v783488.w851393.w206181 (hΓ hγ)) hy) h
  rwa [w738825] at this

theorem w485125 : w079843 := w896169 w581521.L.w764984 w581521.L.w926741 w228282.w468798.Q.w088230

end w581521.w873567
