import P.M25579
import P.M72342
import P.M26085
import P.M15518

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.Z.v080436
open Matrix Filter Topology Metric w581521.w063846 w581521.H w581521.L w581521.w234091
open w810138 (w478944)
open w810138.F (v343061)
open w581521.v783488 (w122178)
variable {M : ℕ} {D : w063846} {γ : w473129 D.n} {y : w295602 D.n ℝ} {κ I : Type} [Fintype κ] {θ : w295602 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)}
  {z : I → w295602 D.n ℝ} {c₀ : κ} {u : κ → ℂ}

theorem w849590 {x : w295602 D.n ℝ} (h : w478944 (θ x) (θ y)) : v343061 θ c₀ y = v343061 θ c₀ x := funext (w772619 h c₀)
theorem w269347 {l : Filter I} (g : γ ∈ D.w499190 M) (t : Tendsto z l (𝓝[D.X] y)) :
    Tendsto (fun i => v089970 γ (z i)) l (𝓝[D.X] v089970 γ y) :=
  (((continuous_const.matrix_mulVec continuous_id : Continuous (v089970 γ)).continuousWithinAt).tendsto_nhdsWithin
    fun _ => w308752 g).comp t
theorem w257436 {N : ℕ} {β : w473129 D.n} (g : γ ∈ D.w499190 N) (b : β ∈ D.w499190 N) : γ * β⁻¹ ∈ D.w499190 M ↔ w217210 M γ.1 β.1 := by
  refine ⟨fun h => ?_, fun h => w784756 (mul_mem g (inv_mem b)) ?_⟩
  · have := w587449 (w751940 h) (w608540 (A := β.1))
    rwa [one_mul, ← Units.val_mul, inv_mul_cancel_right] at this
  · have := w587449 h (w608540 (A := β⁻¹.1))
    rwa [β.mul_inv] at this
theorem v500975 (M0 : 0 < M) (𝒰 : Ultrafilter I) {g : I → w473129 D.n} (h : ∀ᶠ i in (𝒰 : Filter I), g i ∈ D.w499190 3) :
    ∃ γ ∈ D.w499190 3, ∀ᶠ i in (𝒰 : Filter I), γ * (g i)⁻¹ ∈ D.w499190 M := by
  haveI : NeZero M := ⟨M0.ne'⟩
  obtain ⟨t, e⟩ := (𝒰.map fun i => (g i).1.map (Int.castRingHom (ZMod M))).eq_pure_of_finite
  have k : ∀ᶠ i in (𝒰 : Filter I), (g i).1.map (Int.castRingHom (ZMod M)) = t :=
    show {t} ∈ 𝒰.map fun i => (g i).1.map (Int.castRingHom (ZMod M)) by rw [e]; exact Ultrafilter.mem_pure.2 rfl
  obtain ⟨j, a, b⟩ := (h.and k).exists
  exact ⟨g j, a, (h.and k).mono fun i c => (w257436 a c.1).2 (w014140.2 (b.trans c.2.symm))⟩
variable (c : w122178 D) (h : D.Base M θ 𝒯)
include c h
theorem v046139 : ContinuousOn θ D.X := continuousOn_pi.2 fun k =>
  (((w964983.P.w733708 c).1 (h.w499379 k).1).continuousOn.comp c.w464246.2 fun y m => (c.bij.2 y m).1).congr fun y m =>
    (congrArg (θ · k) (c.bij.2 y m).2.1).symm
theorem w063876 {l : Filter I} [l.NeBot] {x : I → w295602 D.n ℝ} (m : y ∈ D.X) (t : Tendsto z l (𝓝[D.X] y))
    (n : ∀ᶠ i in l, θ (x i) c₀ ≠ 0 ∧ w478944 (θ (x i)) (θ (z i))) (r : Tendsto (fun i => v343061 θ c₀ (x i)) l (𝓝 u)) :
    θ y c₀ ≠ 0 ∧ v343061 θ c₀ y = u := by
  have t1 := (v046139 c h y m).tendsto.comp t
  have e : θ y = θ y c₀ • u := tendsto_nhds_unique_of_eventuallyEq t1 ((tendsto_pi_nhds.1 t1 c₀).smul r)
    (n.mono fun i a => funext fun b => (mul_div_cancel₀ _ ((w854379 a.2 c₀).2 a.1)).symm.trans (congrArg _ (w772619 a.2 c₀ b)))
  have n0 : θ y c₀ ≠ 0 := fun w => h.model.ne y m (by rw [e, w, zero_smul])
  exact ⟨n0, funext fun b => (div_eq_iff n0).2 ((congrFun e b).trans (mul_comm _ _))⟩
theorem w860588 (M0 : 0 < M) (𝒰 : Ultrafilter I) (n : ∀ᶠ i in (𝒰 : Filter I), z i ∈ D.X ∧ θ (z i) c₀ ≠ 0)
    (r : Tendsto (fun i => v343061 θ c₀ (z i)) 𝒰 (𝓝 u)) {T : Finset κ} (hT : T ∈ 𝒯) (u0 : ∏ k ∈ T, u k ≠ 0) :
    ∃ (g : I → w473129 D.n) (y : w295602 D.n ℝ), y ∈ D.X ∧ (∀ᶠ i in (𝒰 : Filter I), g i ∈ D.w499190 M) ∧
      Tendsto (fun i => v089970 (g i) (z i)) 𝒰 (𝓝[D.X] y) ∧ θ y c₀ ≠ 0 ∧ v343061 θ c₀ y = u := by
  obtain ⟨C, hC⟩ := ((eventually_all_finset T).2 fun k a => (tendsto_id.atTop_mul_const
    (norm_pos_iff.2 (Finset.prod_ne_zero_iff.1 u0 k a))).eventually_gt_atTop ‖u‖).exists
  obtain ⟨𝒞, fin, w511153, low⟩ := h.low
  choose! b hb using fun a ha => (low a ha).elim fun Θ x => v783488.w897563 (θ := θ) c M0 hT subset_rfl C x.1 x.2
  obtain ⟨b₀, w747348⟩ := (fin.image b).bddAbove
  have k : ∀ᶠ i in (𝒰 : Filter I), ∃ γ, γ ∈ D.w499190 M ∧ v089970 γ (z i) ∈ closedBall 0 b₀ ∩ D.X := by
    filter_upwards [n, (eventually_all_finset T).2 fun k a => r.norm.eventually_lt
      ((tendsto_pi_nhds.1 r k).norm.const_mul C) (hC k a)] with i a e
    obtain ⟨γ, g, s, s1, s2⟩ := w511153 _ a.1
    have p : w478944 (v343061 θ c₀ (z i)) (θ (z i)) := ⟨_, a.2, funext fun b => (mul_div_cancel₀ _ a.2).symm⟩
    exact ⟨γ, g, mem_closedBall_zero_iff.2 ((hb s s1 _ s2 fun k w => (v783488.w042032 (w031811 h g a.1)).2
      ((v783488.w042032 p).2 (e k w).le)).trans (w747348 ⟨s, s1, rfl⟩)), w308752 g a.1⟩
  obtain ⟨g, hg⟩ := k.choice
  obtain ⟨y, m, t⟩ := ((isCompact_closedBall 0 b₀).inter_right (w764984 _ _ _ D.mem).2.2.2.1).ultrafilter_le_nhds
    (𝒰.map fun i => v089970 (g i) (z i)) (le_principal_iff.2 (hg.mono fun _ a => a.2))
  have t' : Tendsto (fun i => v089970 (g i) (z i)) 𝒰 (𝓝[D.X] y) := tendsto_nhdsWithin_iff.2 ⟨t, hg.mono fun _ a => a.2.2⟩
  exact ⟨g, y, m.2, hg.mono fun _ a => a.1, t', w063876 c h m.2 t'
    ((n.and hg).mono fun i a => ⟨a.1.2, w031811 h a.2.1 a.1.1⟩) r⟩
omit c h

theorem w620623 (w457948 : v783488.v824674) (ci : w810138.w468798.w218678) : w496632 := by
  intro D M κ _ θ 𝒯 M0 _ h c c₀ v w573381 h0
  obtain ⟨-, -, -, -, w499379⟩ := w457948 D c
  have hA : ∀ k, AnalyticOnNhd ℂ (fun v => θ (c.pt v) k) c.Ω := fun k => (w499379 _).1 (h.w499379 k).1
  obtain ⟨f, hf⟩ := v783488.w667821 h hA w573381 h0
  obtain ⟨ψ, a1, a2, -⟩ := ci _ (fun y p => v343061 θ c₀ (c.pt y) (f p)) v
    (analyticAt_pi_iff.2 fun p => (hA _ v w573381).div (hA _ v w573381) h0) hf
  refine ⟨fun u => ψ (u ∘ f), AnalyticAt.comp (g := ψ) (f := fun u : κ → ℂ => u ∘ f) a1 (analyticAt_pi_iff.2 fun p =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : κ => ℂ) (f p)).analyticAt _), a2, mem_iff_ultrafilter.2 fun 𝒰 le => ?_⟩
  by_cases e : ∀ᶠ u in (𝒰 : Filter (κ → ℂ)), ∃ x, x ∈ D.X ∧ θ x c₀ ≠ 0 ∧ v343061 θ c₀ x = u
  swap
  · exact (Ultrafilter.eventually_not.2 e).mono fun u a b => absurd b a
  obtain ⟨z, hz⟩ := e.choice
  obtain ⟨m, w277002⟩ := c.bij.1 v w573381
  obtain ⟨T, hT, t0⟩ := h.model.w344779 _ m
  obtain ⟨g, y, w223984, y2, w501625, w822701, w372155⟩ := w860588 c h M0 𝒰 (hz.mono fun _ a => ⟨a.1, a.2.1⟩)
    ((tendsto_id'.2 le).congr' (hz.mono fun u a => a.2.2.symm)) hT
    (Finset.prod_ne_zero_iff.2 fun k a => div_ne_zero (Finset.prod_ne_zero_iff.1 t0 k a) h0)
  obtain ⟨β, w747348, w583709⟩ := (h.sep _ w223984 _ m).1 (w416847 w822701 h0 fun b => (congrFun w372155 b).symm)
  have t := w269347 w747348 w501625
  rw [← w583709] at t
  have t' := (c.w464246.2 _ m).tendsto.comp t
  rw [w277002] at t'
  change ∀ᶠ u in (𝒰 : Filter (κ → ℂ)), _ → v343061 θ c₀ (c.pt (ψ (u ∘ f))) = u
  filter_upwards [hz, y2, t'.eventually a2] with u a b d _
  have w := w308752 b a.1
  have k := (w849590 (w031811 h w747348 w)).trans ((w849590 (w031811 h b a.1)).trans a.2.2)
  have p := (c.bij.2 _ (w308752 w747348 w)).2.1
  change ψ (v343061 θ c₀ (c.pt (c.cd (v089970 β (v089970 (g u) (z u))))) ∘ f) = c.cd (v089970 β (v089970 (g u) (z u))) at d
  rw [p, k] at d
  exact (congrArg (fun s => v343061 θ c₀ (c.pt s)) d).trans ((congrArg _ p).trans k)

end w581521.Z.v080436
