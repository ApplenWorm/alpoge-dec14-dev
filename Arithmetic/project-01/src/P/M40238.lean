import P.M20782
import P.M69144
set_option autoImplicit false

open Metric Filter Topology in
theorem w675311.w435394 : w341306.w776185.w048899 → w675311.v619242 := by
  intro w877789 N n d a b J c R θ G m w669257 f
  obtain ⟨e, he, e1⟩ : ∃ e : Fin 1 → ℂ, (fun _ => 1) = e ∧ ‖e‖ = 1 := ⟨_, rfl, (pi_norm_const (1 : ℂ)).trans norm_one⟩
  have v : ∀ y, w675311.w907786 d θ G y = ‖w675311.w456816 d θ G y e‖ ^ 2 := fun y => (w675311.w311857.v122109 _).trans (congrArg (fun u => ‖w675311.w456816 d θ G y u‖ ^ 2)
    ((funext fun i => by rw [Subsingleton.elim i 0, Pi.single_eq_same]).trans he))
  have mt : ∀ t ∈ ball (0 : ℂ) R, t • e ∈ ball (0 : Fin 1 → ℂ) R := fun t h => by rwa [mem_ball_zero_iff, norm_smul, e1, mul_one, ← mem_ball_zero_iff]
  have w130284 : ContinuousOn (fun t : ℂ => w675311.w907786 d θ G (t • e)) (ball 0 R) :=
    (Complex.continuous_re.comp_continuousOn ((m.cont 1 _ G f e e).comp (continuous_id.smul continuous_const).continuousOn mt)).congr fun t _ =>
      (v _).trans (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  have q := w877789 (fun t => w675311.w907786 d θ G (t • e)) 0 R c m.pos w130284 (fun t h p => by
    obtain ⟨g, C, g1, g2, w731638⟩ := m.support 1 _ G f _ (mt t h) p e
    have s : Tendsto (fun s : ℂ => s - t) (𝓝 t) (𝓝 0) := (continuous_id.sub continuous_const).tendsto' t 0 (sub_self t)
    refine ⟨fun s => g (s - t), C, g1.comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self t), ?_, (s.eventually w731638).mono fun z k => ?_⟩
    · simpa only [sub_self, zero_smul, add_zero] using g2
    · simpa only [sub_zero, ← add_smul, add_sub_cancel, ← v] using k) 0 (mem_ball_self w669257)
  simp only [zero_smul, v, sub_zero, norm_zero, zero_pow two_ne_zero] at q
  rw [he]
  refine q.trans_eq ?_
  rw [sq (R ^ 2), mul_div_mul_right _ _ (pow_pos w669257 2).ne']
