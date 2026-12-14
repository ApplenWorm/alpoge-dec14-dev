import P.M44486
import P.M85110
import P.M77653
set_option autoImplicit false
noncomputable section

namespace w581521.w612598.Q
open Matrix Complex Filter Topology Asymptotics Metric
open w692049 (v166931)
open w581521.v783488 (w122178)
open w581521.w234091 (v778588 w917721 w125699 w608540 w587449)
open w581521.w234091.w801962 (w636601)
open w624951.P (w307282 w367182 w165817 w854350 w445484)
open w810138 (w478944)
variable {N m : ℕ} {φ ψ : (Fin N → ℂ) → ℂ} {v : Fin N → ℂ}

theorem w550236 {A E ι : Type} [Fintype ι] [SeminormedAddCommGroup E] {l : Filter A} {f : ι → A → E} {g : A → ℝ}
    (h : ∀ i, f i =O[l] g) : (fun w => ∑ i, f i w) =O[l] g :=
  (IsBigO.sum fun i _ => h i).congr_left fun _ => Finset.sum_apply _ _ _
def w634662 (φ : (Fin N → ℂ) → ℂ) (v : Fin N → ℂ) (m : ℕ) : Prop := φ =O[𝓝 v] fun w => ‖w - v‖ ^ m
theorem w634662.mul (h : w634662 φ v m) (c : ContinuousAt ψ v) : w634662 (fun w => ψ w * φ w) v m :=
  ((c.tendsto.isBigO_one ℝ).mul h).congr_right fun _ => one_mul _
theorem w634662.v964276 (h : w634662 (fun w => ψ w * φ w) v m) (c : ContinuousAt ψ v) (n : ψ v ≠ 0) : w634662 φ v m :=
  (h.mul (c.inv₀ n)).congr' ((c.eventually_ne n).mono fun _ z => inv_mul_cancel_left₀ z _) .rfl
theorem w634662.v771214 (h : w634662 φ v (m + 1)) : w634662 φ v m := h.trans (((isBigO_refl (fun w => ‖w - v‖ ^ m) _).mul
  ((by fun_prop : ContinuousAt (fun w => ‖w - v‖) v).tendsto.isBigO_one ℝ)).congr (fun _ => (pow_succ _ _).symm) fun _ => mul_one _)
theorem w065954 (a : AnalyticAt ℂ φ v) {E : Type} [NormedAddCommGroup E] {g : (Fin N → ℂ) → E}
    (h : g =O[𝓝 v] fun w => ‖w - v‖ ^ m) : ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ w ∈ ball v r, DifferentiableAt ℂ φ w ∧
      ∀ ρ, ‖w - v‖ ≤ ρ → ‖g w‖ ≤ C * ρ ^ m := by
  obtain ⟨C, C0, h⟩ := h.exists_pos
  obtain ⟨r, w575353, b⟩ := Metric.eventually_nhds_iff_ball.1 (h.bound.and a.eventually_analyticAt)
  exact ⟨r, C, w575353, C0, fun w q => ⟨(b w q).2.differentiableAt, fun ρ l => (b w q).1.trans (mul_le_mul_of_nonneg_left
    ((norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) ((norm_norm _).trans_le l) m)) C0.le)⟩⟩
theorem w441489 (a : AnalyticAt ℂ φ v) :
    w634662 φ v (m + 1) ↔ φ v = 0 ∧ ∀ i, w634662 (fun w => fderiv ℂ φ w (Pi.single i 1)) v m := by
  refine ⟨fun h => ⟨h.eq_zero_imp.self_of_nhds (by simp), fun i => ?_⟩, fun ⟨z, h⟩ => ?_⟩
  · obtain ⟨r, C, w575353, C0, b⟩ := w065954 a h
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
      (w550236 fun i => (h i).norm_left)
    obtain ⟨r, C, w575353, C0, b⟩ := w065954 a this
    refine .of_bound C (mem_of_superset (ball_mem_nhds v w575353) fun w q => ?_)
    have s := closedBall_subset_ball (x := v) (mem_ball_iff_norm.1 q)
    have := (convex_closedBall v ‖w - v‖).norm_image_sub_le_of_norm_fderiv_le (fun u e => (b u (s e)).1)
      (fun u e => (b u (s e)).2 _ (mem_closedBall_iff_norm.1 e)) (mem_closedBall_self (norm_nonneg _))
      (mem_closedBall_iff_norm.2 le_rfl)
    rw [z, sub_zero, mul_assoc, ← pow_succ] at this
    exact this.trans_eq (by rw [norm_pow, norm_norm])

variable {D : w063846} (c : w122178 D) (hc : Lie.w725101) (ce : Lie.w264051) {f : w295602 D.n ℝ → ℂ} {v : Fin c.N → ℂ}
include hc ce in
theorem w129919 (h : v ∈ c.Ω) : v166931 D f (c.pt v) m ↔ w634662 (fun w => f (c.pt w)) v m := by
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
theorem w339829 (hc : Lie.w725101) (ce : Lie.w264051) : w888352 := ⟨fun _ c _ _ h _ => w129919 c hc ce h, fun _ _ _ _ => w441489⟩

def w707046 (f : w295602 D.n ℝ → ℂ) (w : Fin c.N → ℂ) : Fin (c.N + 1) → ℂ :=
  Fin.cons (f (c.pt w)) fun p => fderiv ℂ (fun v => f (c.pt v)) w (Pi.single p 1)
variable {c} {G : Fin (c.N + 1) → w295602 D.n ℝ → ℂ}
theorem w235944 (a : AnalyticAt ℂ (fun v => f (c.pt v)) v) (b : Fin (c.N + 1)) : ContinuousAt (fun w => w707046 c f w b) v :=
  Fin.cases a.continuousAt (fun _ => a.fderiv.continuousAt.clm_apply continuousAt_const) b
theorem w268441 (h : v ∈ c.Ω) : v778588 c G (c.pt v) = (of fun i => w707046 c (G i) v).det := by
  rw [v778588, (c.bij.1 v h).2]; rfl
theorem w215617 (h : v ∈ c.Ω) (a : Fin (c.N + 1)) :
    v778588 c (Function.update G a f) (c.pt v) = (of fun i => w707046 c (G i) v)ᵀ.cramer (w707046 c f v) a := by
  rw [w268441 h, cramer_transpose_apply]
  exact congrArg det (Function.comp_update (w707046 c · v) G a f)
variable (h : v ∈ c.Ω) (a : AnalyticAt ℂ (fun v => f (c.pt v)) v) (b : ∀ i, AnalyticAt ℂ (fun v => G i (c.pt v)) v)
include h a b
theorem w440050 (o : w634662 (fun w => f (c.pt w)) v (m + 1)) (i : Fin (c.N + 1)) :
    w634662 (fun w => v778588 c (Function.update G i f) (c.pt w)) v m := by
  have k : ContinuousAt (fun w => (of fun i => w707046 c (G i) w)ᵀ.adjugate) v := (continuous_id.matrix_adjugate).continuousAt.comp
    (continuousAt_pi.2 fun j => continuousAt_pi.2 fun i => w235944 (b i) j)
  exact (w550236 fun j => w634662.mul (φ := fun w => w707046 c f w j) (Fin.cases o.v771214 ((w441489 a).1 o).2 j)
    (continuousAt_pi.1 (continuousAt_pi.1 k i) j)).congr' ((c.op.1.eventually_mem h).mono fun w q =>
      ((w215617 q i).trans (congrFun (cramer_eq_adjugate_mulVec _ _) i)).symm) .rfl
theorem w259905 (z : f (c.pt v) = 0) (n : v778588 c G (c.pt v) ≠ 0) (o : ∀ i, w634662 (fun w => v778588 c (Function.update G i f) (c.pt w)) v m) :
    w634662 (fun w => f (c.pt w)) v (m + 1) := (w441489 a).2 ⟨z, fun p => w634662.v964276 (ψ := fun w => (of fun i => w707046 c (G i) w)ᵀ.det)
  ((w550236 fun i => (o i).mul (w235944 (b i) p.succ)).congr' ((c.op.1.eventually_mem h).mono
    fun w q => (Finset.sum_congr rfl fun i _ => congrArg (w707046 c (G i) w p.succ * ·) (w215617 q i)).trans
      (congrFun (mulVec_cramer (of fun i => w707046 c (G i) w)ᵀ (w707046 c f w)) p.succ)) .rfl)
  ((continuous_id.matrix_det).continuousAt.comp (continuousAt_pi.2 fun j => continuousAt_pi.2 fun i => w235944 (b i) j))
  (((det_transpose _).trans (w268441 h).symm).trans_ne n)⟩

omit h a b in
theorem w163234 (hc : Lie.w725101) (ce : Lie.w264051) (cn : w964983.w731612) (w130284 : v783488.w832119) (w457948 : v783488.v824674) (wo : v783488.w580855) (wz : w234091.w023450)
    (w732350 : w234091.w563233) : w722469 := by
  intro D C σ y y' u N m w ι F F' p d w209388 mk
  obtain ⟨c, -⟩ := w130284 D
  obtain ⟨-, -, -, -, w499379⟩ := w457948 D c
  have B := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨k, wt⟩ := B.full
  have w589363 : ∀ i, D.w387038 N k fun x => C.θ 3 x i := fun i => ⟨B.w499379 i, fun γ g => (w854350 wt i).2 γ (w234091.w912113 d g)⟩
  obtain ⟨hy, hy', -⟩ := C.wf _ _ _ _ mk
  obtain ⟨v, h, rfl⟩ : ∃ v ∈ c.Ω, c.pt v = y := ⟨_, (c.bij.2 y hy).1, (c.bij.2 y hy).2.1⟩
  obtain ⟨v', h', rfl⟩ : ∃ v ∈ c.Ω, c.pt v = y' := ⟨_, (c.bij.2 y' hy').1, (c.bij.2 y' hy').2.1⟩
  induction m generalizing w ι with
  | zero => exact fun w357546 _ _ i _ => (w129919 c hc ce h').2 ((((w499379 _).1 (w357546 i).2.1.1 _ h').continuousAt.tendsto.isBigO_one
      ℝ).congr_right fun _ => (pow_zero _).symm)
  | succ m ih =>
    intro w357546 ne par i o
    let G : (ι → w295602 D.n ℝ → ℂ) → ι × Fin (C.r 3) → w295602 D.n ℝ → ℂ := fun F q x => F q.1 x * C.θ 3 x q.2
    have w341874 : ∀ q, D.w387038 N (w + k) (G F q) ∧ D.w387038 N (w + k) (G F' q) := fun q =>
      ⟨Z.v080436.w186267 (w357546 _).1 (w589363 _), Z.v080436.w186267 (w357546 _).2 (w589363 _)⟩
    have nz : ∀ F : ι → w295602 D.n ℝ → ℂ, (∀ i, D.w387038 N w (F i)) → ∀ x ∈ D.X, ∀ j, F j x ≠ 0 → ∃ J, v778588 c (G F ∘ J) x ≠ 0 :=
      fun F a x hx j n => let ⟨I, e⟩ := (wz D 3 _ _ _ three_pos dvd_rfl B c x hx).2
        ⟨fun l => (j, I l), (w367182 c hc ce cn hx (a j).1.1 fun l => (B.w499379 (I l)).1).trans_ne
          (mul_ne_zero (pow_ne_zero _ n) e)⟩
    have gp : ∀ x x', C.w202300 σ u N x x' → w478944 (fun J => σ (v778588 c (G F ∘ J) x)) fun J => v778588 c (G F' ∘ J) x' := by
      rintro x x' ⟨u', q, g⟩
      obtain ⟨hx, hx', -⟩ := C.wf _ _ _ _ q
      obtain ⟨j, n⟩ := ne x hx
      obtain ⟨s, s0, e⟩ := par x x' ⟨u', q, g⟩
      obtain ⟨I, hI⟩ := nz F (fun i => (w357546 i).1) x hx j n
      obtain ⟨I', hI'⟩ := nz F' (fun i => (w357546 i).2) x' hx' j ((congrFun e j).trans_ne
        (mul_ne_zero s0 ((map_ne_zero σ).2 n)))
      have := w445484 (w732350 D C c σ x x' u' N _ _ _ _ p d q w341874 fun z z' ⟨t, a, b⟩ => by
        obtain ⟨s, s0, e⟩ := par z z' ⟨t, a, w917721 b g⟩
        obtain ⟨-, -, s', s1, e'⟩ := (C.ex 3 σ three_pos dvd_rfl w209388).2 z z' t a (C.wf _ _ _ _ a).2.2.1
        exact ⟨s * s', mul_ne_zero s0 s1, funext fun l => (congrArg₂ (· * ·) (congrFun e l.1) (congrFun e' l.2)).trans
          ((mul_mul_mul_comm _ _ _ _).trans (congrArg _ (map_mul σ _ _).symm))⟩) hI
        (div_mul_cancel₀ _ ((map_ne_zero σ).2 hI)).symm
      exact ⟨_, left_ne_zero_of_mul ((this I').symm.trans_ne hI'), funext this⟩
    obtain ⟨s, s0, e⟩ := par _ _ ⟨u, mk, w608540⟩
    obtain ⟨j, n⟩ := ne _ hy
    obtain ⟨J, w513829⟩ := nz F' (fun i => (w357546 i).2) _ hy' j ((congrFun e j).trans_ne (mul_ne_zero s0 ((map_ne_zero σ).2 n)))
    obtain ⟨l, w110838⟩ := Function.ne_iff.1 (B.model.ne _ hy')
    have t := fun l => (w499379 _).1 (B.w499379 l).1
    rw [w129919 c hc ce h] at o
    refine (w129919 c hc ce h').2 (w634662.v964276 (((w259905 (f := G F' (i, l)) (G := G F' ∘ J) h' ((w499379 _).1 (w341874 _).2.1.1 _ h')
      (fun _ => (w499379 _).1 (w341874 _).2.1.1 _ h') (mul_eq_zero_of_left ((congrFun e i).trans (mul_eq_zero_of_right s
        ((map_eq_zero σ).2 (o.eq_zero_imp.self_of_nhds (by simp))))) _) w513829 fun a => ?_).congr_left
          fun _ => mul_comm _ _)) (t l _ h').continuousAt w110838)
    rw [← Function.comp_update, ← w129919 c hc ce h']
    refine ih _ _ (fun J => v778588 c (G F ∘ J)) (fun J => v778588 c (G F' ∘ J)) (fun J => ⟨w165817 c wo fun _ => (w341874 _).1,
      w165817 c wo fun _ => (w341874 _).2⟩) (fun x hx => (ne x hx).elim (nz F (fun i => (w357546 i).1) x hx)) gp _ ?_
    beta_reduce
    rw [w129919 c hc ce h, Function.comp_update]
    exact w440050 (G := G F ∘ J) h ((w499379 _).1 (w341874 _).1.1.1 _ h) (fun _ => (w499379 _).1 (w341874 _).1.1.1 _ h)
      ((o.mul (t l _ h).continuousAt).congr_left fun _ => mul_comm _ _) a

end w581521.w612598.Q
