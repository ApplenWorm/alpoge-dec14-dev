import P.M62199
import P.M29503

noncomputable section
open Filter Topology Complex
open scoped ContDiff
open w341306 w341306.w776185

namespace w675311.w776185

theorem w616632 : w056416 → w361255 → w592678 → w545398 → w513441 → w245994 → w241710 → w098318 := by
  intro L D1 D2 w033410 _ w788566 w119529 n V _ _ _ G Z K
  obtain ⟨-, r2, w080042, -⟩ := D2 n V G Z
  obtain ⟨t1, t2, w823203, w748634, -⟩ := w033410 n V G Z
  have hs : ∀ x : Z.M, w091285 (chartAt (E n) x) := fun x => ((D1 n Z).1 _ (Z.w499379 x)).1
  have w942729 : ∀ s, w789560 (G.rep (K.ι s)) := fun s => (K.range _).1 ⟨s, rfl⟩
  have w802905 : ∀ a, w789560 (G.w745287 a) → K.w140551 (K.v847465 a) a := fun a h => by
    obtain ⟨ε, e0, b⟩ := w655658.w115587 (f := fun u : Z.M → V => w225675 G Z fun x => a x (u x)) (g := w225675 G Z) (fun _ _ => Real.sqrt_nonneg _) fun x₀ => by
      obtain ⟨A, m, s, k⟩ := local_compact_nhds (chart_target_mem_nhds (E n) x₀)
      obtain ⟨C, C0, hC⟩ := (w788566 n V G Z).2 _ A (hs x₀) k s
      obtain ⟨B, hB⟩ := k.exists_bound_of_continuousOn (f := G.w745287 a (chartAt (E n) x₀)) fun y w =>
        (((t2 _ (hs x₀) y (s w)).1 a).1 h).continuousAt.continuousWithinAt
      refine ⟨C * (B * C), ?_⟩
      filter_upwards [chart_source_mem_nhds (E n) x₀, ((chartAt (E n) x₀).continuousAt (mem_chart_source _ x₀)).preimage_mem_nhds m] with x w v u
      have h1 := ((hC _ v).1 fun x => a x (u x)).2
      have h2 := ((hC _ v).1 u).1
      rw [(chartAt (E n) x₀).left_inv w] at h1 h2
      rw [((t2 _ (hs x₀) _ (s v)).1 a).2.1 u] at h1
      rw [mul_assoc, mul_assoc]
      exact h1.trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_of_opNorm_le_of_le _ (hB _ v) h2) C0.le)
    exact w655658.w966246 (w655658.mk (fun s => r2 _ (w655658.ev (fun c y => G.w745287 a c y (G.rep (K.ι s) c y)) hs fun c w y m =>
      ⟨w655658.v987712 (((t2 c w y m).1 a).1 h) ((w080042 _ (w942729 s)).2 c w y m).1, ((t2 c w y m).1 a).2.1 _⟩)) fun s s' e => (w119529 n V G Z K).2.1 s s' ε e0 fun x => by rw [e]; exact b _ x)
  have w114542 := w748634 (fun _ => G.N) (by simp)
  have w041028 := w748634 (fun x => G.L (Z.g x)) (by simp)
  have w103975 := w748634 (fun x => G.Λ (Z.g x)) (by simp)
  have w466947 : K.w140551 K.P.N fun _ => G.N := w802905 _ w114542
  have w592850 : K.w140551 K.P.T fun x => G.T (Z.g x) := w655658.add w466947 (w655658.smul I (w655658.v121055 (w802905 _ w041028) (w802905 _ w103975)))
  have w834037 : K.w140551 K.P.σ fun x => G.σ (Z.g x) := w655658.w006535 w592850
  refine ⟨w802905, fun X a h => w655658.v584265 (w655658.w966246 ⟨X, h⟩) h, fun u h => ?_, fun y m => ?_, w834037, w592850, fun X a f => w655658.w468006 f, fun s s' => ?_, fun c s w y m => ?_⟩
  · rw [v827334.v489398, dif_pos ((K.range u).2 h)]
    exact ((K.range u).2 h).choose_spec
  · induction m using Algebra.adjoin_induction with
    | mem y m =>
      rcases m with rfl | rfl | rfl
      exacts [⟨_, w114542, w466947⟩, ⟨_, w041028, w802905 _ w041028⟩, ⟨_, w103975, w802905 _ w103975⟩]
    | algebraMap r => exact ⟨_, t1 _ (w655658.ev (fun _ _ => r • 1) hs fun c w y m => ⟨contDiffAt_const, by rw [w655658.w960845, (t2 c w y m).2.1]⟩), w655658.w220534 r⟩
    | add x y _ _ u v =>
      obtain ⟨a, a1, a2⟩ := u
      obtain ⟨b, w747348, w583709⟩ := v
      exact ⟨_, t1 _ (w655658.ev (fun c y => G.w745287 a c y + G.w745287 b c y) hs fun c w y m => ⟨(((t2 c w y m).1 a).1 a1).add (((t2 c w y m).1 b).1 w747348), w655658.w492924 c y⟩), w655658.add a2 w583709⟩
    | mul x y _ _ u v =>
      obtain ⟨a, a1, a2⟩ := u
      obtain ⟨b, w747348, w583709⟩ := v
      exact ⟨_, t1 _ (w655658.ev (fun c y => G.w745287 a c y * G.w745287 b c y) hs fun c w y m =>
        ⟨w655658.w040872 (((t2 c w y m).1 a).1 a1) (((t2 c w y m).1 b).1 w747348), ((t2 c w y m).1 a).2.2 b⟩), w655658.mul a2 w583709⟩
  · refine (K.inner s _).trans (congrArg _ (funext fun x => ?_))
    rw [w834037 s' x]
    exact congrArg (fun v => G.q (K.ι s x) v / _) (DFunLike.congr_fun ((L.A1 _ n (G.T (Z.g x))).2.2.1 (L.w557516 n V G _ (Z.pos x)).1).2.2.2.2.1 (K.ι s' x))
  · have w' := ((D1 n Z).1 c w).1
    have d : ∀ t, G.rep (K.ι (K.d t)) c y = G.w544493 (G.rep (K.ι t) c) y := fun t => by rw [K.d_eq, ((w080042 _ (w942729 t)).2 c w' y m).2]
    have e : ∀ t, ∀ z ∈ c.target, G.rep (K.ι (K.P.N t)) c z = G.N (G.rep (K.ι t) c z) := fun t z k => by
      rw [funext (w466947 t), ((t2 c w' z k).1 fun _ => G.N).2.1, (w823203 c w z k).2.2.1]
    refine w655658.w755921 c s y (d s) ?_
    rw [e _ y m, d, d]
    exact w655658.v253188 (fun j => ((L.w792351 n V G).2.2.2.2.2.2.1 j).imp id And.left) (((w080042 _ (w942729 s)).2 c w' y m).1.differentiableAt (by simp))
      (mem_of_superset (c.open_target.mem_nhds m) (e s))

end w675311.w776185
