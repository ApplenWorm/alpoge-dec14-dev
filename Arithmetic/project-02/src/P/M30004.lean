import P.M50454

noncomputable section

namespace w439130.w705092.v028199

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open w772194 (v506607 w142498)

namespace w147824

theorem w635371 {m : ℕ} (v : v506607 m) : 0 ≤ w142498 v :=
  Finset.sum_nonneg fun i _ => by positivity

theorem w710812 {m : ℕ} : Continuous (w142498 : v506607 m → ℝ) := by
  unfold w142498
  fun_prop

theorem w025097 {n : ℕ} (w : v506607 (n + 1)) :
    w142498 (fun _ : Fin 1 => w (Fin.last n)) ≤ w142498 w := by
  unfold w142498
  rw [Fin.sum_univ_one]
  exact Finset.single_le_sum (f := fun i => ‖w i‖ ^ 2) (fun i _ => by positivity)
    (Finset.mem_univ _)

theorem w885245 {X : Type} {n : ℕ} (V : w166840 X (n + 1))
    (L : v506607 (n + 1) × v506607 (n + 1)) (x : X) : (V.v532100 L).α x ≤ V.α x := by
  show Real.log (1 + w142498 (fun _ : Fin 1 => V.p x (Fin.last n))) ≤ Real.log (1 + w142498 (V.p x))
  have h0 := w635371 (fun _ : Fin 1 => V.p x (Fin.last n))
  have h1 := w025097 (V.p x)
  exact Real.log_le_log (by linarith) (by linarith)

theorem w599539 {X : Type} {n : ℕ} (V : w166840 X n) {g h : X → ℝ≥0∞}
    (hgh : ∀ x, g x ≤ h x) : V.v296260 g ≤ V.v296260 h :=
  lintegral_mono fun _ => ENNReal.tsum_le_tsum fun x => hgh x

end w147824

theorem w147824 : w940314 := by
  intro hL hS n
  induction n with
  | zero =>
    intro X _ U φ _ _ hm
    simp only [v094498, Filter.eventually_pure]
    rw [(hL.line 0).2.2.2.1 X U]
    simpa using hm
  | succ n ih =>
    intro X _ U φ hU hφ hm
    have w721173 := hL.slice (n + 1) X U hU
    have hcp : ContinuousOn U.p U.Ω := (hL.w793227 (n + 2) X U hU).1
    have hg : ContinuousOn (fun x => ENNReal.ofReal (Real.exp (φ x))) U.Ω :=
      ENNReal.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn hφ)
    have w387345 := hS (n + 1) X U _ hU hg hm
    rw [v094498, Filter.eventually_bind]
    filter_upwards [w721173.1, w387345] with a ha w960052
    rw [Filter.eventually_map]
    have hsub : (U.slice a).Ω ⊆ U.Ω := sep_subset _ _
    have hcont : ContinuousOn (fun x => φ x + (U.slice a).α x) (U.slice a).Ω := by
      refine (hφ.mono hsub).add ?_
      have ht : Continuous (fun v : v506607 (n + 1 + 1) => Fin.tail v) :=
        continuous_pi fun i : Fin (n + 1) => continuous_apply i.succ
      have w167635 : ContinuousOn (fun x => Fin.tail (U.p x)) U.Ω := ht.comp_continuousOn hcp
      have hn : ContinuousOn (fun x => 1 + w142498 (Fin.tail (U.p x))) U.Ω :=
        continuousOn_const.add (w147824.w710812.comp_continuousOn w167635)
      refine (hn.log fun x _ => ?_).mono hsub
      have := w147824.w635371 (Fin.tail (U.p x))
      exact ne_of_gt (by linarith)
    have w749115 : (U.slice a).v296260
        (fun x => ENNReal.ofReal (Real.exp (φ x + (U.slice a).α x))) < ⊤ := by
      have w990265 : (fun x => ENNReal.ofReal (Real.exp (φ x + (U.slice a).α x))) =
          fun x => ENNReal.ofReal (Real.exp (φ x)) *
            ENNReal.ofReal (1 + w142498 ((U.slice a).p x)) := by
        funext x
        have hp : 0 < 1 + w142498 ((U.slice a).p x) := by
          have := w147824.w635371 ((U.slice a).p x)
          linarith
        rw [Real.exp_add, w166840.α, Real.exp_log hp, ENNReal.ofReal_mul (Real.exp_pos _).le]
      rw [w990265]
      exact w960052
    have key := ih X (U.slice a) _ (w721173.2 a ha).1 hcont w749115
    filter_upwards [key] with L w169742
    rw [← (hL.line n).2.2.2.2.1 X U a L]
    refine lt_of_le_of_lt (w147824.w599539 _ fun x => ?_) w169742
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have := w147824.w885245 (U.slice a) L x
    push_cast
    linarith

end w439130.w705092.v028199
