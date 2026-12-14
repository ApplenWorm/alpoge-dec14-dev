import P.M28501
import P.M57831

noncomputable section

open NumberField Height Real Module w341306 w341306.w618655.w169200 w439130 w675311.B

namespace w675311.D

open w968977 in
theorem w514572 : v119115 → w733592.v249888 → w632873 → w864786 → w906971 := by
  intro o w600593 _ w249014 E ι _ _ _ s p m x ψ τ f top ind w085608 fr r₀
  classical
  obtain ⟨K, _, _, j, t, rfl, hj⟩ := v121055 τ
  obtain ⟨w504903, d, δ, du, hd⟩ := v929462 o.w643805 j t ind fun y => (hj _).2 ⟨y, rfl⟩
  obtain ⟨c, M₀, u, J, T, T₁, w064955, w384715, w513829, w864910, hb⟩ := w249014 E ι s p m x ψ _ f top ind w085608 fr δ du
  choose u₀ hu using fun a i => (hj _).1 ((w513829 a).2.2 i)
  have u1 : ∀ a i, u a i ≠ 0 := fun a => v345744 (fun b => δ b) (u a) ((w513829 a).1.symm.trans_ne (w513829 a).2.1)
  have on : ∀ a, j (v122109 t a) = v122109 (j ∘ t) a := Fin.cases (map_one j) fun _ => rfl
  have w802905 : ∀ a, v122109 (j ∘ t) a ≠ 0 := Fin.cases one_ne_zero ind.ne_zero
  let P : w351061.Pair :=
    { K := K, M := p, x := v122109 t, x_zero := rfl, x_ne := fun a e => w802905 a (by rw [← on, e, map_zero]), w501751 := w504903
      n := p, w107538 := d, r := 1, g := fun _ => 1, deg := fun _ => 0
      homogeneous := fun _ => MvPolynomial.isHomogeneous_one _ _, proper := ⟨0, by simp⟩ }
  have w683407 : ∀ a, j (P.w965591 (u₀ a)) = J a := fun a =>
    (v511422 j (fun b => d b) (fun b => δ b) hd (u₀ a)).trans (by simp only [hu]; exact (w513829 a).1.symm)
  obtain ⟨G, hG⟩ := w600593 P (Fin c) u₀ (fun a i e => u1 a i ((hu a i).symm.trans ((congrArg j e).trans (map_zero j))))
    (fun a e => (w513829 a).2.1 ((w683407 a).symm.trans ((congrArg j e).trans (map_zero j)))) (1 / (2 * (m + 1))) (by positivity)
  choose C hC using fun n => hG n (Set.mem_univ n)
  have lo : ∀ y, w135607 (j ∘ t) (j y) := fun y =>
    isAlgebraic_algebraMap (⟨j y, (hj _).2 ⟨y, rfl⟩⟩ : IntermediateField.adjoin ℚ (Set.range (j ∘ t)))
  obtain ⟨T₀, w702372, w136914, s1, s2, w624511, w886459, w407511, w215507⟩ := v844889 (w135607 (j ∘ t)) (fun _ h => IsAlgebraic.inv h) (a := v122109 (j ∘ t)) (b := J)
    (c := u) (G := Finset.image (fun y : K => j y) G) w384715 (fun a => on a ▸ lo _) (fun a => w683407 a ▸ lo _) (fun a i => hu a i ▸ lo _) w864910
    fun y h => by
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 h
      exact lo z
  refine ⟨T₀, T₁, 2 * (m * ∑ n ∈ Finset.range (r₀ + 1), |C n| + r₀ * (m + 2) * (1 + log M₀)), w702372,
    fun F _ _ M B ev hr M0 w442759 ⟨φ, h⟩ good a₀ => ?_⟩
  have n0 : ∀ y ∈ T₀, y ≠ 0 → ev y ≠ 0 := fun y k => nz h (w442759 k) (w442759 (w136914 y k))
  have w212224 : (T : Set E) ⊆ B := fun y k => w442759 (s1 k)
  obtain ⟨a, b, tt, S, ht, hS, k⟩ := v388482 (m := m) (τ := fun a => ev (v122109 (j ∘ t) a)) (u := fun a i => ev (u a i))
    (J := fun a => ev (J a)) M0 w064955 (n0 f w624511 w085608) (fun a => n0 _ (w886459 a) (w802905 a)) (fun a => n0 _ (w407511 a) (w513829 a).2.1)
    (fun a i => n0 _ (w215507 a i) (u1 a i)) (fun w => (hb B F ev w.1 w212224 ⟨φ, h⟩).1
      fun q => (w.map_ratCast q).trans (by rw [← Rat.norm_cast_real, Real.norm_eq_abs]))
    (fun w => ((hb B F ev w.1 w212224 ⟨φ, h⟩).2 w.add_le).1) fun w w247127 w187560 => by
      obtain ⟨B', w521630, h', w685942, w412269, w223984, y2⟩ := good w w247127
      have q := ((hb B' F w521630 w.1 (fun y k => (w412269 y (s1 k)).1) h').2 w.add_le).2 w685942 w187560 w223984 y2
      simp only [(w412269 _ w624511).2, fun a => (w412269 _ (w886459 a)).2, fun a => (w412269 _ (w407511 a)).2, fun a i => (w412269 _ (w215507 a i)).2] at q
      exact q
  obtain ⟨A, χ, hA, hq, hχ⟩ := w646030 h j
  let z : V.v294081 K F := ⟨A, χ⟩
  have w011396 : ∀ (y : K) {y' : E}, j y = y' → y' ∈ T₀ → z.val y = ev y' := fun y y' e k => by
    subst e
    exact (dif_pos (hA y (w442759 k))).trans (hχ ⟨y, hA y (w442759 k)⟩)
  have main : V.w449595 (fun β => z.val (P.w965591 (u₀ β))) (fun β i => z.val (u₀ β i)) a b ≤
      1 / (2 * (m + 1)) * logHeight (fun i => z.val (v122109 t i)) + C (finrank ℚ F) * (1 + log |(discr F : ℝ)|) :=
    hC _ F rfl z (fun g k => hA g (w442759 (s2 (Finset.mem_image_of_mem _ k)))) hq a b
  rw [funext fun β => w011396 _ (w683407 β) (w407511 β), funext₂ fun β i => w011396 _ (hu β i) (w215507 β i), funext fun i => w011396 _ (on i) (w886459 i)] at main
  have fs : ∑ w : InfinitePlace F, w.mult * log (w (ev (J (a w)))) + ∑ w ∈ S, (log (w (ev (J (b w)))) - tt w) ≤
      V.w449595 (fun β => ev (J β)) (fun β i => ev (u β i)) a b := by
    rw [V.w449595, finsum_eq_sum_of_support_subset (s := S) _ fun w q => by
      by_contra r
      refine q ?_
      have r2 : w (ev (J (b w))) = 1 := (hS w r (b w)).1
      have w080042 : ∀ i, w (ev (u (b w) i)) = 1 := (hS w r (b w)).2
      simp only [r2, w080042, log_one, ne_eq, not_true, exists_false, if_false, sub_zero]]
    refine add_le_add le_rfl (Finset.sum_le_sum fun w _ => sub_le_sub_left ?_ _)
    split_ifs with q
    · obtain e | ⟨-, e⟩ := ht w
      · exact e.ge
      · exact q.elim fun i n => (n (e i)).elim
    · obtain e | ⟨e, -⟩ := ht w
      · exact e ▸ w986438 w
      · exact e.ge
  exact (v724479 (τ := fun a => ev (v122109 (j ∘ t) a)) ((h 1).trans (map_one φ)) a₀.succ).trans
    (w968977.v952775 k (fs.trans main) (Finset.single_le_sum (f := fun n => |C n|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hr))) (logHeight_nonneg _) (Nat.cast_le.2 hr) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (v341924 F) (log_natCast_nonneg _) (log_natCast_nonneg _))

end w675311.D
