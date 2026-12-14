import P.M91970
import P.M04368

set_option autoImplicit false

noncomputable section

open MeasureTheory Metric Set Filter Topology w439130.w772194
open scoped ContDiff

namespace w675311

namespace w833941
variable {n : ℕ}

theorem w441751 (v : v506607 n) : 0 ≤ w142498 v := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem w499190 (L : w566298) {l : ℝ} (hl : 1 ≤ l) (y : v506607 n) (q v : v506607 (n + 1)) : w142498 (T n v) ≤
    (1 + w142498 (T n q - y)) ^ 2 * w292380 (fun q : v506607 (n + 1) => l * Real.log (1 + w142498 (T n q - y))) q v := by
  have c2 : ∀ z, ContDiffAt ℝ 2 (w142498 : v506607 n → ℝ) z := fun z => (w599928.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
  obtain ⟨d0, d1, d2⟩ := w349983 l (w441751 (T n q - y))
  have e := L.2.1 _ _ ((fun x => l * Real.log (1 + x)) ∘ (w142498 : v506607 n → ℝ)) (fun q => T n q - y) q v (d0.comp _ (c2 _))
    (((T n).analyticAt q).fun_sub analyticAt_const)
  have f : fderiv ℂ (fun q => T n q - y) q = T n := ((T n).hasFDerivAt.sub_const y).fderiv
  have e' := L.2.2.1 _ (fun x => l * Real.log (1 + x)) w142498 (T n q - y) (T n v) (c2 _) d0
  rw [d1, d2, (L.2.2.2 n _ _).1, (L.2.2.2 n _ _).2] at e'
  rw [f] at e
  exact (v952775 hl (w441751 _) (w441751 _) (w533624 _ _)).trans_eq (congrArg ((1 + w142498 (T n q - y)) ^ 2 * ·) (e.trans e').symm)

theorem w798643 (P : w743135) {Ω : Set (v506607 (n + 1))} (o : IsOpen Ω) {W : v506607 (n + 1) → ℝ}
    (h : ∀ q ∈ Ω, ∃ U w, IsOpen U ∧ T n q ∈ U ∧ w668776 U w ∧ w871701 U w ∧ W =ᶠ[𝓝 q] w ∘ T n) : w735272 Ω W := by
  have c := (T n).continuous
  have lift : ∀ U w, w668776 U w → w668776 (T n ⁻¹' U) (w ∘ T n) := fun U w k =>
    ⟨w011172 k.1 c, fun q m => (k.2 _ m).imp fun b e => c.continuousAt.eventually e⟩
  have wt : w668776 Ω W := by
    refine ⟨w730099 fun q m => ?_, fun q m => ?_⟩ <;> obtain ⟨U, w, w121314, mU, k, -, e⟩ := h q m
    · exact ⟨_, (w121314.preimage c).mem_nhds mU, _, (lift U w k).1, e⟩
    · exact ((lift U w k).2 q mU).imp fun b p => (p.and e).mono fun _ u => u.1.trans_eq u.2.symm
  refine (P _ Ω W o wt).1 fun q m ψ s w382937 v => ?_
  obtain ⟨U, w, w121314, mU, k, w684822, e⟩ := h q m
  have p' : w735272 (T n ⁻¹' U) (w ∘ T n) := ⟨lift U w k, fun y v H => by
    have := ((P _ U w w121314 k).1 w684822).2 (T n y) (T n v) fun ζ m => by simpa only [mem_preimage, map_add, map_smul] using H ζ m
    simpa only [Function.comp_apply, map_add, map_smul] using this⟩
  exact (P _ _ _ (w121314.preimage c) (lift U w k)).2 p' q mU ψ s (w382937.congr (e.mono fun x u => congrArg (· - ψ x) u)) v

theorem v463997 (L : w316825) {f : ℂ → ℂ} {c : ℂ} {γ e : ℝ} (w331914 : 0 < γ) (e0 : 0 ≤ e) (d : DifferentiableOn ℂ f (ball c √γ)) :
    ENNReal.ofReal (γ * ‖f c‖ ^ 2 * e) ≤ ∫⁻ s in ball c √γ, ENNReal.ofReal (‖f s‖ ^ 2 * e) :=
  w739387 (u := fun s => ‖f s‖ ^ 2) w331914 e0 (((L 1 (ball (fun _ => c) √γ) isOpen_ball).1 (fun z => f (z 0))
    (d.comp (differentiable_apply 0).differentiableOn fun _ m => (pre c (Real.sqrt_pos.2 w331914)).ge m)).2 _ _ (Real.sqrt_pos.2 w331914) subset_rfl)

theorem v202846 (L : w566298) {Ω : Set (v506607 (n + 1))} {G : v506607 (n + 1) → ℂ} {F : v506607 (n + 1) → ℝ} {g : v506607 n → ℂ} {y : v506607 n}
    {r l : ℝ} (hl : 1 ≤ l) (hg : ContDiff ℝ ∞ g) (h : ∀ q ∈ Ω, (T n q ∈ ball y r ∧ G =ᶠ[𝓝 q] g ∘ T n ∧
      F =ᶠ[𝓝 q] fun q => (1 + n * r ^ 2) ^ 2 * w142498 fun j => w117638 g (T n q) (w984732 j)) ∨
        (G =ᶠ[𝓝 q] fun _ => 0) ∧ F =ᶠ[𝓝 q] fun _ => 0) :
    w557413 Ω G F fun q => l * Real.log (1 + w142498 (T n q - y)) := by
  refine ⟨fun q m => ?_, (w215553 l y).contDiffOn, fun q m => ?_, fun q m => ?_⟩
  · rcases h q m with ⟨-, e, -⟩ | ⟨e, -⟩
    · exact ((hg.comp w981958).contDiffAt.congr_of_eventuallyEq e).contDiffWithinAt
    · exact (contDiffAt_const.congr_of_eventuallyEq e).contDiffWithinAt
  · rcases h q m with ⟨-, -, e⟩ | ⟨-, e⟩
    · have c : Continuous fun ξ => w142498 fun j => w117638 g ξ (w984732 j) := w930378 hg w984732
      exact ((continuous_const.mul (c.comp (T n).continuous)).continuousAt.congr e.symm).continuousWithinAt
    · exact (continuousAt_const.congr e.symm).continuousWithinAt
  have w702372 := fun v => (mul_nonneg_iff_of_pos_left (pow_pos (add_pos_of_pos_of_nonneg one_pos (w441751 _)) 2)).1
    ((w441751 _).trans (w499190 L hl y q v))
  rcases h q m with ⟨b, e, f⟩ | ⟨e, f⟩ <;> rw [f.self_of_nhds]
  · refine ⟨mul_nonneg (sq_nonneg _) (w441751 _), fun v => ⟨w702372 v, ?_⟩⟩
    have d : w117638 G q v = w117638 g (T n q) (T n v) := by rw [w117638, w117638, e.fderiv_eq, v460242 hg, v460242 hg, map_smul]
    have a : ‖w117638 g (T n q) (T n v)‖ ^ 2 ≤ (w142498 fun j => w117638 g (T n q) (w984732 j)) * w142498 (T n v) := v034485 _ _
    rw [d]
    refine a.trans ((mul_le_mul_of_nonneg_left ((w499190 L hl y q v).trans (mul_le_mul_of_nonneg_right (w236842 b) (w702372 v))) (w441751 _)).trans_eq ?_)
    exact (mul_assoc _ _ _).symm.trans (congrArg (· * _) (mul_comm _ _))
  · refine ⟨le_rfl, fun v => ⟨w702372 v, ?_⟩⟩
    rw [w117638, e.fderiv_eq]
    simp

end w833941
open w833941

theorem w690856 : w705132 → w100376 := by
  classical
  intro z n Z
  obtain ⟨Ω, root, a, w603763, w726233, h1, h2⟩ := z.w005637 n Z
  have o := w603763.1
  have w908345 := (T n).continuous
  replace h1 : ∀ q ∈ Ω, (T n q, root q) ∈ Z.w715738 ∧ ‖q 0 - root q‖ ≤ 1 := h1
  have cr : ∀ q ∈ Ω, ContinuousAt root q := fun q m => w726233.continuousOn.continuousAt (o.mem_nhds m)
  have w118672 : ∀ U t, Z.w166675 U t → ∀ q ∈ Ω, T n q ∈ U → root q = t (T n q) → ∀ᶠ q' in 𝓝 q, root q' = t (T n q') :=
    fun U t s q m u e => by
      have k := (z.w364208 n 0 0 Z Fin.elim0).2.1 _ (h1 q m).1 U t s u e.symm
      have : Tendsto (fun q' => (T n q', root q')) (𝓝 q) (𝓝[Z.w715738] (T n q, root q)) := tendsto_nhdsWithin_iff.2
        ⟨w908345.continuousAt.prodMk (cr q m), eventually_of_mem (o.mem_nhds m) fun q' m' => (h1 q' m').1⟩
      exact (this.eventually k).mono fun _ => Eq.symm
  have gp : ∀ p ∈ Z.w715738, 0 < Z.w938749 a p.1 := fun p m =>
    pow_pos (div_pos (norm_pos_iff.2 m.2) (pow_pos (add_pos_of_pos_of_nonneg two_pos (w441751 _)) _)) _
  refine ⟨a, fun U t y r sh hU => ⟨2 * (NNReal.pi * Real.toNNReal ((1 + n * r ^ 2) ^ 2)), fun w l g hw hl hg => ?_⟩⟩
  have w857491 : w735272 Ω fun q => w (T n q, root q) := w798643 z.w951385 o fun q m => by
    have d : Differentiable ℂ fun ξ : v506607 n => (Fin.cons (q 0) ξ : v506607 (n + 1)) :=
      Differentiable.finCons (F' := fun _ => ℂ) (differentiable_const _) differentiable_id
    have e : (Fin.cons (q 0) (T n q) : v506607 (n + 1)) = q := Fin.cons_self_tail q
    have s : Z.w166675 ((fun ξ : v506607 n => (Fin.cons (q 0) ξ : v506607 (n + 1))) ⁻¹' Ω) fun ξ => root (Fin.cons (q 0) ξ) :=
      ⟨o.preimage d.continuous, w726233.comp d.differentiableOn (mapsTo_preimage _ _), fun ξ u => by
        have := (h1 _ u).1
        rwa [w938039] at this⟩
    have u : T n q ∈ (fun ξ : v506607 n => (Fin.cons (q 0) ξ : v506607 (n + 1))) ⁻¹' Ω := mem_preimage.2 (mem_of_eq_of_mem e m)
    exact ⟨_, _, s.1, u, (hw _ _ s).1, (hw _ _ s).2,
      (w118672 _ _ s q m u (congrArg root e.symm)).mono fun q' p => congrArg (fun x => w (T n q', x)) p⟩
  obtain ⟨G, w979360, w400965⟩ : ∃ G : v506607 (n + 1) → ℂ, (∀ q, root q = t (T n q) → G q = g (T n q)) ∧ ∀ q, root q ≠ t (T n q) → G q = 0 :=
    ⟨fun q => if root q = t (T n q) then g (T n q) else 0, fun _ e => if_pos e, fun _ e => if_neg e⟩
  obtain ⟨F, w459039, w042989⟩ : ∃ F : v506607 (n + 1) → ℝ, (∀ q, root q = t (T n q) →
      F q = (1 + n * r ^ 2) ^ 2 * w142498 fun j => w117638 g (T n q) (w984732 j)) ∧ ∀ q, root q ≠ t (T n q) → F q = 0 :=
    ⟨fun q => if root q = t (T n q) then (1 + n * r ^ 2) ^ 2 * w142498 fun j => w117638 g (T n q) (w984732 j) else 0,
      fun _ e => if_pos e, fun _ e => if_neg e⟩
  have off : ∀ q, T n q ∉ tsupport g → G q = 0 ∧ F q = 0 := fun q s => by
    by_cases e : root q = t (T n q)
    · have : (w142498 fun j => w117638 g (T n q) (w984732 j)) = 0 := w595411 w984732 s
      rw [w979360 q e, w459039 q e, this, mul_zero]
      exact ⟨image_eq_zero_of_notMem_tsupport s, rfl⟩
    · exact ⟨w400965 q e, w042989 q e⟩
  have w293545 := v202846 z.w446973 (Ω := Ω) (G := G) (F := F) (y := y) (r := r) hl hg.1 fun q m => by
    by_cases s : T n q ∈ tsupport g
    · have b := hg.2.2 s
      have u := hU (ball_subset_closedBall b)
      by_cases e : root q = t (T n q)
      · exact Or.inl ⟨b, (w118672 U t sh q m u e).mono w979360, (w118672 U t sh q m u e).mono w459039⟩
      · have c0 : ContinuousAt (fun q => t (T n q)) q :=
          (sh.2.1.continuousOn.continuousAt (sh.1.mem_nhds u)).tendsto.comp w908345.continuousAt.tendsto
        have c : ContinuousAt (fun q => root q - t (T n q)) q := (cr q m).sub c0
        have k : ∀ᶠ q' in 𝓝 q, root q' ≠ t (T n q') := (c.eventually_ne (sub_ne_zero.2 e)).mono fun _ p => sub_ne_zero.1 p
        exact Or.inr ⟨k.mono w400965, k.mono w042989⟩
    · have k : ∀ᶠ q' in 𝓝 q, T n q' ∉ tsupport g := w908345.continuousAt.eventually ((isClosed_tsupport g).isOpen_compl.mem_nhds s)
      exact Or.inr ⟨k.mono fun q' p => (off q' p).1, k.mono fun q' p => (off q' p).2⟩
  obtain ⟨H, w797778, w596958⟩ := z.w234242 _ Ω G F _ _ w603763 w857491 w293545
  refine ⟨fun p => H (Fin.cons p.2 p.1), fun U' t' s' => ?_, fun U' t' s' => ?_⟩
  · exact w797778.comp (DifferentiableOn.finCons (F' := fun _ => ℂ) s'.2.1 differentiableOn_id) fun ξ m =>
      (h2 _ (s'.2.2 ξ m) (t' ξ) (by simpa using gp _ (s'.2.2 ξ m))).1
  refine le_trans ?_ (w596958.trans ?_)
  · refine low o (w766448 o ((w293545.1.continuousOn.sub w797778.continuousOn).norm.pow 2) w857491.1.1 w293545.2.1.continuousOn) s'.1 fun ξ m => ?_
    have b : ∀ s ∈ ball (t' ξ) √(Z.w938749 a ξ), (Fin.cons s ξ : v506607 (n + 1)) ∈ Ω ∧ root (Fin.cons s ξ) = t' ξ := fun s u =>
      h2 (ξ, t' ξ) (s'.2.2 ξ m) s ((Real.lt_sqrt (norm_nonneg _)).1 (mem_ball_iff_norm.1 u))
    have d : DifferentiableOn ℂ (fun s => H (Fin.cons s ξ)) (ball (t' ξ) √(Z.w938749 a ξ)) :=
      w797778.comp (DifferentiableOn.finCons (F' := fun _ => ℂ) differentiableOn_id (differentiableOn_const ξ)) fun s u => (b s u).1
    have key : ∀ c : ℂ, (t' ξ = t ξ → c = g ξ) → (t' ξ ≠ t ξ → c = 0) → ∃ (c' : ℂ) (ρ : ℝ) (u : ℂ → ENNReal),
        (∀ s ∈ ball c' ρ, (Fin.cons s ξ : v506607 (n + 1)) ∈ Ω ∧ u s = ENNReal.ofReal (‖G (Fin.cons s ξ) - H (Fin.cons s ξ)‖ ^ 2 *
          Real.exp (-(w (T n (Fin.cons s ξ), root (Fin.cons s ξ)) + l * Real.log (1 + w142498 (T n (Fin.cons s ξ) - y)))))) ∧
        ENNReal.ofReal (Z.w938749 a ξ * ‖c - H (Fin.cons (t' ξ) ξ)‖ ^ 2 * Real.exp (-(w (ξ, t' ξ) + l * Real.log (1 + w142498 (ξ - y))))) ≤
          ∫⁻ s in ball c' ρ, u s := fun c c1 c0 => by
      have k := v463997 z.w126121 (f := fun s => c - H (Fin.cons s ξ)) (c := t' ξ) (γ := Z.w938749 a ξ) (gp (ξ, t' ξ) (s'.2.2 ξ m))
        (Real.exp_nonneg (-(w (ξ, t' ξ) + l * Real.log (1 + w142498 (ξ - y))))) (d.const_sub c)
      refine ⟨_, _, _, fun s u => ⟨(b s u).1, ?_⟩, k⟩
      have g1 := w979360 (Fin.cons s ξ)
      have w586492 := w400965 (Fin.cons s ξ)
      rw [w938039, (b s u).2] at g1 w586492
      have w659517 : G (Fin.cons s ξ) = c := (em (t' ξ = t ξ)).elim (fun e => (g1 e).trans (c1 e).symm) fun e => (w586492 e).trans (c0 e).symm
      simp only [w938039, (b s u).2, w659517]
    exact key _ (fun e => if_pos e) fun e => if_neg e
  · have k : v296260 Ω F ((fun q => w (T n q, root q)) + fun q => l * Real.log (1 + w142498 (T n q - y))) ≤
        (NNReal.pi * Real.toNNReal ((1 + n * r ^ 2) ^ 2) : NNReal) *
          v296260 (ball y r) (fun ξ => w142498 fun j => w117638 g ξ (w984732 j)) fun ξ => w (ξ, t ξ) + v798554 l y (ξ, t ξ) := by
      refine up o isOpen_ball (c := t) fun q m w085608 => ?_
      have f1 : F q ≠ 0 := fun e => w085608 (by simp only [e, zero_mul, ENNReal.ofReal_zero])
      have e : root q = t (T n q) := by_contra fun e => f1 (w042989 q e)
      refine ⟨hg.2.2 (by_contra fun s => f1 (off q s).2), (congrArg (fun x => ‖q 0 - x‖) e).symm.trans_le (h1 q m).2, le_of_eq ?_⟩
      show ENNReal.ofReal (F q * Real.exp (-(w (T n q, root q) + l * Real.log (1 + w142498 (T n q - y))))) =
        ENNReal.ofReal ((1 + n * r ^ 2) ^ 2) * ENNReal.ofReal ((w142498 fun j => w117638 g (T n q) (w984732 j)) *
          Real.exp (-(w (T n q, t (T n q)) + l * Real.log (1 + w142498 (T n q - y)))))
      rw [w459039 q e, e, ← ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
    refine (mul_le_mul' le_rfl k).trans_eq ?_
    rw [← mul_assoc]
    exact congrArg (· * _) (ENNReal.coe_mul 2 _).symm

end w675311
