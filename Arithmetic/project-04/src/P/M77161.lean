import P.M17190

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v262492
open w772194 (v506607 w142498)

private def w191924 {N r : ℕ} (ξ : Fin r → v506607 N) (v : v506607 N) : ℝ :=
  ∑ i, (Real.log (w142498 (v - ξ i)) - Real.log (1 + w142498 v))

private lemma w635371 {N : ℕ} (v : v506607 N) : 0 ≤ w142498 v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma w462163 {N : ℕ} (v : v506607 N) : w142498 (-v) = w142498 v := by
  unfold w772194.w142498
  simp

private lemma w066528 {N : ℕ} (v : v506607 N) : w142498 v ≤ N * ‖v‖ ^ 2 := by
  unfold w772194.w142498
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin N, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
    _ = N * ‖v‖ ^ 2 := by simp

private lemma w612437 {N : ℕ} (v : v506607 N) : ‖v‖ ^ 2 ≤ w142498 v := by
  have h : ‖v‖ ≤ Real.sqrt (w142498 v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    have hi : ‖v i‖ ^ 2 ≤ w142498 v :=
      Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    simpa [abs_of_nonneg (norm_nonneg (v i))] using Real.abs_le_sqrt hi
  calc ‖v‖ ^ 2 ≤ Real.sqrt (w142498 v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = w142498 v := Real.sq_sqrt (w635371 v)

private lemma w115502 {N : ℕ} (a b : v506607 N) : w142498 (a - b) ≤ 2 * w142498 a + 2 * w142498 b := by
  unfold w772194.w142498
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : ‖(a - b) i‖ ≤ ‖a i‖ + ‖b i‖ := by simpa using norm_sub_le (a i) (b i)
  nlinarith [norm_nonneg ((a - b) i), norm_nonneg (a i), norm_nonneg (b i), sq_nonneg (‖a i‖ - ‖b i‖)]

private lemma w138283 {N : ℕ} (v b : v506607 N) : w142498 (v - b) ≤ 2 * (1 + w142498 b) * (1 + w142498 v) := by
  have := w115502 v b
  nlinarith [w635371 v, w635371 b, mul_nonneg (w635371 v) (w635371 b)]

private lemma w278662 {N : ℕ} (v b : v506607 N) : 1 + w142498 v ≤ 2 * (1 + w142498 b) * (1 + w142498 (v - b)) := by
  have h := w115502 (v - b) (-b)
  rw [sub_neg_eq_add, sub_add_cancel, w462163] at h
  nlinarith [w635371 (v - b), w635371 b, mul_nonneg (w635371 (v - b)) (w635371 b)]

private lemma w293463 {N r : ℕ} (ξ : Fin r → v506607 N) (v : v506607 N) (w573381 : ∀ i, 0 < w142498 (v - ξ i)) :
    Real.exp (w191924 ξ v) = ∏ i, w142498 (v - ξ i) / (1 + w142498 v) := by
  have h1 : 0 < 1 + w142498 v := by linarith [w635371 v]
  unfold w191924
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Real.exp_sub, Real.exp_log (w573381 i), Real.exp_log h1]

private lemma w845577 {N r : ℕ} (ξ : Fin r → v506607 N) (v : v506607 N) (w573381 : ∀ i, 0 < w142498 (v - ξ i)) :
    w191924 ξ v ≤ ∑ j, Real.log (2 * (1 + w142498 (ξ j))) ∧
      ∀ i, w191924 ξ v ≤ Real.log (w142498 (v - ξ i)) + ∑ j, Real.log (2 * (1 + w142498 (ξ j))) := by
  have w936119 : 0 < 1 + w142498 v := by linarith [w635371 v]
  have w220495 : ∀ j, Real.log (w142498 (v - ξ j)) - Real.log (1 + w142498 v) ≤ Real.log (2 * (1 + w142498 (ξ j))) := by
    intro j
    have hK : 0 < 2 * (1 + w142498 (ξ j)) := by linarith [w635371 (ξ j)]
    rw [sub_le_iff_le_add, ← Real.log_mul hK.ne' w936119.ne']
    exact Real.log_le_log (w573381 j) (w138283 v (ξ j))
  have hK : ∀ j, 0 ≤ Real.log (2 * (1 + w142498 (ξ j))) := fun j =>
    Real.log_nonneg (by linarith [w635371 (ξ j)])
  have hle : ∀ j, Real.log (w142498 (v - ξ j)) - Real.log (1 + w142498 v) ≤ Real.log (w142498 (v - ξ j)) := fun j => by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + w142498 v by linarith [w635371 v])
    linarith
  unfold w191924
  refine ⟨Finset.sum_le_sum fun j _ => w220495 j, fun i => ?_⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h2 : ∑ j ∈ Finset.univ.erase i, (Real.log (w142498 (v - ξ j)) - Real.log (1 + w142498 v)) ≤
      ∑ j, Real.log (2 * (1 + w142498 (ξ j))) :=
    (Finset.sum_le_sum fun j _ => w220495 j).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun j _ _ => hK j)
  linarith [hle i]

private lemma w402171 {N r : ℕ} (ξ : Fin r → v506607 N) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ c > (0 : ℝ), ∀ v, (∀ i, 0 < w142498 (v - ξ i)) →
      ((∀ j, ρ ≤ ‖v - ξ j‖) → c ≤ Real.exp (w191924 ξ v)) ∧
      ∀ i, ‖v - ξ i‖ < ρ → (∀ j, j ≠ i → ρ ≤ ‖v - ξ j‖) → c * ‖v - ξ i‖ ^ 2 ≤ Real.exp (w191924 ξ v) := by
  have hK : ∀ j, 0 < 2 * (1 + w142498 (ξ j)) := fun j => by linarith [w635371 (ξ j)]
  have w337119 : 0 < ρ ^ 2 := pow_pos hρ 2
  have w372611 : 0 < 1 + N * ρ ^ 2 := by positivity
  set b : Fin r → ℝ := fun j =>
    min (ρ ^ 2 / ((1 + ρ ^ 2) * (2 * (1 + w142498 (ξ j))))) (1 / (2 * (1 + w142498 (ξ j)) * (1 + N * ρ ^ 2))) with w749989
  have hb : ∀ j, 0 < b j := fun j =>
    lt_min (div_pos w337119 (mul_pos (by positivity) (hK j))) (div_pos one_pos (mul_pos (hK j) w372611))
  refine ⟨∏ j, b j, Finset.prod_pos fun j _ => hb j, fun v w573381 => ?_⟩
  rw [w293463 ξ v w573381]
  have hfac : ∀ j, w142498 (v - ξ j) / (2 * (1 + w142498 (ξ j)) * (1 + w142498 (v - ξ j))) ≤ w142498 (v - ξ j) / (1 + w142498 v) :=
    fun j => div_le_div_of_nonneg_left (w573381 j).le (by linarith [w635371 v]) (w278662 v (ξ j))
  have w965006 : ∀ j, ρ ≤ ‖v - ξ j‖ → b j ≤ w142498 (v - ξ j) / (1 + w142498 v) := by
    intro j hj
    have ht : ρ ^ 2 ≤ w142498 (v - ξ j) := (pow_le_pow_left₀ hρ.le hj 2).trans (w612437 _)
    refine (min_le_left _ _).trans (le_trans ?_ (hfac j))
    rw [div_le_div_iff₀ (mul_pos (by positivity) (hK j)) (mul_pos (hK j) (by linarith))]
    nlinarith [hK j]
  have w752278 : ∀ j, ‖v - ξ j‖ < ρ → b j * ‖v - ξ j‖ ^ 2 ≤ w142498 (v - ξ j) / (1 + w142498 v) := by
    intro j hj
    have w038255 : w142498 (v - ξ j) ≤ N * ρ ^ 2 :=
      (w066528 _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hj.le 2) (Nat.cast_nonneg _))
    have w342257 : ‖v - ξ j‖ ^ 2 ≤ w142498 (v - ξ j) := w612437 _
    refine le_trans ?_ (hfac j)
    calc b j * ‖v - ξ j‖ ^ 2 ≤ 1 / (2 * (1 + w142498 (ξ j)) * (1 + N * ρ ^ 2)) * w142498 (v - ξ j) :=
          mul_le_mul (min_le_right _ _) w342257 (sq_nonneg _) (div_pos one_pos (mul_pos (hK j) w372611)).le
      _ ≤ w142498 (v - ξ j) / (2 * (1 + w142498 (ξ j)) * (1 + w142498 (v - ξ j))) := by
        rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left (w573381 j).le (mul_pos (hK j) (by linarith [w573381 j]))
          (mul_le_mul_of_nonneg_left (by linarith) (hK j).le)
  have hq : ∀ j, 0 ≤ w142498 (v - ξ j) / (1 + w142498 v) := fun j => div_nonneg (w573381 j).le (by linarith [w635371 v])
  refine ⟨fun w264725 => Finset.prod_le_prod₀ (fun j _ => (hb j).le) fun j _ => w965006 j (w264725 j), fun i hi w258893 => ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => w142498 (v - ξ j) / (1 + w142498 v)) (Finset.mem_univ i)]
  calc b i * (∏ j ∈ Finset.univ.erase i, b j) * ‖v - ξ i‖ ^ 2
        = (b i * ‖v - ξ i‖ ^ 2) * ∏ j ∈ Finset.univ.erase i, b j := by ring
    _ ≤ w142498 (v - ξ i) / (1 + w142498 v) * ∏ j ∈ Finset.univ.erase i, w142498 (v - ξ j) / (1 + w142498 v) :=
        mul_le_mul (w752278 i hi)
          (Finset.prod_le_prod₀ (fun j _ => (hb j).le) fun j hj => w965006 j (w258893 j (Finset.ne_of_mem_erase hj)))
          (Finset.prod_nonneg fun j _ => (hb j).le) (hq i)

private lemma w557297 {X : Type} [TopologicalSpace X] {N : ℕ} (U : w166840 X N) : U.v372544 id 1 := by
  refine ⟨fun x _ => IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Unit)
    ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ, (Homeomorph.prodUnique _ Unit).symm,
      fun _ => rfl⟩, fun x _ => ?_⟩
  simp

private lemma w937707 (l : v602443) {X : Type} [TopologicalSpace X] {N : ℕ} (U : w166840 X N) (hU : U.w169128)
    {φ : X → ℝ} (hφ : U.w021741 φ) {ξ : v506607 N} (hξ : MvPolynomial.eval ξ U.Δ ≠ 0) :
    ∃ c : ℝ, ∀ᶠ ζ in 𝓝 ξ, ∀ x ∈ U.v288850 ζ, φ x ≤ c := by
  obtain ⟨a, C, hC⟩ := ((l.w998366 N X U hU).2.2.2.2.2.2.2.2 φ hφ).2
  set G : v506607 N → ℝ := fun ζ => a * ((U.Δ.totalDegree + 1) * Real.log (1 + w142498 ζ) -
    Real.log ‖MvPolynomial.eval ζ U.Δ‖) + C
  have w654061 : Continuous fun ζ : v506607 N => w142498 ζ := by
    unfold w772194.w142498; fun_prop
  have hpos : (1 : ℝ) + w142498 ξ ≠ 0 := by
    have : 0 ≤ w142498 ξ := Finset.sum_nonneg fun _ _ => by positivity
    positivity
  have hG : ContinuousAt G ξ := by
    refine ContinuousAt.add (ContinuousAt.mul continuousAt_const (ContinuousAt.sub ?_ ?_)) continuousAt_const
    · exact continuousAt_const.mul ((continuousAt_const.add w654061.continuousAt).log hpos)
    · exact ((MvPolynomial.continuous_eval U.Δ).continuousAt.norm).log (norm_ne_zero_iff.mpr hξ)
  refine ⟨G ξ + 1, ?_⟩
  filter_upwards [hG.eventually (gt_mem_nhds (lt_add_one (G ξ)))] with ζ hζ x hx
  obtain ⟨w535796, hxp⟩ := hx
  have hxp : U.p x = ζ := hxp
  have h := hC x w535796
  simp only [w166840.α, hxp] at h
  linarith

private lemma w018588 (l : v602443) {X : Type} [TopologicalSpace X] {n r : ℕ} (U : w166840 X (n + 1))
    (hU : U.w712291) (ξ : Fin r → v506607 (n + 1)) :
    ∃ V : w166840 X (n + 1), U.w575226 V 1 ∧ V.p = U.p ∧ ∀ x ∈ V.Ω, ∀ i, 0 < w142498 (U.p x - ξ i) := by
  classical
  set Q : MvPolynomial (Fin (n + 1)) ℂ := ∏ i, (MvPolynomial.X 0 - MvPolynomial.C (ξ i 0)) with hQ
  have w038563 : ∀ v : v506607 (n + 1), MvPolynomial.eval v Q = ∏ i, (v 0 - ξ i 0) := fun v => by
    simp [hQ]
  have w245098 : U.w418478 fun x => ∏ i, (U.p x 0 - ξ i 0) := by
    have := (l.w998366 (n + 1) X U hU.1).1 Q
    simpa only [w038563] using this
  have w307765 : Q ≠ 0 := by
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (Finset.univ.image fun i => ξ i 0)
    intro h
    have h' := w038563 (fun _ => c)
    rw [h, map_zero] at h'
    refine (Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr ?_) h'.symm
    rintro rfl
    exact hc (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  obtain ⟨v, w573381⟩ : ∃ v, MvPolynomial.eval v (U.Δ * Q) ≠ 0 := by
    by_contra h
    simp only [ne_eq, not_exists, not_not] at h
    exact mul_ne_zero hU.1.1 w307765 (MvPolynomial.funext fun v => by simpa using h v)
  rw [map_mul] at w573381
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  have w291618 := l.w793227 (n + 1) X U hU.1
  have w795580 : 0 < U.v957260 := by
    rw [← w291618.2.1 (U.p x₀) (hU.1.2.1 x₀ hx₀)]
    exact (Set.ncard_pos (hU.1.2.2.2 _)).mpr ⟨x₀, hx₀, rfl⟩
  have w713276 : (U.v288850 v).Nonempty := by
    rw [← Set.ncard_pos (hU.1.2.2.2 v), w291618.2.1 v (left_ne_zero_of_mul w573381)]
    exact w795580
  obtain ⟨x, w535796, hxp⟩ := w713276
  have hxp : U.p x = v := hxp
  obtain ⟨V, hUV, hp, hg⟩ := (l.w456633 (n + 1) X U _ hU w245098
    ⟨x, w535796, by rw [hxp, ← w038563]; exact right_ne_zero_of_mul w573381⟩).1
  refine ⟨V, hUV, hp, fun y hy i => ?_⟩
  have hi : U.p y 0 - ξ i 0 ≠ 0 := Finset.prod_ne_zero_iff.mp (hg y hy) i (Finset.mem_univ i)
  exact Finset.sum_pos' (fun _ _ => by positivity)
    ⟨0, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr (by simpa using hi)) 2⟩

private lemma w283877 (l : v602443) {X : Type} [TopologicalSpace X] {N r : ℕ} (V : w166840 X N)
    (hV : V.w169128) (ξ : Fin r → v506607 N) (hpos : ∀ x ∈ V.Ω, ∀ i, 0 < w142498 (V.p x - ξ i)) :
    V.v414791 (w191924 ξ ∘ V.p) := by
  classical
  obtain ⟨w724196, -, -, -, -, w022101, w449721, w907538, -⟩ := l.w998366 N X V hV
  have hsum : ∀ (s : Finset (Fin r)) (B : Fin r → X → ℝ), (∀ i, V.w026923 (B i)) → V.w026923 (∑ i ∈ s, B i) := by
    intro s B hB
    induction s using Finset.induction_on with
    | empty => simpa using w022101
    | insert a s ha ih => rw [Finset.sum_insert ha]; exact w907538 _ _ (hB a) ih
  refine ⟨∑ i, fun x => Real.log (w142498 (V.p x - ξ i)), ∑ _i : Fin r, V.α,
    hsum _ _ fun i => ?_, hsum _ _ fun _ => w449721, ?_⟩
  · refine ⟨N, fun j x => V.p x j - ξ i j, fun j => ?_, fun x hx => ⟨hpos x hx i, rfl⟩⟩
    have h := w724196 (MvPolynomial.X j - MvPolynomial.C (ξ i j))
    simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C] at h
    exact h
  · funext x
    simp [w191924, w166840.α, Finset.sum_apply, Finset.sum_sub_distrib]

private lemma v883496 (l : v602443) {X : Type} [TopologicalSpace X] {n r : ℕ} (U V : w166840 X (n + 1))
    (hU : U.w712291) (hUV : U.w575226 V 1) (ξ : Fin r → v506607 (n + 1))
    (hξ : ∀ i, MvPolynomial.eval (ξ i) U.Δ ≠ 0) (hpos : ∀ x ∈ V.Ω, ∀ i, 0 < w142498 (U.p x - ξ i))
    (Λ : X → ℝ) (μ : ℕ) (hΛ : U.w021741 Λ) (f : X → ℂ) (hf : f ∈ V.v832321 (Λ + (μ : ℝ) • (w191924 ξ ∘ U.p))) :
    ∃ g ∈ U.v832321 Λ, EqOn g f V.Ω ∧ ∀ i, U.w138053 g (ξ i) μ := by
  obtain ⟨w519843, w029106, C, hC⟩ := hf
  set c0 : ℝ := ∑ j, Real.log (2 * (1 + w142498 (ξ j))) with hc0
  obtain ⟨h, hh, w412011, -⟩ := hUV.2.2.1
  have hVU : V.Ω ⊆ U.Ω := fun x hx => by rw [w412011] at hx; exact hx.1
  set C' : ℝ := max C 0 with hC'
  have w975611 : 0 ≤ C' := le_max_right _ _
  have hbound : ∀ x ∈ V.Ω, ‖f x‖ ^ 2 ≤ C' * Real.exp (Λ x + μ * w191924 ξ (U.p x)) := by
    intro x hx
    have hx' := hC x hx
    simp only [Pi.add_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul] at hx'
    exact hx'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have w683248 : ∀ x ∈ V.Ω, w191924 ξ (U.p x) ≤ c0 ∧
      ∀ i, w191924 ξ (U.p x) ≤ Real.log (w142498 (U.p x - ξ i)) + c0 :=
    fun x hx => w845577 ξ (U.p x) (hpos x hx)
  have w118556 : f ∈ (V.pull id).v832321 Λ := by
    refine ⟨w519843, w029106, C' * Real.exp (μ * c0), fun x hx => (hbound x hx).trans ?_⟩
    rw [mul_assoc, ← Real.exp_add]
    have h1 := mul_le_mul_of_nonneg_left (w683248 x hx).1 (Nat.cast_nonneg μ : (0 : ℝ) ≤ μ)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) w975611
  obtain ⟨-, -, -, hcov⟩ := l.change (n + 1) X U V 1 hU hUV
  obtain ⟨-, -, -, -, hφ⟩ := hcov X id 1 (w557297 U)
  have w646187 : ContinuousOn Λ U.Ω := ((l.w998366 (n + 1) X U hU.1).2.2.2.2.2.2.2.2 Λ hΛ).1
  obtain ⟨-, w855606, -, -⟩ := hφ Λ w646187
  obtain ⟨g, hg, hgf⟩ := w855606 f w118556
  have hg' : g ∈ U.v832321 Λ := hg
  obtain ⟨hpc, -, -, -, -, hcont, w692779, -⟩ := l.w793227 (n + 1) X U hU.1
  have w783857 : ContinuousOn g U.Ω := hcont g hg'.1
  obtain ⟨x₀, hx₀⟩ := hUV.2.1
  rw [w412011] at hx₀
  have w005232 : U.Ω ⊆ closure V.Ω := by
    rw [w412011]; exact (w692779 hU.2.isPreconnected h hh.1 ⟨x₀, hx₀.1, hx₀.2⟩).1
  refine ⟨g, hg', hgf, fun i => ?_⟩
  obtain ⟨w525859, w481434⟩ := w937707 l U hU.1 hΛ (hξ i)
  obtain ⟨s, hs, w279360⟩ := w481434.exists_mem
  obtain ⟨t, w082701, ht, w532001⟩ := _root_.mem_nhds_iff.1 hs
  set D : ℝ := C' * (Real.exp w525859 * (Real.exp (μ * c0) * ((n + 1 : ℕ) : ℝ) ^ μ)) with hD
  have hD0 : 0 ≤ D := by positivity
  have w948282 : ∀ x ∈ V.Ω, U.p x ∈ t → ‖g x‖ ≤ Real.sqrt D * ‖U.p x - ξ i‖ ^ μ := by
    intro x hx w167635
    have w073032 : Λ x ≤ w525859 := w279360 (U.p x) (w082701 w167635) x ⟨hVU hx, rfl⟩
    have hnpos := hpos x hx i
    have w368470 := (w683248 x hx).2 i
    have hsq : ‖g x‖ ^ 2 ≤ D * (‖U.p x - ξ i‖ ^ μ) ^ 2 := by
      rw [hgf hx]
      refine (hbound x hx).trans ?_
      have h2 := mul_le_mul_of_nonneg_left w368470 (Nat.cast_nonneg μ : (0 : ℝ) ≤ μ)
      have e1 : Real.exp (Λ x + μ * w191924 ξ (U.p x)) ≤
          Real.exp w525859 * (Real.exp (μ * c0) * w142498 (U.p x - ξ i) ^ μ) := by
        calc Real.exp (Λ x + μ * w191924 ξ (U.p x))
            ≤ Real.exp (w525859 + (μ * c0 + μ * Real.log (w142498 (U.p x - ξ i)))) :=
              Real.exp_le_exp.2 (by linarith)
          _ = Real.exp w525859 * (Real.exp (μ * c0) * w142498 (U.p x - ξ i) ^ μ) := by
              rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hnpos]
      have e2 : w142498 (U.p x - ξ i) ^ μ ≤ ((n + 1 : ℕ) : ℝ) ^ μ * (‖U.p x - ξ i‖ ^ μ) ^ 2 := by
        calc w142498 (U.p x - ξ i) ^ μ ≤ (((n + 1 : ℕ) : ℝ) * ‖U.p x - ξ i‖ ^ 2) ^ μ :=
              pow_le_pow_left₀ hnpos.le (w066528 _) μ
          _ = ((n + 1 : ℕ) : ℝ) ^ μ * (‖U.p x - ξ i‖ ^ μ) ^ 2 := by ring
      calc C' * Real.exp (Λ x + μ * w191924 ξ (U.p x))
          ≤ C' * (Real.exp w525859 * (Real.exp (μ * c0) * w142498 (U.p x - ξ i) ^ μ)) :=
            mul_le_mul_of_nonneg_left e1 w975611
        _ ≤ C' * (Real.exp w525859 * (Real.exp (μ * c0) * (((n + 1 : ℕ) : ℝ) ^ μ * (‖U.p x - ξ i‖ ^ μ) ^ 2))) := by
            gcongr
        _ = D * (‖U.p x - ξ i‖ ^ μ) ^ 2 := by rw [hD]; ring
    calc ‖g x‖ = Real.sqrt (‖g x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (D * (‖U.p x - ξ i‖ ^ μ) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt D * ‖U.p x - ξ i‖ ^ μ := by
          rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have w957573 : ∀ x ∈ U.Ω, U.p x ∈ t → ‖g x‖ ≤ Real.sqrt D * ‖U.p x - ξ i‖ ^ μ := by
    intro x hxU w167635
    have w713276 : (𝓝[V.Ω] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (w005232 hxU)
    have hle : 𝓝[V.Ω] x ≤ 𝓝[U.Ω] x := nhdsWithin_mono x hVU
    have hgt : Tendsto (fun y => ‖g y‖) (𝓝[V.Ω] x) (𝓝 ‖g x‖) :=
      ((w783857 x hxU).norm).tendsto.mono_left hle
    have w575759 : Tendsto (fun y => Real.sqrt D * ‖U.p y - ξ i‖ ^ μ) (𝓝[V.Ω] x)
        (𝓝 (Real.sqrt D * ‖U.p x - ξ i‖ ^ μ)) :=
      ((((hpc x hxU).sub continuousWithinAt_const).norm.pow μ).tendsto.mono_left hle).const_mul _
    have h1 : ∀ᶠ y in 𝓝[U.Ω] x, U.p y ∈ t := (hpc x hxU).eventually (ht.eventually_mem w167635)
    have w000881 : ∀ᶠ y in 𝓝[V.Ω] x, ‖g y‖ ≤ Real.sqrt D * ‖U.p y - ξ i‖ ^ μ := by
      filter_upwards [hle h1, self_mem_nhdsWithin] with y hy hyV
      exact w948282 y hyV hy
    exact le_of_tendsto_of_tendsto hgt w575759 w000881
  refine ⟨Real.sqrt D, Filter.mem_of_superset (ht.mem_nhds w532001) fun ζ hζ x hx => ?_⟩
  obtain ⟨hxU, hxp⟩ := hx
  have w778419 : U.p x = ζ := hxp
  have := w957573 x hxU (by rw [w778419]; exact hζ)
  rwa [w778419] at this

private def w358619 {Y : Type} (s : Set Y) : (Y → ℂ) →ₗ[ℂ] (Y → ℂ) where
  toFun f := s.indicator f
  map_add' f g := by
    ext x
    by_cases hx : x ∈ s <;> simp [hx]
  map_smul' c f := by
    ext x
    by_cases hx : x ∈ s <;> simp [hx]

private lemma w836868 {N : ℕ} {ξ : v506607 N} {P : v506607 N → Prop} (h : ∀ᶠ ζ in 𝓝 ξ, P ζ) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ ζ, ‖ζ - ξ‖ < ρ → P ζ := by
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.1 h
  filter_upwards [Ioo_mem_nhdsGT hε] with ρ hρ ζ hζ
  exact hP (by rw [dist_eq_norm]; linarith [hρ.2])

private lemma w421723 {N r : ℕ} {ξ : Fin r → v506607 N} (hξ : Function.Injective ξ) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → 2 * ρ ≤ ‖ξ i - ξ j‖ := by
  refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall fun _ h => absurd hij h
  · have hpos : 0 < ‖ξ i - ξ j‖ / 2 := by
      have := norm_pos_iff.2 (sub_ne_zero.2 (hξ.ne hij))
      linarith
    filter_upwards [Ioo_mem_nhdsGT hpos] with ρ hρ _
    linarith [hρ.2]

private lemma w888588 (l : v602443) {X : Type} [TopologicalSpace X] {N r : ℕ} (U V : w166840 X N)
    (hU : U.w712291) {J : X → ℂ} (hUV : U.w575226 V J) (ξ : Fin r → v506607 N)
    (hpos : ∀ x ∈ V.Ω, ∀ i, 0 < w142498 (U.p x - ξ i)) : V.w021741 (w191924 ξ ∘ U.p) := by
  obtain ⟨w724196, -, -, -, -, -, hα, -, -⟩ := l.w998366 N X U hU.1
  obtain ⟨-, w762130, -, -⟩ := l.change N X U V J hU hUV
  have w245098 : ∀ f, U.w418478 f → V.w418478 f := hUV.2.2.2.1
  have hB : ∀ i, V.w026923 fun x => Real.log (w142498 (U.p x - ξ i)) := by
    intro i
    refine ⟨N, fun j x => U.p x j - ξ i j, fun j => w245098 _ ?_, fun x hx => ⟨hpos x hx i, rfl⟩⟩
    have h := w724196 (MvPolynomial.X j - MvPolynomial.C (ξ i j))
    have heq : (fun x => MvPolynomial.eval (U.p x) (MvPolynomial.X j - MvPolynomial.C (ξ i j))) =
        fun x => U.p x j - ξ i j := by
      funext x
      simp
    rwa [heq] at h
  have hsum : w191924 ξ ∘ U.p = ∑ i, ((fun x => Real.log (w142498 (U.p x - ξ i))) - U.α) := by
    funext x
    simp [w191924, w166840.α]
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ => Submodule.sub_mem _ (Submodule.subset_span (hB i))
    (Submodule.subset_span (w762130 _ hα))

private lemma w984434 (l : v602443) {X : Type} [TopologicalSpace X] {n r : ℕ} (U V : w166840 X (n + 1))
    (hU : U.w712291) (hUV : U.w575226 V 1) (ξ : Fin r → v506607 (n + 1)) (w833242 : Function.Injective ξ)
    (hξ : ∀ i, MvPolynomial.eval (ξ i) U.Δ ≠ 0) (hpos : ∀ x ∈ V.Ω, ∀ i, 0 < w142498 (U.p x - ξ i))
    {X' : Type} [TopologicalSpace X'] (π : X' → X) (d μ : ℕ) (L : X → ℝ) (hπ : U.v372544 π d)
    (hL : U.w021741 L) (f : X' → ℂ) (hf : f ∈ (U.pull π).v832321 (L ∘ π))
    (w307406 : ∀ i, (U.pull π).w138053 f (ξ i) μ) :
    (π ⁻¹' V.Ω).indicator f ∈ (V.pull π).v832321 ((L + (μ : ℝ) • (w191924 ξ ∘ U.p)) ∘ π) := by
  obtain ⟨-, -, -, hcov⟩ := l.change (n + 1) X U V 1 hU hUV
  obtain ⟨-, w903666, -⟩ := hcov X' π d hπ
  obtain ⟨w343041, -, -, -, -, w457771, -⟩ := l.cover (n + 1) X X' U π d hU.1 hπ
  have hVU : V.Ω ⊆ U.Ω := by
    obtain ⟨h, -, w976298, -⟩ := hUV.2.2.1
    rw [w976298]
    exact fun x hx => hx.1
  refine ⟨?_, ?_, ?_⟩
  · intro O σ hσ
    refine (w903666 f hf.1 O σ hσ).congr fun ζ hζ => ?_
    exact Set.indicator_of_mem (show σ ζ ∈ π ⁻¹' V.Ω from (hσ.2.2 ζ hζ).1) f
  · intro x hx
    exact Set.indicator_of_notMem hx _
  have hneg : (U.pull π).w021741 (-(L ∘ π)) := Submodule.neg_mem _ (w457771 L hL)
  obtain ⟨C₁, hC₁⟩ := hf.2.2
  have w752278 : ∀ i, ∃ c C : ℝ, ∀ᶠ ζ in 𝓝 (ξ i), ∀ x ∈ (U.pull π).v288850 ζ,
      -L (π x) ≤ c ∧ ‖f x‖ ≤ C * ‖ζ - ξ i‖ ^ μ := by
    intro i
    obtain ⟨c, hc⟩ := w937707 l (U.pull π) w343041 hneg (hξ i)
    obtain ⟨C, hC⟩ := w307406 i
    exact ⟨c, C, (hc.and hC).mono fun ζ h x hx => ⟨h.1 x hx, h.2 x hx⟩⟩
  choose c C w772902 using w752278
  obtain ⟨ρ, ⟨hsep, hball⟩, hρ⟩ := (((w421723 w833242).and
    (Filter.eventually_all.2 fun i => w836868 (w772902 i))).and self_mem_nhdsWithin).exists
  obtain ⟨w364621, w351557, hW⟩ := w402171 ξ (show (0 : ℝ) < ρ from hρ)
  have w769962 : 0 < w364621 ^ μ := pow_pos w351557 μ
  have w220495 : ∀ i, 0 ≤ C i ^ 2 / w364621 ^ μ * Real.exp (c i) := fun i => by positivity
  have w671926 : 0 ≤ max C₁ 0 / w364621 ^ μ := by positivity
  refine ⟨max C₁ 0 / w364621 ^ μ + ∑ i, C i ^ 2 / w364621 ^ μ * Real.exp (c i), fun x hx => ?_⟩
  have hx' : π x ∈ V.Ω := hx
  rw [Set.indicator_of_mem (show x ∈ π ⁻¹' V.Ω from hx')]
  have w573381 := hpos (π x) hx'
  have hxU : π x ∈ U.Ω := hVU hx'
  have w354342 : Real.exp (((L + (μ : ℝ) • (w191924 ξ ∘ U.p)) ∘ π) x) =
      Real.exp (L (π x)) * Real.exp (w191924 ξ (U.p (π x))) ^ μ := by
    simp only [Function.comp, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Real.exp_add, Real.exp_nat_mul]
  rw [w354342]
  have hE : 0 ≤ Real.exp (L (π x)) * Real.exp (w191924 ξ (U.p (π x))) ^ μ := by positivity
  by_cases w965006 : ∀ j, ρ ≤ ‖U.p (π x) - ξ j‖
  · have h1 := (hW (U.p (π x)) w573381).1 w965006
    have h2 : w364621 ^ μ ≤ Real.exp (w191924 ξ (U.p (π x))) ^ μ := pow_le_pow_left₀ w351557.le h1 μ
    have h3 : ‖f x‖ ^ 2 ≤ C₁ * Real.exp (L (π x)) := hC₁ x hxU
    calc ‖f x‖ ^ 2 ≤ max C₁ 0 * Real.exp (L (π x)) :=
          h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      _ = max C₁ 0 / w364621 ^ μ * (w364621 ^ μ * Real.exp (L (π x))) := by field_simp
      _ ≤ max C₁ 0 / w364621 ^ μ * (Real.exp (L (π x)) * Real.exp (w191924 ξ (U.p (π x))) ^ μ) := by
          rw [mul_comm (w364621 ^ μ)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le) w671926
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => w220495 i)) hE
  · push Not at w965006
    obtain ⟨i, hi⟩ := w965006
    have w258893 : ∀ j, j ≠ i → ρ ≤ ‖U.p (π x) - ξ j‖ := by
      intro j hj
      have hs := hsep i j (Ne.symm hj)
      have w631905 : ‖ξ i - ξ j‖ ≤ ‖U.p (π x) - ξ j‖ + ‖U.p (π x) - ξ i‖ := by
        calc ‖ξ i - ξ j‖ = ‖(U.p (π x) - ξ j) - (U.p (π x) - ξ i)‖ := by congr 1; abel
          _ ≤ _ := norm_sub_le _ _
      linarith
    have h1 := (hW (U.p (π x)) w573381).2 i hi w258893
    obtain ⟨w467514, hfi⟩ := hball i (U.p (π x)) hi x ⟨hxU, rfl⟩
    have ht : (‖U.p (π x) - ξ i‖ ^ 2) ^ μ ≤ Real.exp (w191924 ξ (U.p (π x))) ^ μ / w364621 ^ μ := by
      rw [← div_pow]
      refine pow_le_pow_left₀ (sq_nonneg _) ?_ μ
      rw [le_div_iff₀ w351557, mul_comm]
      exact h1
    have w313712 : 1 ≤ Real.exp (c i) * Real.exp (L (π x)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    calc ‖f x‖ ^ 2 ≤ (C i * ‖U.p (π x) - ξ i‖ ^ μ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hfi 2
      _ = C i ^ 2 * (‖U.p (π x) - ξ i‖ ^ 2) ^ μ := by ring
      _ ≤ C i ^ 2 * (Real.exp (w191924 ξ (U.p (π x))) ^ μ / w364621 ^ μ) := by gcongr
      _ = C i ^ 2 / w364621 ^ μ * 1 * Real.exp (w191924 ξ (U.p (π x))) ^ μ := by ring
      _ ≤ C i ^ 2 / w364621 ^ μ * (Real.exp (c i) * Real.exp (L (π x))) *
          Real.exp (w191924 ξ (U.p (π x))) ^ μ := by gcongr
      _ = C i ^ 2 / w364621 ^ μ * Real.exp (c i) *
          (Real.exp (L (π x)) * Real.exp (w191924 ξ (U.p (π x))) ^ μ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((Finset.single_le_sum (fun j _ => w220495 j)
          (Finset.mem_univ i)).trans (le_add_of_nonneg_left w671926)) hE

private lemma w803047 (l : v602443) {X : Type} [TopologicalSpace X] {n r : ℕ} (U V : w166840 X (n + 1))
    (hU : U.w712291) (hUV : U.w575226 V 1) (ξ : Fin r → v506607 (n + 1)) (w833242 : Function.Injective ξ)
    (hξ : ∀ i, MvPolynomial.eval (ξ i) U.Δ ≠ 0) (hpos : ∀ x ∈ V.Ω, ∀ i, 0 < w142498 (U.p x - ξ i))
    (X' : Type) [TopologicalSpace X'] (π : X' → X) (d μ : ℕ) (L : X → ℝ) (hπ : U.v372544 π d)
    (hL : U.w021741 L) :
    dim ((U.pull π).v832321 (L ∘ π)) ≤ dim ((V.pull π).v832321 ((L + (μ : ℝ) • (w191924 ξ ∘ U.p)) ∘ π)) +
      r * (d * U.v957260 * (μ + n).choose (n + 1)) := by
  classical
  obtain ⟨w569618, -, w121407, hcov⟩ := l.change (n + 1) X U V 1 hU hUV
  obtain ⟨w636878, -, -, -, hφ⟩ := hcov X' π d hπ
  obtain ⟨w343041, w335253, -, -, -, w457771, -⟩ := l.cover (n + 1) X X' U π d hU.1 hπ
  obtain ⟨w638970, -, -, -, -, w564554, -⟩ := l.cover (n + 1) X X' V π d w569618.1 w636878
  have w640410 : ContinuousOn L U.Ω := ((l.w998366 (n + 1) X U hU.1).2.2.2.2.2.2.2.2 L hL).1
  have w404400 : ContinuousOn (L ∘ π) (π ⁻¹' U.Ω) := w640410.comp hπ.1.continuousOn fun x hx => hx
  obtain ⟨-, w855606, -, hdim⟩ := hφ (L ∘ π) w404400
  let A := Submodule.span ℂ ((U.pull π).v832321 (L ∘ π))
  have w459112 : (A : Set (X' → ℂ)) = (U.pull π).v832321 (L ∘ π) := (l.mass (n + 1) X' (U.pull π) w343041).2.2.1 (L ∘ π)
  have : FiniteDimensional ℂ A := ((l.w329465 (n + 1) X' (U.pull π) w343041).2 (L ∘ π) (w457771 L hL)).2.1
  have w207513 : ∀ f, f ∈ A ↔ f ∈ (U.pull π).v832321 (L ∘ π) := fun f => by rw [← w459112]; rfl
  let R : A →ₗ[ℂ] (X' → ℂ) := w358619 (π ⁻¹' V.Ω) ∘ₗ A.subtype
  have hrange : Submodule.span ℂ ((V.pull π).v832321 (L ∘ π)) ≤ LinearMap.range R := by
    rw [Submodule.span_le]
    intro f' hf'
    obtain ⟨g, hg, hgf⟩ := w855606 f' hf'
    refine ⟨⟨g, (w207513 g).2 hg⟩, ?_⟩
    funext x
    show (π ⁻¹' V.Ω).indicator g x = f' x
    by_cases hx : x ∈ π ⁻¹' V.Ω
    · rw [Set.indicator_of_mem hx]
      exact hgf hx
    · rw [Set.indicator_of_notMem hx]
      exact (hf'.2.1 x hx).symm
  have hinj : Function.Injective R := by
    have h1 := LinearMap.finrank_range_add_finrank_ker R
    have h2 := Submodule.finrank_mono hrange
    have hd : Module.finrank ℂ (Submodule.span ℂ ((V.pull π).v832321 (L ∘ π))) = Module.finrank ℂ A := hdim
    have h3 : Module.finrank ℂ (LinearMap.ker R) = 0 := by omega
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.finrank_eq_zero.1 h3
  have w938110 : ∀ f ∈ A, (U.pull π).w750543 f := fun f hf => ((w207513 f).1 hf).1
  have w560890 := fun i => l.w515110 (n + 1) μ X' (U.pull π) A (ξ i) w343041 (hξ i) w938110
  choose w526082 hlj using w560890
  let Φ := LinearMap.pi w526082
  let W := Submodule.span ℂ ((V.pull π).v832321 ((L + (μ : ℝ) • (w191924 ξ ∘ U.p)) ∘ π))
  have hχ := w888588 l U V hU hUV ξ hpos
  have : FiniteDimensional ℂ W := ((l.w329465 (n + 1) X' (V.pull π) w638970).2 _
    (w564554 _ (Submodule.add_mem _ (w121407 L hL) (Submodule.smul_mem _ _ hχ)))).2.1
  let T := R ∘ₗ (LinearMap.ker Φ).subtype
  have hT : Function.Injective T := hinj.comp Subtype.val_injective
  have w602375 : LinearMap.range T ≤ W := by
    rintro _ ⟨k, rfl⟩
    refine Submodule.subset_span (w984434 l U V hU hUV ξ w833242 hξ hpos π d μ L hπ hL _
      ((w207513 _).1 k.1.2) fun i => hlj i k.1 ?_)
    have := congrFun (LinearMap.mem_ker.1 k.2) i
    simpa [Φ] using this
  have hK : Module.finrank ℂ (LinearMap.ker Φ) ≤ Module.finrank ℂ W := by
    rw [← LinearMap.finrank_range_of_inj hT]
    exact Submodule.finrank_mono w602375
  have hrk := LinearMap.finrank_range_add_finrank_ker Φ
  have hR : Module.finrank ℂ (LinearMap.range Φ) ≤
      r * ((U.pull π).v957260 * (μ + (n + 1) - 1).choose (n + 1)) := by
    refine (Submodule.finrank_le _).trans ?_
    simp [Module.finrank_pi_fintype, Module.finrank_fintype_fun_eq_card]
  have hN : (U.pull π).v957260 * (μ + (n + 1) - 1).choose (n + 1) = d * U.v957260 * (μ + n).choose (n + 1) := by
    rw [w335253, show μ + (n + 1) - 1 = μ + n by omega]
  have hR' : Module.finrank ℂ (LinearMap.range Φ) ≤ r * (d * U.v957260 * (μ + n).choose (n + 1)) :=
    hR.trans_eq (by rw [hN])
  show Module.finrank ℂ A ≤ Module.finrank ℂ W + _
  omega

theorem w254974 : w263455 := by
  intro l n r X _ U ξ hU w833242 hξ
  obtain ⟨V, hUV, hp, hpos⟩ := w018588 l U hU ξ
  have hV : V.w169128 := hUV.1
  refine ⟨V, w191924 ξ ∘ U.p, hUV, hp, ?_, ?_, ?_⟩
  · rw [← hp]
    exact w283877 l V hV ξ (by simpa [hp] using hpos)
  · intro Λ μ hΛ f hf
    exact v883496 l U V hU hUV ξ hξ hpos Λ μ hΛ f hf
  · intro X' _ π d μ L hπ hL
    exact w803047 l U V hU hUV ξ w833242 hξ hpos X' π d μ L hπ hL

end w439130.w705092.v262492
