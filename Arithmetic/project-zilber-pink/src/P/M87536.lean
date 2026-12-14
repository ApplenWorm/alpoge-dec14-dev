import P.M55298

set_option autoImplicit false
noncomputable section
namespace w581521.w240050.w716763
open Filter Topology Metric Nat
section
variable {α κ ι L : Type} [Fintype κ] [AddCommGroup L] [Module ℂ L]
theorem v639631 {ν : List α → ℂ} {l l' : List α} (e : l.Perm l')
    (h : ∀ u a b w, u.length + w.length + 2 = l.length → ν (u ++ a :: b :: w) = ν (u ++ b :: a :: w)) : ν l = ν l' := by
  induction e generalizing ν with
  | nil => rfl
  | cons x _ ih => exact ih (ν := fun l => ν (x :: l)) fun u a b w c => h (x :: u) a b w (by simp only [List.length_cons]; omega)
  | swap a b l => exact h [] _ _ _ (by simp)
  | trans e _ i j => exact (i h).trans (j (e.length_eq ▸ h))
def w731930 (m : κ → ι → ℂ) : List ι → (List κ → ℂ) → ℂ
  | [], a => a []
  | i :: w, a => ∑ l, m l i * w731930 m w fun u => a (l :: u)
theorem w301140 {m : κ → ι → ℂ} {M R : ℝ} (hm : ∀ i, ∑ l, ‖m l i‖ ≤ M) (M0 : 0 ≤ M) (w669257 : 0 ≤ R) (w : List ι) {a : List κ → ℂ}
    (h : ∀ u, u.length = w.length → ‖a u‖ ≤ R) : ‖w731930 m w a‖ ≤ M ^ w.length * R := by
  induction w generalizing a with
  | nil => simpa [w731930] using h [] rfl
  | cons i w ih =>
    refine (norm_sum_le_of_le _ fun l _ => norm_mul_le_of_le le_rfl (ih fun u e => h (l :: u) (congrArg succ e))).trans ?_
    rw [← Finset.sum_mul, List.length_cons, _root_.pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_right (hm i) (by positivity)
theorem w002223 {𝓕 : Filter α} {m : α → κ → ι → ℂ} {m₀} (hm : ∀ l i, Tendsto (m · l i) 𝓕 (𝓝 (m₀ l i))) (w : List ι)
    {a : α → List κ → ℂ} {a₀} (h : ∀ u, Tendsto (a · u) 𝓕 (𝓝 (a₀ u))) :
    Tendsto (fun s => w731930 (m s) w (a s)) 𝓕 (𝓝 (w731930 m₀ w a₀)) := by
  induction w generalizing a a₀ with
  | nil => exact h []
  | cons i w ih => exact tendsto_finset_sum _ fun l _ => (hm l i).mul (ih fun u => h (l :: u))
def w805183 (ν : List L → ℂ) : Prop := ∀ u w, IsLinearMap ℂ fun x => ν (u ++ x :: w)
theorem w284523 {m : κ → ι → ℂ} {a : κ → L} {β : ι → L} (e : ∀ i, β i = ∑ l, m l i • a l) (w : List ι) {ν : List L → ℂ}
    (h : w805183 ν) : ν (w.map β) = w731930 m w fun u => ν (u.map a) := by
  induction w generalizing ν with
  | nil => rfl
  | cons i w ih =>
    refine (congrArg ((h [] (w.map β)).mk' _) (e i)).trans ((map_sum _ _ _).trans (Finset.sum_congr rfl fun l _ => ?_))
    rw [map_smul, smul_eq_mul]
    exact congrArg _ (ih (ν := fun u => ν (a l :: u)) fun u => h (a l :: u))
structure w523590 (w059037 : L → L → L) (I : Set L) (e : L) (k : ℂ) (ν : List L → ℂ) : Prop where
  lin : w805183 ν
  w169351 : ∀ u a b w, ν (u ++ a :: b :: w) - ν (u ++ b :: a :: w) = -ν (u ++ w059037 a b :: w)
  iso : ∀ x ∈ I, ∀ w, ν (x :: w) = 0
  w012213 : ∀ w, ν (w ++ [e]) = k * ν w
variable {w059037 : L → L → L} {I : Set L} {e : L} {k : ℂ} {ν ν' : List L → ℂ} {β : ι → L}
theorem w523590.ext (h : w523590 w059037 I e k ν) (h' : w523590 w059037 I e k ν') (sp : ∀ x, x ∈ Submodule.span ℂ (insert e (I ∪ Set.range β)))
    (z : ∀ w : List ι, ν (w.map β) = ν' (w.map β)) (w : List L) : ν w = ν' w := by
  induction n : w.length generalizing w with
  | zero => exact List.length_eq_zero_iff.1 n ▸ z []
  | succ m ih =>
    have pm : ∀ {l l' : List L}, l.Perm l' → l.length = m + 1 → ν l' = ν' l' → ν l = ν' l := fun e c d => sub_eq_zero.1
      ((v639631 (ν := fun l => ν l - ν' l) e fun u a b w c' => by
        linear_combination h.w169351 u a b w - h'.w169351 u a b w - ih (u ++ w059037 a b :: w) (by simp; omega)).trans (sub_eq_zero.2 d))
    suffices ∀ w (u : List ι), u.length + w.length = m + 1 → ν (u.map β ++ w) = ν' (u.map β ++ w) from
      this w [] ((zero_add _).trans n)
    intro w
    induction w with
    | nil => exact fun u _ => by simpa using z u
    | cons x w j =>
      intro u c
      rw [List.length_cons] at c
      refine LinearMap.eqOn_span (f := (h.lin _ w).mk' _) (g := (h'.lin _ w).mk' _) ?_ (sp x)
      rintro x (rfl | m | ⟨i, rfl⟩)
      · exact pm (List.perm_middle.trans (List.perm_append_singleton _ _).symm) (by simpa) (by
          rw [h.w012213, h'.w012213, ih _ (by simp; omega)])
      · exact pm List.perm_middle (by simpa) ((h.iso x m _).trans (h'.iso x m _).symm)
      · simpa using j (u ++ [i]) (by simp; omega)
theorem w523590.sym (h : w523590 w059037 I e k ν) (z : ∀ i j, w059037 (β i) (β j) = 0) {l l' : List ι} (p : l.Perm l') :
    ν (l.map β) = ν (l'.map β) := v639631 (ν := fun l => ν (l.map β)) p fun u a b w _ => by
  simp only [List.map_append, List.map_cons]
  rw [← sub_eq_zero, h.w169351, z, (h.lin _ _).map_zero, neg_zero]
end

section
variable {E E' ι ι' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {V : ι → E → E} {p : E} {F G : E → ℂ} (v : ∀ x, AnalyticAt ℂ (V x) p)
include v
theorem w144803 (a : AnalyticAt ℂ F p) (b : AnalyticAt ℂ G p) (w : List ι) : w636601 V w (F + G) =ᶠ[𝓝 p] w636601 V w F + w636601 V w G := by
  induction w with
  | nil => rfl
  | cons _ w ih => exact (w036388 ih).trans (w493598 (w338298 v a w) (w338298 v b w))
omit v in
theorem w545099 (c : ℂ) (w : List ι) : w636601 V w (c • F) = c • w636601 V w F := by
  induction w with
  | nil => rfl
  | cons x w ih => exact (congrArg (w269440 V x) ih).trans (funext fun q => by rw [w269440, fderiv_const_smul_field]; rfl)
theorem pull {W : ι' → E' → E'} {β : ι' → ι} {Φ : E' → E} {q : E'} (e : Φ q = p) (A : E' →L[ℂ] E) (d : ∀ q, HasFDerivAt Φ A q)
    (h : ∀ i q, A (W i q) = V (β i) (Φ q)) (a : AnalyticAt ℂ F p) (w : List ι') :
    w636601 W w (F ∘ Φ) =ᶠ[𝓝 q] w636601 V (w.map β) F ∘ Φ := by
  subst e
  induction w with
  | nil => rfl
  | cons i w ih =>
    refine (w036388 ih).trans (((d q).continuousAt.eventually (w338298 v a (w.map β)).eventually_analyticAt).mono fun x b => ?_)
    rw [w269440, (b.differentiableAt.hasFDerivAt.comp x (d x)).fderiv, ContinuousLinearMap.comp_apply, h]; rfl
end

variable {N n : ℕ} {c : List (Fin N) → ℂ} {C : ℝ}
def v454453 (I : Fin n → Fin N) : ContinuousMultilinearMap ℂ (fun _ : Fin n => Fin N → ℂ) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compContinuousLinearMap fun i => .proj (I i)
def w488423 (c : List (Fin N) → ℂ) : FormalMultilinearSeries ℂ (Fin N → ℂ) ℂ := fun n => ∑ I, (c (List.ofFn I) / n !) • v454453 I
abbrev v325187 : Fin N → (Fin N → ℂ) → Fin N → ℂ := fun i _ => Pi.single i 1
def w488775 (C : ℝ) (c : List (Fin N) → ℂ) : Prop := ∀ w, ‖c w‖ ≤ C ^ (w.length + 1) * w.length !
theorem w535030 (h : w488775 C c) (n : ℕ) : ‖w488423 c n‖ ≤ N ^ n * C ^ (n + 1) := by
  refine (norm_sum_le_of_le _ (n := fun _ => C ^ (n + 1)) fun I _ => (norm_smul_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun m => ?_)).trans
      ?_)).trans_eq (by simp)
  · rw [one_mul]
    exact (norm_prod _ fun i => m i (I i)).trans_le
      (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => norm_le_pi_norm (m i) (I i))
  · rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
    simpa only [List.length_ofFn] using h (List.ofFn I)
theorem w028222 (J : Fin n → Fin N) : (w488423 c n fun i => Pi.single (J i) 1) = c (List.ofFn J) / n ! := by
  rw [w488423, ContinuousMultilinearMap.sum_apply, Finset.sum_eq_single J (fun I _ e => ?_) (by simp)]
  · simp [v454453]
  · obtain ⟨i, e⟩ := Function.ne_iff.1 e
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) (Pi.single_eq_of_ne e _))
theorem w993896 {ψ : (Fin N → ℂ) → ℂ} (J : Fin n → Fin N) {q} (a : AnalyticAt ℂ ψ q) :
    w636601 v325187 (List.ofFn J) ψ q = iteratedFDeriv ℂ n ψ q fun i => Pi.single (J i) 1 := by
  induction n generalizing q with
  | zero => simp [w636601]
  | succ n ih =>
    rw [List.ofFn_succ, iteratedFDeriv_succ_apply_left, ← fderiv_continuousMultilinear_apply_const_apply
      (AnalyticOnNhd.iteratedFDeriv (s := {q}) (fun _ e => e ▸ a) n q rfl).differentiableAt]
    exact (w036388 (a.eventually_analyticAt.mono fun x b => ih (fun i => J i.succ) b)).eq_of_nhds
theorem w426043 (C0 : 0 ≤ C) (v : Fin N → ℂ) : ∃ r > 0, ∃ S : (List (Fin N) → ℂ) → (Fin N → ℂ) → ℂ, (∀ c, w488775 C c →
    AnalyticOnNhd ℂ (S c) (ball v r) ∧ ((∀ l l', l.Perm l' → c l = c l') → ∀ w, w636601 v325187 w (S c) v = c w)) ∧
    ∀ (α : Type) (𝓕 : Filter α) (c : α → List (Fin N) → ℂ) c₀, (∀ᶠ s in 𝓕, w488775 C (c s)) → w488775 C c₀ →
      (∀ w, Tendsto (c · w) 𝓕 (𝓝 (c₀ w))) → TendstoUniformlyOn (fun s => S (c s)) (S c₀) 𝓕 (ball v r) := by
  obtain ⟨r, w575353, hr⟩ : ∃ r : NNReal, 0 < (r : ℝ) ∧ N * C * r ≤ 1 / 2 := ⟨⟨1 / (2 * (N * C + 1)), by positivity⟩,
    show (0 : ℝ) < 1 / _ by positivity, show _ * (1 / _) ≤ _ by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]; linarith⟩
  have b : ∀ c : List (Fin N) → ℂ, w488775 C c → ∀ n, ‖w488423 c n‖ * r ^ n ≤ C * (1 / 2) ^ n := fun c h n =>
    (mul_le_mul_of_nonneg_right (w535030 h n) (by positivity)).trans ((by ring : _ = C * (N * C * r) ^ n).trans_le (by gcongr))
  have s : ∀ c : List (Fin N) → ℂ, w488775 C c → HasFPowerSeriesOnBall (fun z => (w488423 c).sum (z - v)) (w488423 c) v r := fun c h => by
    have := (w488423 c).le_radius_of_bound C fun n => (b c h n).trans (mul_le_of_le_one_right C0 (pow_le_one₀ (by norm_num) (by norm_num)))
    have p : (0 : ENNReal) < r := ENNReal.coe_pos.2 w575353
    simpa only [zero_add] using (((w488423 c).hasFPowerSeriesOnBall (p.trans_le this)).mono p this).comp_sub v
  refine ⟨r, w575353, _, fun c h => ⟨by simpa only [Metric.eball_coe] using (s c h).analyticOnNhd, fun y w => ?_⟩,
    fun α 𝓕 c c₀ h h₀ l => Metric.tendstoUniformlyOn_iff.2 fun ε ε0 => ?_⟩
  · rw [← List.ofFn_get w, w993896 _ (s c h).analyticAt, (s c h).iteratedFDeriv_eq_sum_of_completeSpace,
      Finset.sum_congr rfl fun (σ : Equiv.Perm _) _ => (w028222 fun i => w.get (σ i)).trans
        (congrArg (· / _) (y _ _ (σ.ofFn_comp_perm w.get))),
      Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ (cast_ne_zero.2 (factorial_ne_zero _))]
  have g := summable_geometric_two.mul_left (C + C)
  have d := h.mono fun a h n => show ‖‖w488423 c₀ n - w488423 (c a) n‖ * r ^ n‖ ≤ (C + C) * (1 / 2) ^ n by
    rw [Real.norm_of_nonneg (by positivity), add_mul]
    exact (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)).trans
      ((add_mul _ _ _).trans_le (add_le_add (b _ h₀ n) (b _ h n)))
  have t := tendsto_tsum_of_dominated_convergence g (fun n => ((show Tendsto (fun a => w488423 (c a) n) 𝓕 (𝓝 (w488423 c₀ n)) from
    tendsto_finset_sum _ fun I _ => ((l (List.ofFn I)).div_const _).smul_const (v454453 I)).const_sub
      (w488423 c₀ n)).norm.mul_const ((r : ℝ) ^ n)) d
  simp only [sub_self, norm_zero, zero_mul, tsum_zero] at t
  filter_upwards [h, d, t.eventually_lt_const ε0] with a h d t z m
  have m' : z ∈ Metric.eball v r := by rwa [Metric.eball_coe]
  refine (dist_eq_norm _ _).trans_lt (((((s _ h₀).hasSum_sub m').sub ((s _ h).hasSum_sub m')).norm_le_of_bounded
    (g.of_norm_bounded d).hasSum fun n => ((w488423 c₀ n - w488423 (c a) n).le_opNorm _).trans ?_).trans_lt t)
  rw [Fin.prod_const]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_iff_norm.1 m).le n) (norm_nonneg _)

end w581521.w240050.w716763
