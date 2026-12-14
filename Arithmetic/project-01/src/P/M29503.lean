import P.M61239

noncomputable section
open Filter Topology Complex
open scoped ContDiff
open w341306 w341306.w776185

namespace w675311.w776185.w655658
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : w451715 n V} {Z : w990568 n} {K : v827334 G Z}
  {X Y : K.S →L[ℂ] K.S} {a b : Z.M → V →L[ℂ] V}

theorem w966246 (h : ∃ X, K.w140551 X a) : K.w140551 (K.v847465 a) a := by
  rw [v827334.v847465, dif_pos h]
  exact h.choose_spec
theorem v584265 (h : K.w140551 X a) (h' : K.w140551 Y a) : X = Y :=
  ContinuousLinearMap.ext fun s => K.inj (funext fun x => (h s x).trans (h' s x).symm)
theorem add (h : K.w140551 X a) (h' : K.w140551 Y b) : K.w140551 (X + Y) (a + b) := fun s x => by simp [h s x, h' s x]
theorem v121055 (h : K.w140551 X a) (h' : K.w140551 Y b) : K.w140551 (X - Y) (a - b) := fun s x => by simp [h s x, h' s x]
theorem smul (c : ℂ) (h : K.w140551 X a) : K.w140551 (c • X) (c • a) := fun s x => by simp [h s x]
theorem mul (h : K.w140551 X a) (h' : K.w140551 Y b) : K.w140551 (X * Y) (a * b) := fun s x =>
  (h (Y s) x).trans (congrArg (a x) (h' s x))
theorem w220534 (c : ℂ) : K.w140551 (algebraMap ℂ _ c) (c • 1) := fun s x => by simp [Algebra.algebraMap_eq_smul_one]
theorem w468006 (f : Polynomial ℂ) (h : K.w140551 X a) : K.w140551 (Polynomial.aeval X f) fun x => Polynomial.aeval (a x) f := by
  induction f using Polynomial.induction_on with
  | C c => exact fun s x => by simp [Algebra.algebraMap_eq_smul_one]
  | add p q u v => simp only [map_add]; exact add u v
  | monomial k c u => simp only [pow_succ, ← mul_assoc, map_mul _ _ Polynomial.X, Polynomial.aeval_X]; exact mul u h
theorem w006535 (h : K.w140551 X a) : K.w140551 (v458770 n X) fun x => v458770 n (a x) := by
  simpa only [map_sum, map_smul, v458770, v780494] using w468006 (∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k • Lagrange.basis (Finset.range (n + 1)) (v272779 n) k) h

theorem mk (h : ∀ s, w789560 (G.rep fun x => a x (K.ι s x))) {ε : ℝ} (k : ∀ s s', (K.ι s' = fun x => a x (K.ι s x)) → ‖s'‖ ≤ ε * ‖s‖) : ∃ X, K.w140551 X a := by
  choose f e using fun s => (K.range _).2 (h s)
  exact ⟨LinearMap.mkContinuous ⟨⟨f, fun s t => K.inj (funext fun x => by simp [e])⟩, fun c s => K.inj (funext fun x => by simp [e])⟩ ε fun s => k s _ (e s),
    fun s => congrFun (e s)⟩

theorem w115587 {M ι : Type} [TopologicalSpace M] [CompactSpace M] {f g : ι → M → ℝ} (w586492 : ∀ u x, 0 ≤ g u x)
    (h : ∀ x₀, ∃ ε, ∀ᶠ x in 𝓝 x₀, ∀ u, f u x ≤ ε * g u x) : ∃ ε ≥ (0 : ℝ), ∀ u x, f u x ≤ ε * g u x := by
  choose ε h using h
  obtain ⟨t, e⟩ := finite_cover_nhds h
  refine ⟨∑ x ∈ t, |ε x|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun u x => ?_⟩
  obtain ⟨y, m, k⟩ := Set.mem_iUnion₂.1 (e.ge (Set.mem_univ x))
  exact (k u).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Finset.single_le_sum (f := fun x => |ε x|) (fun _ _ => abs_nonneg _) m)) (w586492 u x))

theorem ev {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {R : w289150 n Z.M → E n → F} (R' : w289150 n Z.M → E n → F) (hs : ∀ x : Z.M, w091285 (chartAt (E n) x))
    (h : ∀ c, w091285 c → ∀ y ∈ c.target, ContDiffAt ℝ ∞ (R' c) y ∧ R c y = R' c y) (x : Z.M) : ∃ c, w091285 c ∧ x ∈ c.source ∧ ContDiffAt ℝ ∞ (R c) (c x) :=
  ⟨_, hs x, mem_chart_source _ x, (h _ (hs x) _ (mem_chart_target _ x)).1.congr_of_eventuallyEq
    (mem_of_superset (chart_target_mem_nhds _ x) fun y m => (h _ (hs x) y m).2)⟩

theorem v987712 {A : E n → V →L[ℂ] V} {f : E n → V} {y : E n} (h : ContDiffAt ℝ ∞ A y) (k : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (fun y => A y (f y)) y :=
  ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := V) (F := V)).contDiff.restrict_scalars ℝ).contDiffAt.comp y (h.prodMk k)
theorem w040872 {A B : E n → V →L[ℂ] V} {y : E n} (h : ContDiffAt ℝ ∞ A y) (k : ContDiffAt ℝ ∞ B y) : ContDiffAt ℝ ∞ (fun y => A y * B y) y := h.mul k
theorem w492924 (c : w289150 n Z.M) (y : E n) : G.w745287 (a + b) c y = G.w745287 a c y + G.w745287 b c y := by simp only [w451715.w745287, Pi.add_apply, mul_add, add_mul]
theorem w960845 (r : ℂ) (c : w289150 n Z.M) (y : E n) : G.w745287 (r • a) c y = r • G.w745287 a c y := by simp only [w451715.w745287, Pi.smul_apply, mul_smul_comm, smul_mul_assoc]

theorem v253188 (w : ∀ j, w654877 G.N (G.a j) 1 ∧ w654877 G.N (G.b j) (-1)) {f g : E n → V} {y : E n} (h : DifferentiableAt ℝ f y) (e : g =ᶠ[𝓝 y] fun z => G.N (f z)) :
    G.N (G.w544493 f y) - G.w544493 g y = G.w323049 f y - G.w317159 f y := by
  have d : ∀ v, fderiv ℝ g y v = G.N (fderiv ℝ f y v) := fun v =>
    DFunLike.congr_fun (e.fderiv_eq.trans ((G.N.restrictScalars ℝ).hasFDerivAt.comp y h.hasFDerivAt).fderiv) v
  have z : ∀ j, w044465 j g y = G.N (w044465 j f y) ∧ v024928 j g y = G.N (v024928 j f y) := fun j => by simp [w044465, v024928, d]
  have u : ∀ j v, G.N (G.a j v) = G.a j v + G.a j (G.N v) ∧ G.N (G.b j v) = -G.b j v + G.b j (G.N v) := fun j v =>
    ⟨eq_add_of_sub_eq ((DFunLike.congr_fun (w j).1 v).trans (one_smul _ _)), eq_add_of_sub_eq ((DFunLike.congr_fun (w j).2 v).trans (neg_one_smul ℂ (G.b j v)))⟩
  simp only [w451715.w544493, w451715.w323049, w451715.w317159, map_add, map_sum, z, u, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  abel

theorem w755921 (c : w289150 n Z.M) (s : K.S) (y : E n) {p q : V} (h : G.rep (K.ι (K.d s)) c y = p + q)
    (k : G.rep (K.ι (K.P.N (K.d s))) c y - G.rep (K.ι (K.d (K.P.N s))) c y = p - q) : G.rep (K.ι (K.P.w199037 s)) c y = q ∧ G.rep (K.ι (K.P.v809484 s)) c y = p := by
  have e1 : K.P.w199037 s = (1 / 2 : ℂ) • (K.d s - (K.P.N (K.d s) - K.d (K.P.N s))) := rfl
  have e2 : K.P.v809484 s = (1 / 2 : ℂ) • (K.d s + (K.P.N (K.d s) - K.d (K.P.N s))) := rfl
  simp only [e1, e2, w451715.rep, map_smul, map_sub, map_add, Pi.smul_apply, Pi.sub_apply, Pi.add_apply] at h k ⊢
  rw [h, k]
  constructor <;> module

end w675311.w776185.w655658
