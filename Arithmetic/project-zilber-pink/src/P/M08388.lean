import P.M44982

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.w386578
open MvPolynomial Matrix W W.w438850 w632733.A Filter Topology

variable {A κ : Type} [Fintype κ] {Y : Set A} {z : A → κ → ℂ} {σ τ : Type} {d : ℕ}
def v424999 (a : σ × κ → ℂ) (x : κ → ℂ) (o : σ) : ℂ := ∑ i, a (o, i) * x i
def L (a : σ × κ → ℂ) (o : σ) : MvPolynomial κ ℂ := ∑ i, C (a (o, i)) * X i
theorem w999481 (a : σ × κ → ℂ) (o : σ) : (L a o).IsHomogeneous 1 := by
  exact IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X _ _).C_mul _
theorem w547439 (a : σ × κ → ℂ) (x : κ → ℂ) (o : σ) : eval x (L a o) = v424999 a x o := by
  simp [L, v424999]
theorem w115095 (a : σ × κ → ℂ) (x : κ → ℂ) (F : MvPolynomial σ ℂ) : eval x (aeval (L a) F) = eval (v424999 a x) F := by
  simp only [w750584, w547439]
theorem w516044 (a : σ × κ → ℂ) {F : MvPolynomial σ ℂ} (h : F.IsHomogeneous d) : (aeval (L a) F).IsHomogeneous d := by
  exact w941637.v004018 (w := 1) (w' := 1) (w999481 a) h
theorem w916054 {F : MvPolynomial σ ℂ} (h : F.IsHomogeneous d) (x : κ → ℂ) : w727035 d fun a => eval (v424999 a x) F := by
  refine ⟨aeval (fun o => ∑ i, C (x i) * X (o, i)) F, IsHomogeneous.totalDegree_le (w941637.v004018 (w := 1) (w' := 1)
    (fun o => IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X _ _).C_mul _) h), fun a => ?_⟩
  rw [w750584]
  exact congrArg (eval · F) (funext fun o => by simp [v424999, mul_comm])
theorem w615984 {F : MvPolynomial σ ℂ} (h : F.IsHomogeneous d) (t : ℂ) (x : σ → ℂ) : eval (t • x) F = t ^ d * eval x F := by
  exact w941637.w915046 (RingHom.id ℂ) h t x
theorem w448045 (a : σ × κ → ℂ) (t : ℂ) (x : κ → ℂ) : v424999 a (t • x) = t • v424999 a x := by
  funext o
  simp [v424999, Finset.mul_sum, mul_left_comm]
theorem w113270 (a : σ × κ → ℂ) : Continuous (v424999 a) := by
  unfold v424999; fun_prop

section
omit [Fintype κ]
theorem v387518 {P : MvPolynomial κ ℂ} (h : w284578 Y 1 z P = 0) (j : ℕ) (y : A) (hy : y ∈ Y) : eval (z y) (homogeneousComponent j P) = 0 := by
  refine (w287206 Y 1 z P ⟨y, hy⟩ j).symm.trans ?_
  rw [w297871.1 h]; rfl
theorem w209626 : w065886 Y 1 z = {x | ∀ j (P : MvPolynomial κ ℂ), P.IsHomogeneous j → (∀ y ∈ Y, eval (z y) P = 0) → eval x P = 0} := by
  refine Set.ext fun x => ⟨fun h j P hP h0 => w553927 hP h0 h, fun h P hP => ?_⟩
  rw [← sum_homogeneousComponent P, map_sum]
  exact Finset.sum_eq_zero fun j _ => h j _ (homogeneousComponent_isHomogeneous j P) (v387518 (w392670.2 hP) j)
theorem w401284 {P : MvPolynomial κ ℂ} : w284578 Y 1 z P = 0 ↔ ∀ x ∈ w065886 Y 1 z, eval x P = 0 := by
  exact w392670.trans ⟨fun h x hx => hx P h, fun h x hx => h x fun P hP => hP x hx⟩
theorem w669053 (x : κ → ℂ) (hx : x ∈ w065886 Y 1 z) (t : ℂ) : t • x ∈ w065886 Y 1 z := by
  rw [w209626] at hx ⊢
  exact fun j P hP h0 => (w941637.w915046 (RingHom.id ℂ) hP t x).trans (mul_eq_zero_of_right _ (hx j P hP h0))
theorem w568657 : IsClosed (w065886 Y 1 z) := by
  simp only [w065886, Set.ofPred_forall]
  exact isClosed_iInter fun P => isClosed_iInter fun _ => isClosed_eq P.continuous_eval continuous_const
theorem v749107 {x : κ → ℂ} (hx : x ∈ w065886 Y 1 z) : ∃ χ : w682062 Y 1 z →+* ℂ, ∀ P, χ (w284578 Y 1 z P) = eval x P := by
  exact ⟨(w284578 Y 1 z).toRingHom.liftOfSurjective w549769 ⟨eval x, fun P hP => w401284.1 hP x hx⟩, fun P =>
    RingHom.liftOfRightInverse_comp_apply _ _ _ _ P⟩
end

variable (Y z) in
def w287700 (a : σ × κ → ℂ) (F : MvPolynomial σ ℂ) : Prop := ∀ x ∈ w065886 Y 1 z, eval (v424999 a x) F = 0
theorem w938328 {a : σ × κ → ℂ} {F : MvPolynomial σ ℂ} : w284578 Y 1 z (aeval (L a) F) = 0 ↔ w287700 Y z a F := by
  simp only [w401284, w115095, w287700]
variable (Y z) in
def w743629 (a : Option τ × κ → ℂ) (j : τ) : w682062 Y 1 z := w284578 Y 1 z (L a (some j))
variable (Y z) in
def w768082 (a : Option τ × κ → ℂ) : Prop := ∀ T, w056596 T → (∀ j, w743629 Y z a j ∈ T) → ∀ x, x ∈ T
theorem w811292 {x : κ → ℂ} {χ : w682062 Y 1 z →+* ℂ} (h : ∀ P, χ (w284578 Y 1 z P) = eval x P) (a : Option τ × κ → ℂ) (F : MvPolynomial τ ℂ) :
    χ (aeval (w743629 Y z a) F) = eval (v424999 a x ∘ some) F := by
  rw [show aeval (w743629 Y z a) F = _ from (comp_aeval_apply _ (w284578 Y 1 z) F).symm, h, w750584]
  simp only [w547439]
  rfl
theorem w768082.int {a : Option τ × κ → ℂ} (h : w768082 Y z a) : (aeval (w743629 Y z a) : MvPolynomial τ ℂ →ₐ[ℂ] _).toRingHom.IsIntegral := by
  let _ := (aeval (w743629 Y z a) : MvPolynomial τ ℂ →ₐ[ℂ] _).toRingHom.toAlgebra
  have : IsScalarTower ℂ (MvPolynomial τ ℂ) (w682062 Y 1 z) := IsScalarTower.of_algebraMap_eq fun r => ((aeval _).commutes r).symm
  exact w240441 _ h (MvPolynomial τ ℂ) fun j => ⟨X j, aeval_X _ j⟩
theorem w768082.v892529 {a : Option τ × κ → ℂ} (h : w768082 Y z a) (c : τ → ℂ) : {x ∈ w065886 Y 1 z | v424999 a x ∘ some = c}.Finite := by
  choose p p1 p2 using fun i => h.int (w284578 Y 1 z (X i))
  refine (Set.Finite.pi' fun i => Polynomial.finite_setOfPred_isRoot ((p1 i).map (eval c)).ne_zero).subset ?_
  rintro x ⟨hx, rfl⟩ i
  obtain ⟨χ, hχ⟩ := v749107 hx
  have := congrArg χ (p2 i)
  rw [Polynomial.hom_eval₂, map_zero, hχ, eval_X, show χ.comp _ = eval (v424999 a x ∘ some) from RingHom.ext (w811292 hχ a)] at this
  exact (Polynomial.eval_map _ _).trans this
theorem w768082.v665726 {a : Option τ × κ → ℂ} (h : w768082 Y z a) (x : κ → ℂ) (hx : x ∈ w065886 Y 1 z) (h0 : v424999 a x = 0) : x = 0 := by
  by_contra hn
  exact (h.v892529 0).not_infinite (Set.infinite_of_injective_forall_mem (smul_left_injective ℂ hn)
    fun t => ⟨w669053 x hx t, by rw [w448045, h0, smul_zero]; rfl⟩)

def w120991 (a : Option τ × κ → ℂ) (b : κ → ℂ) : Option τ × κ → ℂ := fun p => p.1.elim (b p.2) fun j => a (some j, p.2)
omit [Fintype κ] in
theorem w607046 (a : Option τ × κ → ℂ) : w120991 a (fun i => a (none, i)) = a := by
  funext ⟨o, i⟩; cases o <;> rfl
theorem w475747 [Fintype τ] (a : Option τ × κ → ℂ) : Differentiable ℂ (w120991 a) := by
  refine differentiable_pi.2 fun ⟨o, i⟩ => ?_
  cases o
  exacts [differentiable_apply i, differentiable_const _]
theorem w103870 [Fintype τ] [DecidableEq τ] [Nontrivial (w682062 Y 1 z)] (ℓ : (Option τ × κ → ℂ) → ℂ) (c : Continuous ℓ) (h : ∀ a, ℓ a ≠ 0 →
    ∃ F : MvPolynomial _ ℂ, F.IsHomogeneous d ∧ eval (Pi.single none 1) F ≠ 0 ∧ w287700 Y z a F) (a) (ha : ℓ a ≠ 0) : w768082 Y z a := by
  classical
  intro T hT hs
  have h1 : ∀ b, ℓ (w120991 a b) ≠ 0 → w284578 Y 1 z (L (w120991 a b) none) ∈ T := fun b hb => by
    obtain ⟨F, f1, f2, w207706⟩ := h _ hb
    refine v122109 f1 _ f2 T hT (fun o => o.elim 0 (w743629 Y z a)) (fun o => by cases o; exacts [T.zero_mem, hs _]) _ ?_
    refine Eq.trans ?_ ((comp_aeval_apply _ _ F).symm.trans (w938328.2 w207706))
    refine congrArg (aeval · F) (funext fun o => ?_)
    cases o
    · simp
    · simp; rfl
  refine gen T fun i => ?_
  let b : κ → ℂ := fun i => a (none, i)
  have hb : ℓ (w120991 a b) ≠ 0 := by rwa [w607046]
  have h2 : Continuous fun t : ℂ => ℓ (w120991 a (b + t • Pi.single i 1)) := c.comp ((w475747 a).continuous.comp (by fun_prop))
  obtain ⟨t, t1, t0⟩ := (((h2.continuousAt (x := 0)).eventually_ne (y := 0) (by simpa using hb)).filter_mono
    (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin |>.exists
  refine w925471 T t0 ?_
  convert T.sub_mem (h1 _ t1) (h1 _ hb) using 1
  rw [← map_sub, ← map_smul]
  congr 1
  simp [L, w120991, add_mul, Finset.sum_add_distrib, Pi.single_apply, apply_ite C, smul_eq_C_mul]

variable (Y z) in
def Loc (x₀ : κ → ℂ) (a : Option τ × κ → ℂ) : Prop := map (v424999 a · ∘ some) (𝓝[w065886 Y 1 z] x₀) = 𝓝 (v424999 a x₀ ∘ some) ∧
  ∃ Ψ : (τ → ℂ) → κ → ℂ, ∀ᶠ x in 𝓝[w065886 Y 1 z] x₀, Ψ (v424999 a x ∘ some) = x
theorem v807956 [Fintype τ] {Φ : (τ → ℂ) → κ → ℂ} (h1 : AnalyticAt ℂ Φ 0) (h2 : Function.Injective (fderiv ℂ Φ 0))
    (h3 : map Φ (𝓝 0) = 𝓝[w065886 Y 1 z] (Φ 0)) {p : (Option τ × κ → ℂ) → ℂ} (hp : w727035 d p) {a} (ha : p a ≠ 0) :
    ∃ a, p a ≠ 0 ∧ Loc Y z (Φ 0) a := by
  classical
  have hs := h1.hasStrictFDerivAt
  generalize fderiv ℂ Φ 0 = D at h2 hs
  obtain ⟨g, hg⟩ := D.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h2)
  let M : (Option τ × κ → ℂ) → Matrix τ κ ℂ := fun a => of fun j i => a (some j, i)
  have w335936 : Continuous M := continuous_matrix fun j i => continuous_apply _
  obtain ⟨a, a1, a2⟩ := hp.both (y := fun q => q.1.elim 0 fun j => LinearMap.toMatrix' g j q.2) ha
    (w335936.matrix_mul (continuous_const (y := LinearMap.toMatrix' D.toLinearMap))).matrix_det (by
      show (LinearMap.toMatrix' g * LinearMap.toMatrix' D.toLinearMap).det ≠ 0
      rw [← LinearMap.toMatrix'_comp, hg]
      simp)
  let S := LinearMap.toContinuousLinearMap (M a).mulVecLin
  let e := (LinearEquiv.ofInjectiveEndo (S.comp D).toLinearMap ((injective_iff_map_eq_zero _).2 fun t ht =>
    Matrix.eq_zero_of_mulVec_eq_zero a2 (by rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec]; exact ht))).toContinuousLinearEquiv
  have h4 : HasStrictFDerivAt (fun t => S (Φ t)) (e : (τ → ℂ) →L[ℂ] τ → ℂ) 0 := S.hasStrictFDerivAt.comp 0 hs
  refine ⟨a, a1, ?_, Φ ∘ h4.localInverse _ _ _, ?_⟩
  · rw [← h3]
    exact h4.map_nhds_eq_of_equiv
  · rw [← h3, eventually_map]
    exact h4.eventually_left_inverse.mono fun t ht => congrArg Φ ht
theorem Loc.w223388 [Fintype τ] {x₀ : κ → ℂ} {a : Option τ × κ → ℂ} (h : Loc Y z x₀ a) (F : MvPolynomial τ ℂ) (w042989 : F ≠ 0) :
    ∃ᶠ x in 𝓝[w065886 Y 1 z] x₀, eval (v424999 a x ∘ some) F ≠ 0 := by
  obtain ⟨h1, c, hc⟩ := w981791 F w042989
  have := h1.w236555 hc (v424999 a x₀ ∘ some)
  rw [← h.1] at this
  exact this
theorem Loc.v777704 [Fintype τ] {x₀ : κ → ℂ} {a : Option τ × κ → ℂ} (h : Loc Y z x₀ a) : AlgebraicIndependent ℂ (w743629 Y z a) := by
  refine algebraicIndependent_iff.2 fun F hF => by_contra fun w042989 => ?_
  obtain ⟨x, x1, hx⟩ := ((h.w223388 F w042989).and_eventually self_mem_nhdsWithin).exists
  obtain ⟨χ, hχ⟩ := v749107 hx
  exact x1 (by rw [← w811292 hχ, hF, map_zero])

theorem w612158 : (w788783 1 : Option τ → ℕ) = 1 := by
  funext o; cases o <;> rfl
theorem v717013 {e Δ : ℕ} [IsDomain (w682062 Y 1 z)] (hd : w943908 Y 1 z e Δ) {x₀ : κ → ℂ} {a : Option (Fin (e + 1)) × κ → ℂ}
    (nn : w768082 Y z a) (h : Loc Y z x₀ a) (hu : ∀ x ∈ w065886 Y 1 z, v424999 a x = v424999 a x₀ → x = x₀) : ∃ n ≤ Δ * (e + 1) ^ e,
      ∃ H : MvPolynomial _ ℂ, H.IsHomogeneous n ∧ w287700 Y z a H ∧ eval (v424999 a x₀) (pderiv none H) ≠ 0 := by
  obtain ⟨-, n, n1, H, w097175, w269440⟩ := v182749 hd _ h.v777704 1 (L a) (fun o => by rw [w612158]; exact w999481 a o) nn
  have w072722 := w938328.1 ((w269440 H).2 dvd_rfl)
  refine ⟨n, n1, H, by simpa only [w612158, mul_one, IsHomogeneous] using w097175.hom, w072722, fun h0 => ?_⟩
  have w579066 : w284578 Y 1 z (aeval (L a) (pderiv none H)) ≠ 0 := fun e0 => by
    have h1 := map_dvd (optionEquivLeft ℂ _) ((w269440 _).1 e0)
    have h2 := (w097175.deg ▸ w097175.pos).ne'
    rw [w940483] at h1
    exact h2 (Polynomial.derivative_eq_zero.1
      (Polynomial.eq_zero_of_dvd_of_natDegree_lt h1 (Polynomial.natDegree_derivative_lt h2)))
  obtain ⟨F, w042989, b, hb⟩ : ∃ F ≠ 0, w284578 Y 1 z (aeval (L a) (pderiv none H)) ∣ aeval (w743629 Y z a) F := by
    let _ := (aeval (w743629 Y z a) : MvPolynomial _ ℂ →ₐ[ℂ] _).toRingHom.toAlgebra
    exact (IsIntegral.isAlgebraic (nn.int _)).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero w579066)
  obtain ⟨Ψ, hΨ⟩ := h.2
  obtain ⟨η, n0, hη⟩ := v709014 w568657 w669053 (v424999 a) (w113270 a) (w448045 a) nn.v665726 hu hΨ
  have c1 : ∀ᶠ x in 𝓝 x₀, dist (v424999 a x) (v424999 a x₀) < η / 2 := Metric.tendsto_nhds.1 (w113270 a).continuousAt _ (half_pos n0)
  have c2 : ∀ᶠ x in 𝓝 x₀, dist (eval (v424999 a x) (pderiv none H)) (eval (v424999 a x₀) (pderiv none H)) < (η / 2) ^ (n - 1) :=
    Metric.tendsto_nhds.1 ((continuous_eval _).comp (w113270 a)).continuousAt _ (by positivity)
  obtain ⟨x, x1, hx, w838305, w862646⟩ := ((h.w223388 F w042989).and_eventually (Eventually.and self_mem_nhdsWithin
    ((c1.and c2).filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨χ, hχ⟩ := v749107 hx
  rw [← w811292 hχ, hb, map_mul, hχ, w115095, ← w992355, w190017] at x1
  rw [h0, dist_zero_right, ← w992355, w190017] at w862646
  refine absurd (w107538 _ (w097175.mon.map _) _ ((w992355 H _).trans (w072722 x hx)) (left_ne_zero_of_mul x1) (η / 2) (half_pos n0).le
    fun r r1 r2 => not_lt.1 fun w080042 => r2 ?_) (by rw [w097175.mon.natDegree_map, w097175.deg]; exact w862646.not_ge)
  obtain ⟨v, w573381, v1⟩ := up (L a) (fun T hT hs => nn T hT fun j => hs _) (fun o => o.elim r (v424999 a x ∘ some)) fun F hF => by
    obtain ⟨c, rfl⟩ := (w269440 F).1 hF
    rw [map_mul, ← w992355]
    exact mul_eq_zero_of_left r1 _
  simp only [w547439] at v1
  have v2 : dist (v424999 a v) (v424999 a x) < η / 2 := (dist_pi_lt_iff (half_pos n0)).2 fun o => by
    rw [v1]
    cases o
    · rw [dist_comm, dist_eq_norm]; exact w080042
    · simpa using n0
  have v3 : Ψ (v424999 a v ∘ some) = v := hη v w573381 (by linarith [dist_triangle (v424999 a v) (v424999 a x) (v424999 a x₀)])
  have w490815 : Ψ (v424999 a x ∘ some) = x := hη x hx (by linarith)
  rw [show v424999 a v ∘ some = v424999 a x ∘ some from funext fun j => v1 (some j), w490815] at v3
  rw [v3]
  exact (v1 none).symm

end w581521.w926680.w386578
