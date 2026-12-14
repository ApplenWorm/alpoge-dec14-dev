import P.M53575
import P.M68763
import P.M53171
import P.M84421
import P.M68241

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w209888.w771673
open Matrix Filter Topology Metric Asymptotics w581521.L
open NormedSpace (exp)
open w581521.w964983 (w731612 w379299)
open w581521.W (v699051)
variable {n M : ℕ} {D : w063846} {𝒲 : Set (w295602 D.n ℝ)} {x y Y : w295602 D.n ℝ}

theorem w838750 {G : Type} [Monoid G] [TopologicalSpace G] [ContinuousMul G] [FirstCountableTopology G] [T2Space G] {K : Set G}
    (c : IsCompact K) {k k' : G} (e : k * k' = 1) (h : ∀ m, k ^ m ∈ K ∧ k' ^ m ∈ K) :
    ∃ ν : ℕ → ℕ, (∀ i, 0 < ν i) ∧ Tendsto (fun i => k ^ ν i) atTop (𝓝 1) := by
  obtain ⟨a, -, φ, m, t⟩ := (c.prod c).tendsto_subseq (x := fun m => (k ^ m, k' ^ m)) h
  have o : a.1 * a.2 = 1 := tendsto_nhds_unique (t.fst_nhds.mul t.snd_nhds)
    (tendsto_const_nhds.congr fun i => (pow_mul_pow_eq_one _ e).symm)
  refine ⟨fun i => φ (i + 1) - φ i, fun i => Nat.sub_pos_of_lt (m i.lt_succ_self), ?_⟩
  rw [← o]
  refine ((t.fst_nhds.comp (tendsto_add_atTop_nat 1)).mul t.snd_nhds).congr fun i => ?_
  change k ^ φ (i + 1) * k' ^ φ i = _
  rw [← pow_sub_mul_pow k (m i.lt_succ_self).le, mul_assoc, pow_mul_pow_eq_one _ e, mul_one]
theorem w157520 {𝔸 E : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (Φ : 𝔸 →ₗ[ℝ] E) (δ : 𝔸) (t : ℝ) : AnalyticAt ℝ (fun t : ℝ => Φ (exp (t • δ))) t ∧
      HasDerivAt (fun t : ℝ => Φ (exp (t • δ))) (Φ (δ * exp (t • δ))) t :=
  ⟨(Φ.toContinuousLinearMap.analyticAt _).comp (AnalyticAt.comp (g := exp) (f := fun t : ℝ => t • δ)
    (NormedSpace.exp_analytic _) (analyticAt_id.smul analyticAt_const)),
    Φ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' δ t)⟩
open scoped Matrix.Norms.Operator in
theorem v239065 (A : w427199 n ℝ) (y : w295602 n ℝ) (t : ℝ) : AnalyticAt ℝ (fun t : ℝ => exp (t • A) *ᵥ y) t ∧
    HasDerivAt (fun t : ℝ => exp (t • A) *ᵥ y) ((A * exp (t • A)) *ᵥ y) t := w157520 (toLin'.toLinearMap.flip y) A t
theorem w277042 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℂ} {y v : E} (h : DifferentiableAt ℝ F y)
    {c : ℕ → ℝ} {d : ℕ → E} (d0 : Tendsto d atTop (𝓝 0)) (z : ∀ k, F (y + d k) = F y)
    (t : Tendsto (fun k => c k • d k) atTop (𝓝 v)) : fderiv ℝ F y v = 0 := by
  have := (isLittleO_one_iff ℝ).1 (((isBigO_refl c atTop).smul_isLittleO ((hasFDerivAt_iff_isLittleO_nhds_zero.1
    h.hasFDerivAt).comp_tendsto d0)).trans_isBigO (t.isBigO_one ℝ))
  exact neg_eq_zero.1 (tendsto_nhds_unique (((fderiv ℝ F y).continuous.tendsto v).comp t).neg (this.congr fun k => by simp [z]))
theorem w096719 (h : v699051 D) {V : Submodule ℝ (w295602 D.n ℝ)} (i : ∀ b, ∀ a ∈ V, ad D.L ℝ b *ᵥ a ∈ V) :
    V = ⊤ ∨ ∀ a, w729349 a ∈ V → a = 0 :=
  (h.2 ((V.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℝ).compLeft (Fin D.n))) fun x a (m : w729349 a ∈ V) =>
    show w729349 _ ∈ V by rw [← w412362]; exact i _ _ m).symm.imp (fun e => top_unique fun v _ => (w934931 (U := ⊤)).2
      (fun a m => e.ge m) w889875) fun e a m => e.le m
theorem w597550 (h : v699051 D) : E.w102596 D := fun a p => by
  refine ((w096719 h (V := ⨅ y ∈ D.X, LinearMap.ker (ad D.L ℝ y).mulVecLin) fun b v m => ?_).resolve_left fun e =>
    h.1 (w128633 D.mem (mulVec_injective (funext fun v => ?_)))) a (by simpa using p)
  · simp only [Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply] at m ⊢
    exact fun y c => by rw [v511422, m y c, mulVec_zero, add_zero, w605519,
      w240050.w620167.w290879.v424036 m (w240050.w620167.w014925 b (Submodule.subset_span c)), neg_zero]
  · exact (((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 (e.ge (Submodule.mem_top (x := v))) _) w964983.P.w350410 :
      ad D.L ℝ D.y₀ *ᵥ v = 0)).trans (zero_mulVec v).symm
theorem proj {V : Submodule ℝ (w295602 D.n ℝ)} (i : ∀ b, ∀ a ∈ V, ad D.L ℝ b *ᵥ a ∈ V) : ∃ p : w427199 D.n ℝ, w240050.w620167.w823596 D p ∧
    (∀ v ∈ V, p *ᵥ v = 0) ∧ ∀ v, v - p *ᵥ v ∈ V := by
  have c := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (B := toBilin' (w825663 D.L ℝ)) (W := V) fun a b h => by
    rwa [toBilin'_apply', w198395, ← toBilin'_apply']).2 (Submodule.disjoint_def.2 fun v a b => by_contra fun z =>
      ((v286093.w716345 w964983.P.w350410).dotProduct_mulVec_pos z).ne' (by
        rw [star_trivial, v286093.w928618, neg_eq_zero, w198395, ← toBilin'_apply']
        refine b _ ?_
        rw [w178655, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
        exact add_mem a (V.smul_mem _ (i _ _ (i _ _ a)))))
  have i' : ∀ b, ∀ a ∈ (toBilin' (w825663 D.L ℝ)).orthogonal V, ad D.L ℝ b *ᵥ a ∈ (toBilin' (w825663 D.L ℝ)).orthogonal V :=
    fun b a m v u => show toBilin' (w825663 D.L ℝ) v _ = 0 by
      rw [toBilin'_apply', ← neg_eq_zero, ← w519622, ← toBilin'_apply']; exact m _ (i b v u)
  generalize (toBilin' (w825663 D.L ℝ)).orthogonal V = V' at c i'
  obtain ⟨p, p1, p2⟩ : ∃ p : w427199 D.n ℝ, (∀ v ∈ V, p *ᵥ v = 0) ∧ ∀ v ∈ V', p *ᵥ v = v :=
    ⟨LinearMap.toMatrix' (LinearMap.ofIsCompl c 0 V'.subtype), fun v m => (LinearMap.toMatrix'_mulVec _ _).trans
      (LinearMap.ofIsCompl_apply_left c ⟨v, m⟩), fun v m => (LinearMap.toMatrix'_mulVec _ _).trans
        (LinearMap.ofIsCompl_apply_right c ⟨v, m⟩)⟩
  refine ⟨p, fun z => mulVec_injective (funext fun v => ?_), p1, fun v => ?_⟩ <;>
    obtain ⟨a, s, b, q, rfl⟩ := Submodule.mem_sup.1 (c.codisjoint.eq_top.ge (Submodule.mem_top (x := v)))
  · simp only [← mulVec_mulVec, mulVec_add, p1 a s, p2 b q, p1 _ (i z a s), p2 _ (i' z b q), mulVec_zero]
  · rwa [mulVec_add, p1 a s, p2 b q, zero_add, add_sub_cancel_right]

variable (𝒲) in
def v075571 : Submodule ℝ (w295602 D.n ℝ) := ⨅ (F : w295602 D.n ℝ → ℂ) (_ : AnalyticOnNhd ℝ F D.X ∧ ∀ y ∈ 𝒲, F y = 0) (y ∈ 𝒲),
  LinearMap.ker ((fderiv ℝ F y).toLinearMap ∘ₗ toLin'.toLinearMap.flip y ∘ₗ w447472 D.L ℝ)
theorem w142093 : Y ∈ v075571 𝒲 ↔ ∀ F : w295602 D.n ℝ → ℂ, (AnalyticOnNhd ℝ F D.X ∧ ∀ y ∈ 𝒲, F y = 0) → ∀ y ∈ 𝒲,
    fderiv ℝ F y (ad D.L ℝ Y *ᵥ y) = 0 := by
  simp only [v075571, Submodule.mem_iInf, LinearMap.mem_ker, w945512]
  rfl
theorem w727169 (hx : v568754.w444342) (c : w810138.F.v556251 D.X D.w414667 𝒲) (h : Y ∈ v075571 𝒲) (m : y ∈ 𝒲) : exp (ad D.L ℝ Y) *ᵥ y ∈ 𝒲 := by
  obtain ⟨c1, c2⟩ := w278335.1 c
  have w125775 : ∀ t : ℝ, exp (t • ad D.L ℝ Y) *ᵥ y ∈ D.X := fun t => by rw [← w758509]; exact w421469 _ (c1 m)
  have k : ∀ (i : ℕ) (F : w295602 D.n ℝ → ℂ), (AnalyticOnNhd ℝ F D.X ∧ ∀ y ∈ 𝒲, F y = 0) →
      iteratedDeriv i (fun t : ℝ => F (exp (t • ad D.L ℝ Y) *ᵥ y)) 0 = 0 := fun i => by
    induction i with
    | zero => exact fun F a => by simpa using a.2 y m
    | succ i ih =>
      intro F a
      rw [iteratedDeriv_succ', ← ih (fun x => fderiv ℝ F x (ad D.L ℝ Y *ᵥ x)) ⟨fun x u => AnalyticAt.comp₂
        ((ContinuousLinearMap.id ℝ (w295602 D.n ℝ →L[ℝ] ℂ)).analyticAt_bilinear _) (a.1 x u).fderiv
        (v783488.w690583.v957874 (ad D.L ℝ Y).mulVecLin x), w142093.1 h F a⟩]
      exact congrArg (iteratedDeriv i · 0) (funext fun t => ((a.1 _ (w125775 t)).differentiableAt.hasFDerivAt.comp_hasDerivAt t
        (v239065 _ y t).2).deriv.trans (congrArg _ (mulVec_mulVec _ _ _).symm))
  by_contra z
  obtain ⟨f, a, b, d⟩ := c2 _ (w421469 Y (c1 m)) z
  obtain ⟨φ, p, q⟩ := ((hx D).2.1 f a.1).2.1
  have w464246 : AnalyticOnNhd ℝ (fun x => φ (D.co D.y₀ x)) D.X := fun x u =>
    (p _ ⟨x, u, rfl⟩).restrictScalars.comp (v783488.w690583.w360852 w764984 w926741 w964983.P.w350410 u)
  have a0 : AnalyticOnNhd ℝ (fun t : ℝ => φ (D.co D.y₀ (exp (t • ad D.L ℝ Y) *ᵥ y))) Set.univ := fun t _ =>
    AnalyticAt.comp (g := fun x => φ (D.co D.y₀ x)) (w464246 _ (w125775 t)) (v239065 _ y t).1
  have := a0.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ 0) (analyticOrderAt_eq_top.1
    (ENat.eq_top_iff_forall_ge.2 fun m => (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (a0 0 trivial)).2 fun i _ =>
      k i _ ⟨w464246, fun x u => (q x (c1 u)).symm.trans (b x u)⟩)) (Set.mem_univ 1)
  beta_reduce at this
  rw [one_smul] at this
  exact d ((q _ (w421469 Y (c1 m))).trans this)

theorem w854581 (w084346 : w476069.w856916) (hx : v568754.w444342) (s : v699051 D) (M0 : 0 < M) (c : w234091.w056596 D M 𝒲) (ne : 𝒲.Nonempty) {g : ℕ → w427199 D.n ℚ}
    (h : ∀ k, D.Hom D (g k) ∧ g k ≠ 1 ∧ ∀ y ∈ 𝒲, w343542 (g k) *ᵥ y ∈ 𝒲) (t : Tendsto (fun k => w343542 (g k)) atTop (𝓝 1)) : 𝒲 = D.X := by
  have c1 := (w278335.1 c.1).1
  have i := w084346 D M ℝ M0 (w597550 s) (v075571 𝒲) fun γ u a m => w142093.2 fun F b y v => by
    obtain ⟨y, v', rfl⟩ : ∃ y' ∈ 𝒲, y = w656176 ℝ γ *ᵥ y' := ⟨_, c.2.le ⟨γ⁻¹, inv_mem u, y, v, rfl⟩, (w234091.w303234 γ⁻¹ y).symm⟩
    have := w142093.1 m (fun x => F (w656176 ℝ γ *ᵥ x)) ⟨fun x w => AnalyticAt.comp (g := F) (b.1 _ (Z.v080436.w308752 u w))
      (v783488.w690583.v957874 (w656176 ℝ γ).mulVecLin x), fun x w => b.2 _ (c.2.le ⟨γ, u, x, w, rfl⟩)⟩ y v'
    have e : HasFDerivAt (fun x => F (w656176 ℝ γ *ᵥ x)) ((fderiv ℝ F (w656176 ℝ γ *ᵥ y)).comp
        (w656176 ℝ γ).mulVecLin.toContinuousLinearMap) y := HasFDerivAt.comp (g := F) (f := fun x => w656176 ℝ γ *ᵥ x) y
      (b.1 _ (c1 v)).differentiableAt.hasFDerivAt (w656176 ℝ γ).mulVecLin.toContinuousLinearMap.hasFDerivAt
    rw [e.fderiv] at this
    exact (congrArg _ (w954675.w059037 (w787498 (((w229411 D M).1 γ).1 u).1) a y).symm).trans this
  have A : ∀ y ∈ 𝒲, ∀ x ∈ D.X, x - y ∈ v075571 𝒲 → x ∈ 𝒲 := fun y m x u v => by
    obtain ⟨Y, a, -, rfl⟩ := w234091.w763171.w777968 (c1 m) (fun a _ b w => i a b w) (i y) u v
    exact w727169 hx c.1 a m
  refine (w096719 s i).elim (fun e => c1.antisymm fun x u => A _ ne.some_mem x u (e.ge trivial)) fun z => ?_
  exfalso
  obtain ⟨p, p0, p1, p2⟩ := proj i
  have pp : p * p = p := mulVec_injective (funext fun v => by
    have := p1 _ (p2 v)
    rw [mulVec_sub, sub_eq_zero, mulVec_mulVec] at this
    exact this.symm)
  have B : ∀ y ∈ 𝒲, ∀ x ∈ 𝒲, y + p *ᵥ (x - y) ∈ 𝒲 := fun y m x u => A x u _ (by
    obtain ⟨Z, -, -, rfl⟩ := w234091.w763171.w777968 (V := ⊤) (c1 m) (fun _ _ _ _ => trivial) (fun _ _ => trivial) (c1 u) trivial
    rw [w234091.w763171.w477719 (V := ⊤) (fun _ _ => trivial) trivial (A' := ad D.L ℝ (p *ᵥ Z)) (y' := y) (fun v _ => by
      rw [p0.ad, mulVec_mulVec, mulVec_mulVec, mul_assoc, p0, ← mul_assoc, pp]) (by rw [p0.ad, mulVec_mulVec]), add_sub_cancel]
    exact w421469 _ (c1 m)) (by convert neg_mem (p2 (x - y)) using 1; abel)
  obtain ⟨δ, hδ⟩ : ∃ δ : ℕ → Fin D.n → Fin D.n → ℝ, ∀ k, of (δ k) = p * (w343542 (g k) - 1) := ⟨_, fun _ => rfl⟩
  have d0 : ∀ k, δ k ≠ 0 := fun k e => (h k).2.1 (sub_eq_zero.1 (mulVec_injective (funext fun v => (z _ (by
    have := p2 ((w343542 (g k) - 1) *ᵥ w729349 v)
    rw [mulVec_mulVec, ← hδ, e, of_zero, zero_mulVec, sub_zero] at this
    rwa [← w506176, show w343542 (g k - 1) = w343542 (g k) - w343542 1 from Matrix.ext fun _ _ => Rat.cast_sub _ _, w261683])).trans
      (zero_mulVec v).symm)))
  obtain ⟨d, d1, φ, w145733, w516402⟩ := (isCompact_sphere (0 : Fin D.n → Fin D.n → ℝ) 1).tendsto_subseq (x := fun k => ‖δ k‖⁻¹ • δ k)
    fun k => mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) (d0 k))
  replace t := t.comp w145733.tendsto_atTop
  replace w516402 : Tendsto (fun k => ‖δ (φ k)‖⁻¹ • (p * (w343542 (g (φ k)) - 1))) atTop (𝓝 (of d)) :=
    Tendsto.congr (fun k => congrArg (‖δ (φ k)‖⁻¹ • ·) (hδ _)) w516402
  have w514042 := fun v : w295602 D.n ℝ => ((continuous_id.matrix_mulVec (continuous_const (y := v))).tendsto (of d)).comp w516402
  obtain ⟨Y, hY⟩ := w492796 D.mem (δ := of d) fun x => eq_sub_of_add_eq (by
    have := ((((w447472 D.L ℝ).continuous_of_finiteDimensional.tendsto _).comp (w514042 x)).mul t).add (w516402.const_mul (ad D.L ℝ x))
    rw [mul_one] at this
    refine tendsto_nhds_unique this ((w516402.mul_const _).congr fun k => ?_)
    simp only [Function.comp_apply, id, ← w945512, smul_mulVec, w758509, ← mulVec_mulVec, p0.ad, sub_mulVec, one_mulVec, w550753,
      smul_mul_assoc, mul_smul_comm, ← smul_add]
    rw [← mul_assoc (ad D.L ℝ x), p0, mul_assoc, mul_assoc, mul_assoc, ← mul_add, sub_mul, sub_mul, mul_sub (ad D.L ℝ x),
      w381899 (h _).1, one_mul, mul_one, sub_add_sub_cancel])
  have m : Y ∈ v075571 𝒲 := w142093.2 fun F b y v => by
    rw [← hY]
    refine w277042 (b.1 y (c1 v)).differentiableAt (c := fun k => ‖δ (φ k)‖⁻¹) (d := fun k => (p * (w343542 (g (φ k)) - 1)) *ᵥ y) ?_
      (fun k => ?_) ((w514042 y).congr fun k => smul_mulVec _ _ _)
    · simpa [Function.comp_def] using ((continuous_id.matrix_mulVec (continuous_const (y := y))).tendsto _).comp
        ((t.sub_const 1).const_mul p)
    · rw [← mulVec_mulVec, sub_mulVec, one_mulVec, b.2 _ (B y v _ ((h _).2.2 y v)), b.2 y v]
  have e : p * of d = of d := tendsto_nhds_unique (w516402.const_mul p) (w516402.congr fun k => by rw [mul_smul_comm, ← mul_assoc, pp])
  rw [hY, ← p0.ad, p1 Y m, w611040, ← hY] at e
  rw [show d = 0 from e.symm, mem_sphere_zero_iff_norm, norm_zero] at d1
  exact zero_ne_one d1

theorem w001567 (cn : w731612) (w084346 : w476069.w856916) (hx : v568754.w444342) : w660895 := by
  rintro D M 𝒲 τ s M0 - c ne i ⟨x, m, e⟩ o h
  obtain ⟨a, a', r, r', u, rfl⟩ := Z.w384949.w568519 m
  obtain ⟨C, -, -, b⟩ := (cn D).2.2.2.2
  have k : ∀ j : ℕ, D.v463352 D (τ ^ j) ∧ w343542 (τ ^ j) *ᵥ a *ᵥ D.y₀ = a *ᵥ D.y₀ ∧ ∀ y ∈ 𝒲, w343542 (τ ^ j) *ᵥ y ∈ 𝒲 := fun j => by
    induction j with
    | zero => rw [pow_zero, w261683]; exact ⟨Z.v080436.w597340, one_mulVec _, fun y v => by rwa [one_mulVec]⟩
    | succ j ih =>
      rw [pow_succ', w932100]
      exact ⟨Z.v080436.w846888 i ih.1, by rw [← mulVec_mulVec, ih.2.1]; exact e, fun y v => by
        rw [← mulVec_mulVec]; exact h ⟨_, ih.2.2 y v, rfl⟩⟩
  have u' := mul_eq_one_comm.1 u
  have w857491 : ∀ j, (a' * w343542 τ * a) ^ j = a' * w343542 (τ ^ j) * a := fun j => by
    induction j with
    | zero => rw [pow_zero, pow_zero, w261683, mul_one, u']
    | succ j ih => rw [pow_succ, pow_succ, ih, w932100, mul_assoc _ a, ← mul_assoc a, ← mul_assoc a, u, one_mul]; simp only [mul_assoc]
  have w425014 := fun j => Z.w384949.w562004 (Z.w384949.w562004 r' (w240050.K.w011259 (k j).1)) r
  haveI : FirstCountableTopology (w427199 D.n ℝ) := inferInstanceAs (FirstCountableTopology (Fin D.n → Fin D.n → ℝ))
  have w067778 : @IsCompact (w427199 D.n ℝ) _ (Set.univ.pi fun _ => Set.univ.pi fun _ => closedBall (0 : ℝ) (C * (1 + ‖D.y₀‖))) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  obtain ⟨ν, w095620, t⟩ := w838750 w067778 (mul_nonsing_inv _ (Z.w384949.w562004 (Z.w384949.w562004 r' (w240050.K.w011259 i)) r).1.1) fun j => by
      have := b _ (w425014 j)
      rw [← mulVec_mulVec, ← mulVec_mulVec, (k j).2.1, mulVec_mulVec, u', one_mulVec] at this
      rw [inv_pow', w857491]
      exact ⟨fun p _ q _ => mem_closedBall_zero_iff.2 (this p q).1, fun p _ q _ => mem_closedBall_zero_iff.2 (this p q).2⟩
  refine w854581 w084346 hx s M0 c ne (g := fun j => τ ^ ν j) (fun j => ⟨(k _).1.2.2, fun z => o (isOfFinOrder_iff_pow_eq_one.2
    ⟨_, w095620 j, z⟩), (k _).2.2⟩) ?_
  have := (t.const_mul a).mul_const a'
  rw [mul_one, u] at this
  exact this.congr fun j => by rw [w857491, ← mul_assoc, ← mul_assoc, u, one_mul, mul_assoc, u, mul_one]

end w581521.w209888.w771673
