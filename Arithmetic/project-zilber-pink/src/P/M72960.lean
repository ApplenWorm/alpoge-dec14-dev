import P.M65533
import P.M26085
import P.M22400
import P.M96892
import P.M13423

set_option autoImplicit false
noncomputable section
namespace w581521.w240050.K
open Matrix Complex Filter Topology
open w581521.L (w656176 w283727 w619373 w932100 w261683 w381899 w984431)
open w964983 (w379299 w731612 v930430)
open w964983.P (w902096 w733708 w887782 w006277 w827375 w350410)
open v783488 (w122178)
open v783488.w690583 (v957874 w360852 w873203)
variable {D : w063846} {g : w427199 D.n ℝ} {f : w585939 D} {y : w295602 D.n ℝ} {k M : ℕ} {γ : w473129 D.n}

theorem w238612 (hc : Lie.w725101) (ce : Lie.w264051) (c : w122178 D) (h : w379299 D g) :
    DifferentiableOn ℂ (fun v => c.cd (g *ᵥ c.pt v)) c.Ω := fun v w573381 => by
  obtain ⟨l, e⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
  have e' : ∀ y ∈ D.X, c.cd y = l (D.co D.y₀ y) := fun y hy =>
    (LinearMap.congr_fun e _).symm.trans (congrArg l (c.bij.2 y hy).2.2)
  have a2 : ∀ y ∈ D.X, DifferentiableAt ℝ (fun y => l (D.co D.y₀ y)) y := fun y h =>
    ((v957874 (l.restrictScalars ℝ) _).comp (w360852 hc ce w350410 h)).differentiableAt
  have n := c.op.1.mem_nhds w573381
  have m := fun x (hx : x ∈ c.Ω) => h.2 _ (c.bij.1 x hx).1
  obtain ⟨m1, w066881, -⟩ := c.bij.2 _ (m v w573381)
  have d1 : HasFDerivAt (fun v => g *ᵥ c.pt v) _ v :=
    g.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp v (c.w464246.1 v w573381).differentiableAt.hasFDerivAt
  have d2 : DifferentiableAt ℝ (fun v => c.cd (g *ᵥ c.pt v)) v := (DifferentiableAt.comp (f := fun v => g *ᵥ c.pt v) v
    (a2 _ (m v w573381)) d1.differentiableAt).congr_of_eventuallyEq (mem_of_superset n fun x hx => e' _ (m x hx))
  have d3 := (c.w464246.1 _ m1).differentiableAt.hasFDerivAt
  have e1 := (HasFDerivAt.comp (g := c.pt) (f := fun v => c.cd (g *ᵥ c.pt v)) v d3 d2.hasFDerivAt).unique
    (d1.congr_of_eventuallyEq (mem_of_superset n fun x hx => (c.bij.2 _ (m x hx)).2.1))
  have e2 := (HasFDerivAt.comp (f := c.pt) _ (a2 _ (c.bij.1 _ m1).1).hasFDerivAt d3).unique
    ((hasFDerivAt_id _).congr_of_eventuallyEq (mem_of_superset (c.op.1.mem_nhds m1) fun x hx =>
      (e' _ (c.bij.1 x hx).1).symm.trans (c.bij.1 x hx).2))
  have w694113 : ∀ w, fderiv ℝ c.pt (c.cd (g *ᵥ c.pt v)) (fderiv ℝ (fun v => c.cd (g *ᵥ c.pt v)) v w) =
      g *ᵥ fderiv ℝ c.pt v w := fun w => congrArg (· w) e1
  refine (w873203 d2 fun w => Function.LeftInverse.injective (f := fderiv ℝ c.pt (c.cd (g *ᵥ c.pt v)))
    (g := fderiv ℝ (fun y => l (D.co D.y₀ y)) (c.pt (c.cd (g *ᵥ c.pt v)))) (fun w => congrArg (· w) e2)
      ?_).differentiableWithinAt
  rw [w694113, c.cr v w573381, c.cr _ m1, w694113, w066881, mulVec_neg, mulVec_mulVec, mulVec_mulVec, h.1.2]

theorem w342029 (hc : Lie.w725101) (ce : Lie.w264051) (c : w122178 D) (h : w379299 D g) (m : f ∈ D.w414667) :
    (fun y => f (g *ᵥ y)) ∈ D.w414667 := by
  obtain ⟨a, C, k, b⟩ := m
  have mm := fun v (w573381 : v ∈ c.Ω) => c.bij.2 _ (h.2 _ (c.bij.1 v w573381).1)
  obtain ⟨A, p, e⟩ := g.mulVecLin.toContinuousLinearMap.bound
  refine ⟨(w733708 c).2 ((((w733708 c).1 a).comp (w238612 hc ce c h) fun v w573381 => (mm v w573381).1).congr
    fun v w573381 => congrArg f (mm v w573381).2.1.symm), |C| * (1 + A) ^ k, k, fun y hy => (b _ (h.2 _ hy)).trans ?_⟩
  have : ‖g *ᵥ y‖ ≤ A * ‖y‖ := e y
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y]) k) (by positivity)
    (abs_nonneg C)

theorem w042382 (c : w122178 D) (h : ∀ y ∈ D.X, w608761 D f y) : D.w750543 f := (w733708 c).2 fun v w573381 => by
  obtain ⟨φ, a, b⟩ := h _ (c.bij.1 v w573381).1
  have e : ∀ v ∈ c.Ω, D.co D.y₀ (c.pt v) = c.B *ᵥ v := fun v w573381 => by
    rw [← (c.bij.2 _ (c.bij.1 v w573381).1).2.2, (c.bij.1 v w573381).2]
  rw [e v w573381] at a
  exact (DifferentiableAt.comp (f := c.B.mulVec) v a.differentiableAt
    c.B.mulVecLin.toContinuousLinearMap.differentiableAt).differentiableWithinAt.congr_of_eventuallyEq_of_mem
      (((((c.w464246.1.continuousOn v w573381).tendsto_nhdsWithin fun x hx => (c.bij.1 x hx).1).eventually b).and
        self_mem_nhdsWithin).mono fun x h => h.1.trans (congrArg φ (e x h.2))) w573381

theorem w081364 (γ : w473129 D.n) : w964983.v276258 D γ k f = v276258 D (w656176 ℝ γ) k f :=
  funext fun y => congrArg (f (v089970 γ y) / D.w825404 · y ^ k) (Matrix.ext fun _ _ => (ofReal_intCast _).symm)

theorem w011259 {g : w427199 D.n ℚ} (h : D.v463352 D g) : w379299 D (w343542 g) :=
  ⟨⟨(isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1 (w984431 h).1.2), w381899 h.2.2⟩, h.2.2.2⟩

theorem w903344 {g : w427199 D.n ℚ} (h : D.v463352 D g) : w343542 g * w343542 g⁻¹ = 1 :=
  (w932100 _ _).symm.trans ((congrArg w343542 (mul_nonsing_inv g (Ne.isUnit fun z => (w011259 h).1.1.ne_zero
    (((Rat.castHom ℝ).map_det g).symm.trans ((congrArg _ z).trans (map_zero _)))))).trans w261683)

theorem den {n : ℕ} (A : w427199 n ℚ) : (Int.castRingHom ℝ).mapMatrix A.num = (A.den : ℝ) • w343542 A := Matrix.ext fun i j => by
  simpa [w343542, mul_comm] using
    congrArg (Rat.cast : ℚ → ℝ) ((div_eq_iff (Nat.cast_ne_zero.2 A.den_ne_zero)).1 (A.num_div_den i j))

theorem v302180 {G : Type} [Group G] {Γ Λ : Subgroup G} (h : Γ.relIndex Λ ≠ 0) :
    ∃ Δ : Set G, Δ.Finite ∧ Δ ⊆ Λ ∧ ∀ γ ∈ Λ, ∃ δ ∈ Δ, γ * δ⁻¹ ∈ Γ := by
  have := Subgroup.index_ne_zero_iff_finite.1 h
  refine ⟨Set.range fun q : Λ ⧸ Γ.subgroupOf Λ => (q.out⁻¹).1, Set.finite_range _,
    Set.range_subset_iff.2 fun q => (q.out⁻¹).2, fun γ a => ⟨_, ⟨QuotientGroup.mk ⟨γ, a⟩⁻¹, rfl⟩, ?_⟩⟩
  simpa [Subgroup.mem_subgroupOf] using
    QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk (s := Γ.subgroupOf Λ) ⟨γ, a⟩⁻¹)).symm

variable (cn : w731612)
include cn
theorem w692588 (h : w379299 D g) (hy : y ∈ D.X) : D.w825404 (g.map ofReal) y ≠ 0 ∧
    ∀ G, D.w825404 (G * g.map ofReal) y = D.w825404 G (g *ᵥ y) * D.w825404 (g.map ofReal) y :=
  ((cn D).1 _ (w964983.G.w379299.c h) y hy _ (((cn D).2.1 g h).2 y hy)).imp_right And.left

theorem w736954 (g' : w427199 D.n ℝ) (h : w379299 D g) (hy : y ∈ D.X) : v276258 D g k (v276258 D g' k f) y = v276258 D (g' * g) k f y := by
  unfold v276258
  rw [mulVec_mulVec, div_div, ← mul_pow, ← (w692588 cn h hy).2]
  exact congrArg (_ / D.w825404 · y ^ k) (Matrix.map_mul (f := ofRealHom)).symm

theorem w944984 (hy : y ∈ D.X) : v276258 D 1 k f y = f y := by
  unfold v276258
  rw [one_mulVec, Matrix.map_one _ ofReal_zero ofReal_one, w827375 cn hy, one_pow, div_one]

theorem w719392 (hc : Lie.w725101) (ce : Lie.w264051) (c : w122178 D) (h : w379299 D g) (m : f ∈ D.w414667) : v276258 D g k f ∈ D.w414667 :=
  w887782 (w342029 hc ce c h ((w902096 D).mul_mem m ((w902096 D).pow_mem (w006277 cn (g⁻¹.map ofReal)) k))) fun y hy => by
    have e := (w692588 cn h hy).2 (g⁻¹.map ofReal)
    rw [show g⁻¹.map ofReal * g.map ofReal = 1 from w964983.G.w665366 (nonsing_inv_mul g h.1.1), w827375 cn hy] at e
    unfold v276258
    rw [div_eq_mul_inv, ← inv_pow, ← eq_inv_of_mul_eq_one_left e.symm]; rfl

theorem w818455 (h : γ ∈ D.w499190 M) : w379299 D (w656176 ℝ γ) := (cn D).2.2.1 γ (v783488.w851393.w206181 h)

theorem w056069 (β : w473129 D.n) (h : γ ∈ D.w499190 M) (hy : y ∈ D.X) : w964983.v276258 D γ k (w964983.v276258 D β k f) y = w964983.v276258 D (β * γ) k f y := by
  rw [w081364, w081364, w081364, w736954 cn _ (w818455 cn h) hy, w283727]

theorem w329596 (h : w379299 D (w656176 ℝ γ)) : w323984 D.L D.y₀ γ :=
  have mp : ∀ y : w295602 D.n ℤ, (ad D.L ℤ y).map (Int.castRingHom ℝ) = ad D.L ℝ fun i => y i := fun y =>
    Matrix.ext fun _ _ => by simp [ad, Matrix.sum_apply, -zsmul_eq_mul]
  ⟨fun x => Matrix.map_injective (f := Int.castRingHom ℝ) Int.cast_injective (Matrix.map_mul.trans ((congrArg _ (mp x)).trans
    ((h.1.2 _).trans ((congrArg (· * _) ((congrArg (ad D.L ℝ) (funext fun i =>
      ((Int.castRingHom ℝ).map_mulVec γ.1 x i).symm)).trans (mp _).symm)).trans Matrix.map_mul.symm)))),
    (Set.image_subset_iff.2 h.2).antisymm fun y hy => ⟨_, ((cn D).2.1 _ h).1.2 y hy,
      (mulVec_mulVec _ _ _).trans (by rw [mul_nonsing_inv _ h.1.1, one_mulVec])⟩⟩

theorem conj (lv : F.w249175) {g : w427199 D.n ℚ} (h : D.v463352 D g) : ∃ d, 0 < d ∧ ∀ M, ∀ β ∈ D.w499190 (M * d), ∃ β' ∈ D.w499190 M,
    w656176 ℝ β' * w343542 g = w343542 g * w656176 ℝ β := by
  have u := w903344 h
  have u' := mul_eq_one_comm.1 u
  refine ⟨g.den * g⁻¹.den, Nat.pos_of_ne_zero (mul_ne_zero g.den_ne_zero g⁻¹.den_ne_zero), fun M β b => ?_⟩
  have key : ∀ β ∈ D.w499190 (M * (g.den * g⁻¹.den)), ∃ T : w427199 D.n ℤ, w217210 M T 1 ∧
      (Int.castRingHom ℝ).mapMatrix T = w343542 g * w656176 ℝ β * w343542 g⁻¹ := fun β b => by
    choose S hS using (((lv D _).1 β).1 b).2
    refine ⟨1 + M • (g.num * of S * g⁻¹.num), fun i j => ⟨_, by rw [add_sub_cancel_left]; exact nsmul_eq_mul _ _⟩, ?_⟩
    rw [show w656176 ℝ β = 1 + ((M : ℝ) * (g.den * g⁻¹.den)) • (Int.castRingHom ℝ).mapMatrix (of S) from Matrix.ext fun i j =>
      (congrArg (Int.cast : ℤ → ℝ) (eq_add_of_sub_eq' (hS i j))).trans (by simp [one_apply]), map_add, map_one, map_nsmul,
      map_mul, map_mul, den, den, mul_add, add_mul, mul_one, u]
    simp only [smul_mul_assoc, mul_smul_comm]
    module
  obtain ⟨T, t1, t2⟩ := key β b
  obtain ⟨T', -, w823203⟩ := key _ (inv_mem b)
  have e : T * T' = 1 := Matrix.map_injective (f := Int.castRingHom ℝ) Int.cast_injective
    (show (Int.castRingHom ℝ).mapMatrix _ = (Int.castRingHom ℝ).mapMatrix 1 by
      rw [map_mul, t2, w823203, map_one]
      simp only [mul_assoc]
      rw [← mul_assoc (w343542 g⁻¹), u', one_mul, ← mul_assoc (w656176 ℝ β), (w619373 β).1, one_mul, u])
  exact ⟨⟨T, T', e, mul_eq_one_comm.1 e⟩, ((lv D M).1 _).2 ⟨w329596 cn ((congrArg (w379299 D) t2).mpr (w964983.G.w379299.mul (w964983.G.w379299.mul
    (w011259 h) (w818455 cn b)) (inv_eq_right_inv u ▸ ((cn D).2.1 _ (w011259 h)).1))), t1⟩,
    (congrArg (· * w343542 g) t2).trans (by simp only [mul_assoc, u', mul_one])⟩

end w581521.w240050.K
