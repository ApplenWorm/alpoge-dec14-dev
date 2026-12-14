import P.M20186
import P.M57200
import P.M88500

set_option autoImplicit false
noncomputable section
namespace w581521.w964983.P
open Matrix Complex Filter Topology Metric w174642.B
open w581521.v783488 (w122178 w832119)
variable {D : w063846} {f f' : w295602 D.n ℝ → ℂ} {y : w295602 D.n ℝ} {γ δ : w473129 D.n}

theorem v207317 (y : w295602 D.n ℝ) : 1 ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg y)
theorem w887782 (h : f ∈ D.w414667) (e : ∀ y ∈ D.X, f' y = f y) : f' ∈ D.w414667 :=
  let ⟨⟨φ, a, b⟩, C, k, c⟩ := h
  ⟨⟨φ, a, fun y hy => (e y hy).trans (b y hy)⟩, C, k, fun y hy => e y hy ▸ c y hy⟩
theorem w065635 (h : D.w750543 f) (h' : D.w750543 f') (z : ∀ y ∈ D.X, f' y ≠ 0) (k : ℕ) : D.w750543 fun y => f y / f' y ^ k :=
  let ⟨φ, a, b⟩ := h; let ⟨ψ, a', b'⟩ := h'
  ⟨fun ξ => φ ξ * (ψ ξ ^ k)⁻¹, a.mul ((a'.pow k).inv (by rintro _ ⟨y, hy, rfl⟩; exact pow_ne_zero k (b' y hy ▸ z y hy))),
    fun y hy => by simp only [b y hy, b' y hy, div_eq_mul_inv]⟩
theorem w854739 {ι : Type} {F : ι → w295602 D.n ℝ → ℂ} (h : ∀ i, D.w750543 (F i)) (s : Finset ι) : D.w750543 fun y => ∑ i ∈ s, F i y := by
  choose φ a b using h
  exact ⟨fun ξ => ∑ i ∈ s, φ i ξ, DifferentiableOn.fun_sum fun i _ => a i,
    fun y hy => Finset.sum_congr rfl fun i _ => b i y hy⟩

variable (D) in
def w902096 : Subalgebra ℂ (w295602 D.n ℝ → ℂ) where
  carrier := D.w414667
  mul_mem' := fun {f f'} ⟨⟨φ, a, b⟩, C, k, c⟩ ⟨⟨φ', a', b'⟩, C', k', c'⟩ =>
    ⟨⟨φ * φ', a.mul a', fun y hy => congrArg₂ (· * ·) (b y hy) (b' y hy)⟩, C * C', k + k', fun y hy => by
      rw [Pi.mul_apply, norm_mul, pow_add, mul_mul_mul_comm]
      exact mul_le_mul (c y hy) (c' y hy) (norm_nonneg _) ((norm_nonneg _).trans (c y hy))⟩
  add_mem' := fun {f f'} ⟨⟨φ, a, b⟩, C, k, c⟩ ⟨⟨φ', a', b'⟩, C', k', c'⟩ =>
    ⟨⟨φ + φ', a.add a', fun y hy => congrArg₂ (· + ·) (b y hy) (b' y hy)⟩, |C| + |C'|, k + k', fun y hy => by
      rw [add_mul]
      exact norm_add_le_of_le ((c y hy).trans (mul_le_mul (le_abs_self C) (pow_le_pow_right₀ (v207317 y) le_self_add)
        (by positivity) (abs_nonneg _))) ((c' y hy).trans (mul_le_mul (le_abs_self C')
          (pow_le_pow_right₀ (v207317 y) le_add_self) (by positivity) (abs_nonneg _)))⟩
  algebraMap_mem' := fun r => ⟨⟨fun _ => r, differentiableOn_const r, fun _ _ => rfl⟩, ‖r‖, 0, fun _ _ => by simp⟩

def w936480 (F : w295602 D.n ℝ → w427199 D.n ℂ) : Prop := ∀ i j, (fun y => F y i j) ∈ w902096 D
section
variable {F F' : w295602 D.n ℝ → w427199 D.n ℂ}
theorem w473002 {ι : Type} (s : Finset ι) {u : ι → w295602 D.n ℝ → ℂ} (h : ∀ i, u i ∈ w902096 D) : (fun y => ∑ i ∈ s, u i y) ∈ w902096 D :=
  Finset.sum_fn s u ▸ sum_mem fun i _ => h i
theorem w936480.const (A : w427199 D.n ℂ) : w936480 fun _ => A := fun i j => (w902096 D).algebraMap_mem (A i j)
theorem w936480.add (h : w936480 F) (h' : w936480 F') : w936480 fun y => F y + F' y := fun i j => add_mem (h i j) (h' i j)
theorem w936480.smul (h : w936480 F) (c : ℂ) : w936480 fun y => c • F y := fun i j => (w902096 D).smul_mem (h i j) c
theorem w936480.mul (h : w936480 F) (h' : w936480 F') : w936480 fun y => F y * F' y := fun i j =>
  w473002 Finset.univ fun k => mul_mem (h i k) (h' k j)
theorem w936480.det (h : w936480 F) : (fun y => (F y).det) ∈ w902096 D := by
  simp only [det_apply']
  exact w473002 _ fun σ => mul_mem ((w902096 D).algebraMap_mem _)
    (Finset.prod_fn Finset.univ (fun i y => F y (σ i) i) ▸ prod_mem fun i _ => h _ _)
end

theorem w733708 (c : w122178 D) : D.w750543 f ↔ DifferentiableOn ℂ (fun v => f (c.pt v)) c.Ω := by
  refine ⟨fun ⟨φ, a, b⟩ => ?_, fun h => ?_⟩
  · have e : ∀ v ∈ c.Ω, D.co D.y₀ (c.pt v) = c.B *ᵥ v := fun v w573381 => by
      rw [← (c.bij.2 _ (c.bij.1 v w573381).1).2.2, (c.bij.1 v w573381).2]
    exact (a.comp c.B.mulVecLin.toContinuousLinearMap.differentiableOn fun v w573381 => ⟨_, (c.bij.1 v w573381).1, e v w573381⟩).congr
      fun v w573381 => (b _ (c.bij.1 v w573381).1).trans (congrArg φ (e v w573381))
  · obtain ⟨l, e⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
    have e' : ∀ y ∈ D.X, l (D.co D.y₀ y) = c.cd y := fun y hy => by
      rw [← (c.bij.2 y hy).2.2]; exact LinearMap.congr_fun e _
    exact ⟨fun ξ => f (c.pt (l ξ)), h.comp l.toContinuousLinearMap.differentiableOn (by
      rintro _ ⟨y, hy, rfl⟩; exact (e' y hy).symm ▸ (c.bij.2 y hy).1), fun y hy => by simp only [e' y hy, (c.bij.2 y hy).2.1]⟩
theorem w054161 (c : w122178 D) (h : D.w750543 f) : ContinuousOn f D.X :=
  ((((w733708 c).1 h).continuousOn.comp c.w464246.2 fun y hy => (c.bij.2 y hy).1)).congr
    fun y hy => congrArg f (c.bij.2 y hy).2.1.symm
theorem w305471 (c : w122178 D) {v : Fin c.N → ℂ} (w573381 : v ∈ c.Ω) : ∃ r > 0, ball v r ⊆ c.Ω ∧ ∃ K ⊆ D.X, IsCompact K ∧
    ball v r ⊆ c.pt ⁻¹' K := by
  obtain ⟨r, p, s⟩ := nhds_basis_closedBall.mem_iff.1 (c.op.1.mem_nhds w573381)
  exact ⟨r, p, ball_subset_closedBall.trans s, _, by rintro _ ⟨w, h, rfl⟩; exact (c.bij.1 w (s h)).1,
    (isCompact_closedBall v r).image_of_continuousOn (c.w464246.1.continuousOn.mono s),
    fun w h => ⟨w, ball_subset_closedBall h, rfl⟩⟩
theorem w112587 (c : w122178 D) {ι : Type} {l : Filter ι} [l.NeBot] {F : ι → w295602 D.n ℝ → ℂ} (h : ∀ i, D.w750543 (F i))
    (u : ∀ K ⊆ D.X, IsCompact K → TendstoUniformlyOn F f l K) : D.w750543 f := (w733708 c).2 fun v w573381 => by
  obtain ⟨r, p, s, K, w456038, w475049, w303567⟩ := w305471 c w573381
  have t := ((u K w456038 w475049).comp c.pt).mono w303567
  have d := fun i => ((w733708 c).1 (h i)).mono s
  exact (w174642.w247140.w124559 p (t.continuousOn (Frequently.of_forall fun i => (d i).continuousOn)) fun x hx j =>
    ((t.comp (Function.update x j)).mono fun w hw => w174642.w247140.w215508 hx hw).tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun i => w174642.w247140.v532100 (d i) hx j) isOpen_ball).differentiableAt.differentiableWithinAt

theorem w893910 (h : w323984 D.L D.y₀ γ) (hy : y ∈ D.X) : v089970 γ y ∈ D.X := h.2.subset ⟨y, hy, rfl⟩
theorem w963817 (γ δ : w473129 D.n) (y : w295602 D.n ℝ) : v089970 (γ * δ) y = v089970 γ (v089970 δ y) :=
  (congrArg (· *ᵥ y) (w283727 γ δ)).trans (mulVec_mulVec _ _ _).symm
theorem v834731 (y : w295602 D.n ℝ) : v089970 (1 : w473129 D.n) y = y := (congrArg (· *ᵥ y) w533388).trans (one_mulVec y)
theorem w099627 (γ δ : w473129 D.n) : v930430 D (γ * δ) = v930430 D γ * v930430 D δ := w283727 γ δ
theorem w736802 (c : w122178 D) (h : w323984 D.L D.y₀ γ) (m : f ∈ D.w414667) : (fun y => f (v089970 γ y)) ∈ D.w414667 := by
  obtain ⟨a, C, k, b⟩ := m
  have mm := fun v (w573381 : v ∈ c.Ω) => c.bij.2 _ (w893910 h (c.bij.1 v w573381).1)
  obtain ⟨A, p, e⟩ := (w656176 ℝ γ).mulVecLin.toContinuousLinearMap.bound
  refine ⟨(w733708 c).2 ((((w733708 c).1 a).comp (c.w499379 γ h).differentiableOn fun v w573381 => (mm v w573381).1).congr
    fun v w573381 => congrArg f (mm v w573381).2.1.symm), |C| * (1 + A) ^ k, k, fun y hy => (b _ (w893910 h hy)).trans ?_⟩
  have : ‖v089970 γ y‖ ≤ A * ‖y‖ := e y
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y]) k) (by positivity)
    (abs_nonneg C)

variable (cn : w731612)
include cn
theorem w597002 : w936480 (E D) := by
  obtain ⟨C, c, h, -⟩ := (cn D).2.2.2.2
  have a : w936480 fun y => ad D.L ℂ (D.co D.y₀ y) := fun p q => by
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact w473002 _ fun i => mul_mem (a := fun y => D.co D.y₀ y i) ⟨⟨fun ξ => ξ i, (differentiable_apply i).differentiableOn,
      fun _ _ => rfl⟩, C, 0, fun y hy => by
        rw [pow_zero, mul_one]; exact (norm_le_pi_norm _ i).trans (h y hy).2.2.2.2⟩ ((w902096 D).algebraMap_mem _)
  have := ((w936480.const 1).add a).add ((a.mul a).smul 2⁻¹)
  simp only [← sq] at this
  exact this
theorem w006277 (g : w427199 D.n ℂ) : D.w825404 g ∈ D.w414667 :=
  ((((w936480.const _).mul (w597002 cn)).mul (w936480.const _)).add (w936480.const _)).det
theorem w733844 (h : w323984 D.L D.y₀ γ) (hy : y ∈ D.X) : D.w825404 (v930430 D γ) y ≠ 0 ∧
    (∀ g, D.w825404 (g * v930430 D γ) y = D.w825404 g (v089970 γ y) * D.w825404 (v930430 D γ) y) ∧
      v376252 D (v089970 γ y) * ‖D.w825404 (v930430 D γ) y‖ ^ 2 = v376252 D y := by
  obtain ⟨a, b, c⟩ := (cn D).1 _ (w611667 h).1 y hy _ ((w611667 h).2.2 y hy)
  rw [show (v930430 D γ).map star = v930430 D γ from Matrix.ext fun _ _ => star_intCast _,
    nonsing_inv_mul_cancel_right _ _ (w611667 h).1.1] at c
  exact ⟨a, b, c⟩
theorem w827375 (hy : y ∈ D.X) : D.w825404 1 y = 1 := by
  obtain ⟨a, b, -⟩ := (cn D).1 1 ⟨by simp, by simp⟩ y hy y ⟨hy, by simp⟩
  exact mul_left_cancel₀ a (by rw [← b, mul_one, mul_one])

theorem w042690 (w130284 : w832119) (lv : F.w249175) : w388141 := fun D => by
  obtain ⟨c, -⟩ := w130284 D
  have m : ∀ γ k f, w323984 D.L D.y₀ γ → f ∈ D.w414667 → v276258 D γ k f ∈ D.w414667 := fun γ k f h m =>
    w887782 (w736802 c h ((w902096 D).mul_mem m ((w902096 D).pow_mem (w006277 cn (v930430 D γ⁻¹)) k))) fun y hy => by
      have e := (w733844 cn h hy).2.1 (v930430 D γ⁻¹)
      rw [show v930430 D γ⁻¹ * v930430 D γ = 1 from (w619373 γ).2, w827375 cn hy] at e
      rw [v276258, div_eq_mul_inv, ← inv_pow, ← eq_inv_of_mul_eq_one_left e.symm]; rfl
  refine ⟨⟨w902096 D, fun _ => Iff.rfl⟩, w006277 cn, fun γ k f h => ⟨m γ k f h, fun M a => ⟨m γ k f h a.1, fun δ b y hy => ?_⟩,
    fun ⟨C, a⟩ => ⟨C, fun y hy => le_of_eq_of_le ?_ (a _ (w893910 h hy))⟩⟩⟩
  · obtain ⟨w747348, w583709⟩ := ((lv D M).1 δ).1 b
    have i := fun β hβ => ((lv D 1).1 β).2 ⟨hβ, fun _ _ => one_dvd _⟩
    have e := a.2 (γ * δ * γ⁻¹) (((lv D M).1 _).2 ⟨(((lv D 1).1 _).1 (mul_mem (mul_mem (i γ h) (i δ w747348)) (inv_mem (i γ h)))).1,
      fun p q => by
        rw [show (γ * δ * γ⁻¹).1 - 1 = γ.1 * (δ.1 - 1) * γ⁻¹.1 by rw [mul_sub, sub_mul, mul_one, Units.mul_inv]; rfl]
        simp only [Matrix.mul_apply]
        exact Finset.dvd_sum fun r _ => (Finset.dvd_sum fun s _ => (w583709 s r).mul_left _).mul_right _⟩) _ (w893910 h hy)
    have e1 := (w733844 cn h hy).2.1 (v930430 D (γ * δ * γ⁻¹))
    rw [← w099627, inv_mul_cancel_right, w099627, (w733844 cn w747348 hy).2.1] at e1
    rw [← w963817, inv_mul_cancel_right, w963817, ← v930430] at e
    rw [v276258, v276258, e, ← v930430, ← mul_div_assoc, div_eq_div_iff (pow_ne_zero _ (w733844 cn h (w893910 w747348 hy)).1)
      (pow_ne_zero _ (w733844 cn h hy).1), mul_right_comm, ← mul_pow, ← e1, mul_pow]
    ring
  · have := norm_ne_zero_iff.2 (w733844 cn h hy).1
    rw [v276258, norm_div, norm_pow, ← (w733844 cn h hy).2.2]
    field_simp
    ring

end w581521.w964983.P
