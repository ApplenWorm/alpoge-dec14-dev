import P.M20730
set_option autoImplicit false

noncomputable section
namespace w810138.w994896
open Matrix Complex Filter Topology MeasureTheory UnitAddTorus
variable {d : Type} [Fintype d]

abbrev w716089 (d : Type) [Fintype d] : Measure (UnitAddTorus d) := Measure.pi fun _ => AddCircle.haarAddCircle
def v780494 (t : d → ℝ) : UnitAddTorus d := fun i => (t i : UnitAddCircle)
theorem w749688 : IsOpenQuotientMap (v780494 (d := d)) :=
  IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk
def w384715 (x : UnitAddTorus d) : d → ℝ := Function.surjInv w749688.surjective x
theorem w929338 (t : d → ℝ) : ∃ m : d → ℤ, v054026 (w384715 (v780494 t)) = v054026 t + w684624 m := by
  have h : v780494 (w384715 (v780494 t)) = v780494 t := Function.surjInv_eq _ _
  have : ∀ i, ∃ n : ℤ, w384715 (v780494 t) i = t i + n := fun i => by
    obtain ⟨n, hn⟩ := (QuotientAddGroup.eq.1 (congrFun h i).symm)
    exact ⟨n, by simp at hn; linarith⟩
  choose m hm using this
  exact ⟨m, by ext i; simp [v054026, hm, w252276]⟩
theorem w248590 (n : d → ℤ) (t : d → ℝ) : mFourier n (v780494 t) = ex (w684624 n ⬝ᵥ v054026 t) := by
  simp only [mFourier, v780494, ContinuousMap.coe_mk, fourier_coe_apply, ex, dotProduct, Finset.mul_sum, exp_sum]
  congr 1; ext i; congr 1; simp [w252276, v054026, mul_assoc]

def w949109 (G : (d → ℂ) → ℂ) : Prop := ∀ z m, G (z + w684624 m) = G z
def hat (G : (d → ℂ) → ℂ) (w : d → ℂ) (x : UnitAddTorus d) : ℂ := G (w + v054026 (w384715 x))
def v588094 (G : (d → ℂ) → ℂ) (w : d → ℂ) : ℂ := ∫ x, hat G w x ∂w716089 d
variable {G : (d → ℂ) → ℂ}
theorem w825647 (hp : w949109 G) (w : d → ℂ) (t : d → ℝ) : hat G w (v780494 t) = G (w + v054026 t) := by
  obtain ⟨m, hm⟩ := w929338 t
  rw [hat, hm, ← add_assoc, hp]
theorem w950236 (hc : Continuous G) (hp : w949109 G) : Continuous fun p : (d → ℂ) × UnitAddTorus d => hat G p.1 p.2 := by
  rw [← (IsOpenQuotientMap.id.prodMap w749688).continuous_comp_iff]
  simp only [Function.comp_def, Prod.map, id, w825647 hp]
  unfold v054026; fun_prop
theorem w998095 (hc : Continuous G) (hp : w949109 G) (w : d → ℂ) : Integrable (hat G w) (w716089 d) :=
  ((w950236 hc hp).comp (Continuous.prodMk_right w)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
theorem w423452 (hp : w949109 G) {w : d → ℂ} (hw : w492462 w) : v588094 G w = v588094 G 0 := by
  rw [v588094, v588094, ← integral_add_right_eq_self (hat G 0) (v780494 fun i => (w i).re)]
  congr 1; ext x
  obtain ⟨t, rfl⟩ := w749688.surjective x
  have : v780494 t + (v780494 fun i => (w i).re) = v780494 (t + fun i => (w i).re) := by ext i; simp [v780494]
  rw [this, w825647 hp, w825647 hp]; congr 1
  ext i; apply Complex.ext <;> simp [v054026, hw i, add_comm]
theorem w555898 (he : w932335 G) (hp : w949109 G) (p q : d → ℂ) : Differentiable ℂ fun ζ : ℂ => v588094 G (p + ζ • q) := by
  intro w183258
  let F : UnitAddTorus d → ℂ → ℂ := fun x ζ => hat G (p + ζ • q) x
  have hF : Continuous F.uncurry :=
    (w950236 he.1 hp).comp (f := fun z : UnitAddTorus d × ℂ => (p + z.2 • q, z.1)) (by fun_prop)
  have hd : ∀ x, Differentiable ℂ (F x) := fun x => by
    simpa only [F, hat, add_right_comm p] using he.2 (p + v054026 (w384715 x)) q
  obtain ⟨C, hC⟩ := (isCompact_univ.prod (isCompact_closedBall w183258 2)).exists_bound_of_continuousOn hF.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := w716089 d) (F := fun ζ x => F x ζ)
    (F' := fun ζ x => deriv (F x) ζ) (bound := fun _ => C / 1) (Metric.ball_mem_nhds w183258 one_pos)
    (Eventually.of_forall fun ζ => (w998095 he.1 hp _).1) (w998095 he.1 hp _)
    ((measurable_deriv_with_param hF).comp (measurable_prodMk_right)).aestronglyMeasurable
    (Eventually.of_forall fun x ζ hζ => ?_) (integrable_const _)
    (Eventually.of_forall fun x ζ _ => (hd x ζ).hasDerivAt)).2.differentiableAt
  refine norm_deriv_le_of_forall_mem_sphere_norm_le one_pos (hd x).diffContOnCl fun z hz => hC (x, z) ⟨trivial, ?_⟩
  have := dist_triangle z ζ w183258
  rw [Metric.mem_sphere] at hz
  rw [Metric.mem_ball] at hζ
  rw [Metric.mem_closedBall]; linarith
theorem w403114 (he : w932335 G) (hp : w949109 G) (w : d → ℂ) : v588094 G w = v588094 G 0 := by
  have := w039570 ((w555898 he hp (v054026 fun i => (w i).re) (v054026 fun i => (w i).im)).sub_const (v588094 G 0))
    (fun x => sub_eq_zero.2 (w423452 hp fun i => by simp [v054026])) I
  convert sub_eq_zero.1 this using 2
  ext i; apply Complex.ext <;> simp [v054026]
theorem w415531 (he : w932335 G) (hp : w949109 G)
    (H : ∀ n : d → ℤ, ∃ (c : ℂ) (w : d → ℂ), ∀ z, ex (w684624 n ⬝ᵥ z) * G z = c * G (w + z)) (h0 : v588094 G 0 = 0) (z : d → ℂ) :
    G z = 0 := by
  refine he.w710857 (fun y hy => ?_) z
  let f : C(UnitAddTorus d, ℂ) := ⟨hat G 0, (w950236 he.1 hp).comp (Continuous.prodMk_right 0)⟩
  have hc : mFourierCoeff f = 0 := by
    ext n
    obtain ⟨c, w, h⟩ := H (-n)
    have : mFourierCoeff f n = ∫ x, c * hat G w x ∂w716089 d := by
      change ∫ x, mFourier (-n) x • hat G 0 x ∂w716089 d = _
      congr 1; ext x
      obtain ⟨t, rfl⟩ := w749688.surjective x
      rw [w248590, w825647 hp, w825647 hp, zero_add, smul_eq_mul, h]
    rw [this, integral_const_mul]
    change c * v588094 G w = 0
    rw [w403114 he hp, h0, mul_zero]
  have hs := hasSum_mFourier_series_of_summable (f := f) (by rw [hc]; exact summable_zero)
  simp only [hc, Pi.zero_apply, zero_smul] at hs
  have : hat G 0 (v780494 fun i => (y i).re) = 0 := DFunLike.congr_fun (hs.unique hasSum_zero) _
  rwa [w825647 hp, zero_add, ← hy.eq] at this
theorem w020096 {Ξ : Type} [DecidableEq d] {b : Ξ → ℂ} (hb : Summable fun ξ => ‖b ξ‖) (n : Ξ → d → ℤ)
    (h : ∀ t : d → ℝ, ∑' ξ, b ξ * ex (w684624 (n ξ) ⬝ᵥ v054026 t) = 0) (n₀ : d → ℤ) :
    HasSum (fun ξ => if n₀ = n ξ then b ξ else 0) 0 := by
  have h1 : Summable fun ξ => b ξ • mFourier (n ξ) :=
    Summable.of_norm (by simpa only [norm_smul, mFourier_norm, mul_one] using hb)
  have h2 : ∑' ξ, b ξ • mFourier (n ξ) = 0 := by
    ext x
    obtain ⟨t, rfl⟩ := w749688.surjective x
    rw [← ContinuousMap.tsum_apply h1]
    simpa [w248590] using h t
  have h3 := (h2 ▸ h1.hasSum).mapL ((innerSL ℂ (ContinuousMap.toLp (E := ℂ) 2 (w716089 d) ℂ (mFourier n₀))).comp
    (ContinuousMap.toLp (E := ℂ) 2 (w716089 d) ℂ))
  rw [map_zero] at h3
  refine (funext fun ξ => ?_ : (fun ξ => if n₀ = n ξ then b ξ else 0) = _) ▸ h3
  have := orthonormal_iff_ite.1 (orthonormal_mFourier (d := d)) n₀ (n ξ)
  rw [map_smul, smul_eq_mul]
  change _ = b ξ * inner ℂ (mFourierLp 2 n₀) (mFourierLp 2 (n ξ))
  rw [this]; simp

end w810138.w994896
