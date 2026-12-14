import P.M98206
import P.M05632
import P.M58490
import P.M02552
import P.M57335
import P.M06798

set_option linter.unusedSectionVars false
open Module Matrix w242173.K w123946 w217432
noncomputable section
namespace w357067.K.w196953

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem w946815 (u : v071449 g) : (w942729 u).IsSymm := IsSymm.ext fun i j => by simp [w942729, Sym2.eq_swap]

theorem w900490 {u : v071449 g} : w421579 (w942729 u) ↔ ∀ x : Fin g → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (w942729 u).map Complex.im *ᵥ x :=
  ⟨fun h x hx => by simpa using h.2.dotProduct_mulVec_pos hx, fun h => ⟨w946815 u,
    .of_dotProduct_mulVec_pos (IsHermitian.ext fun i j => by simp [w942729, Sym2.eq_swap]) fun x hx => by
      simpa using h x hx⟩⟩

theorem w939275 (i j : Fin g) : Differentiable ℂ fun u : v071449 g => w942729 u i j := by
  simp only [w942729, of_apply]; fun_prop

theorem w632423 (h : Ω.IsSymm) (c : ℂ) : ∃ u : v071449 g, u.1 = c ∧ w942729 u = Ω :=
  ⟨(c, Sym2.lift ⟨fun i j => Ω i j, fun i j => (h.apply i j).symm⟩), rfl, by ext i j; simp [w942729]⟩

theorem w562665 : IsOpen {u : v071449 g | w421579 (w942729 u)} ∧ IsPreconnected {u : v071449 g | w421579 (w942729 u)} ∧
    {u : v071449 g | w421579 (w942729 u)}.Nonempty := by
  refine ⟨isOpen_iff_mem_nhds.2 fun u hu => ?_, Convex.isPreconnected fun u hu v w573381 a b a0 w277002 w085426 => ?_, ?_⟩
  · obtain ⟨c, c0, hc⟩ := w054802 hu.2
    have h1 : ∀ᶠ x in nhds u, ∀ i j, |((w942729 x).map Complex.im - (w942729 u).map Complex.im) i j| ≤ c / 2 := by
      simp only [Filter.eventually_all]
      intro i j
      have := Metric.tendsto_nhds.1
        ((Complex.continuous_im.comp (w939275 i j).continuous).tendsto u) (c / 2) (by positivity)
      filter_upwards [this] with x hx
      exact le_of_lt (by simpa [Real.dist_eq] using hx)
    filter_upwards [h1] with v w573381
    refine w900490.2 fun x hx => ?_
    have h2 : |x ⬝ᵥ ((w942729 v).map Complex.im - (w942729 u).map Complex.im) *ᵥ x| ≤ c / 2 * (∑ i, |x i|) * ∑ i, |x i| := by
      refine w695008 _ _ fun i => ?_
      change |((w942729 v).map Complex.im - (w942729 u).map Complex.im) i ⬝ᵥ x| ≤ _
      rw [dotProduct_comm]
      exact w695008 _ _ fun j => w573381 i j
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    have s : 0 < ∑ i, |x i| := (abs_pos.2 hi).trans_le
      (Finset.single_le_sum (f := fun i => |x i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    rw [sub_mulVec, dotProduct_sub] at h2
    have := hc x
    have := mul_pos c0 (mul_pos s s)
    nlinarith [neg_abs_le (x ⬝ᵥ (w942729 v).map Complex.im *ᵥ x - x ⬝ᵥ (w942729 u).map Complex.im *ᵥ x)]
  · refine w900490.2 fun x hx => ?_
    have e : (w942729 (a • u + b • v)).map Complex.im = a • (w942729 u).map Complex.im + b • (w942729 v).map Complex.im := by
      ext i j; simp [w942729]
    have h1 := w900490.1 hu x hx
    have h2 := w900490.1 w573381 x hx
    rw [e, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul]
    rcases a0.eq_or_lt with rfl | a1
    · obtain rfl : b = 1 := by linarith
      simpa using h2
    · positivity
  · obtain ⟨u, -, hu⟩ := w632423 (Ω := diagonal fun _ : Fin g => Complex.I) (isSymm_diagonal _) 0
    refine ⟨u, w946815 u, ?_⟩
    rw [hu, diagonal_map (by simp)]
    simpa using PosDef.one

theorem w803734 : v990159 r '' {u : v071449 g | w421579 (w942729 u)} = w620957 g r := by
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, _, hu, Complex.exp_ne_zero _, rfl⟩
  · rintro ⟨W, c, h, c0, rfl⟩
    obtain ⟨u, h1, rfl⟩ := w632423 h.1 (Complex.log c)
    exact ⟨u, h, by rw [v990159, h1, Complex.exp_log c0]⟩

theorem w422896 : AnalyticOnNhd ℂ (v990159 r) {u : v071449 g | w421579 (w942729 u)} := by
  rw [analyticOnNhd_pi_iff]
  intro b
  have hp : ∀ i, Differentiable ℂ fun u : v071449 g => w443008 (w942729 u) (v382633 (w837989 b)) i := by
    intro i
    simp only [w443008, dotProduct, mulVec, Pi.add_apply]
    exact (Differentiable.fun_sum fun j _ => (w939275 i j).mul_const _).add_const _
  simp only [v990159, w733006, w385834, Pi.smul_apply, smul_eq_mul]
  refine AnalyticOnNhd.mul (w605986 w562665.1 (by fun_prop))
    (AnalyticOnNhd.mul (w605986 w562665.1 ?_) (w453199 w562665.1
      (fun i j => (w939275 i j).differentiableOn) (differentiable_pi.2 hp).differentiableOn fun _ h => h))
  refine w617999.comp_differentiableOn ?_
  simp only [dotProduct]
  exact (Differentiable.fun_sum fun i _ => (hp i).const_mul _).differentiableOn

theorem w155658 {m : ℕ} (b : w529675 (Fin g) m) : m • w837989 b ∈ w829584 (Fin g) := by
  refine w448538.2 ⟨(fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ)), ?_⟩
  ext i
  · have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (b.1 i).pos.ne'
    simp [w837989, w446404]; field_simp
  · have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (b.1 i).pos.ne'
    simp [w837989, w446404]; field_simp

theorem w165349 {θ : ℂ → w811617 (Fin g) → ℂ} (t : ∀ᶠ s in nhds 0, w392597 (fun t : ℚ => ex t) (θ s)) {j : ℕ}
    (h : ∀ a, 2 ^ (j + 2) • a ∈ w829584 _ → HasDerivAt (θ · a) 0 0) {x e : w811617 (Fin g)} (hx : 2 ^ (j + 3) • x ∈ w829584 _)
    (he : 2 • e ∈ w829584 _) : HasDerivAt (fun s => θ s x * θ s (x + e) ^ 3) 0 0 := by
  let a : Fin 4 → w811617 (Fin g) := ![(2 : ℚ) • x + (3 / 2 : ℚ) • e, (1 / 2 : ℚ) • e, (1 / 2 : ℚ) • e, (1 / 2 : ℚ) • e]
  have m : ∀ i (b : w529675 (Fin g) 2), 2 ^ (j + 2) • (a i + w837989 b) ∈ w829584 _ := fun i b => by
    have w456038 : 2 ^ (j + 2) • w837989 b ∈ w829584 _ := by
      rw [pow_succ, mul_smul]; exact nsmul_mem (w155658 b) _
    have w475049 : 2 ^ (j + 2) • (1 / 2 : ℚ) • e ∈ w829584 _ := by
      convert nsmul_mem he (2 ^ j) using 1
      simp only [← Nat.cast_smul_eq_nsmul ℚ]; push_cast; module
    rw [smul_add]
    refine add_mem ?_ w456038
    fin_cases i
    · convert add_mem hx (nsmul_mem w475049 3) using 1
      simp only [← Nat.cast_smul_eq_nsmul ℚ, a]; simp; module
    all_goals exact w475049
  have d : HasDerivAt (fun s => ((2 : ℂ) ^ g)⁻¹ * ∑ b : w529675 (Fin g) 2, ex (w419095 (w837989 b) (∑ j, a j) : ℚ) *
      ∏ i, θ s (a i + w837989 b)) 0 0 := by
    have := (HasDerivAt.fun_sum (u := Finset.univ) fun (b : w529675 (Fin g) 2) _ =>
      (HasDerivAt.fun_finsetProd (u := Finset.univ) fun i _ => h _ (m i b)).const_mul
        (ex (w419095 (w837989 b) (∑ j, a j) : ℚ))).const_mul ((2 : ℂ) ^ g)⁻¹
    simpa using this
  refine d.congr_of_eventuallyEq ?_
  filter_upwards [t] with s hs
  have e0 : a 0 - (2 : ℚ)⁻¹ • ∑ j, a j = x := by simp [a, Fin.sum_univ_four]; module
  have e1 : (1 / 2 : ℚ) • e - (2 : ℚ)⁻¹ • ∑ j, a j = -(x + e) := by simp [a, Fin.sum_univ_four]; module
  rw [← hs.w833144 a, Fin.prod_univ_four, e0]
  change _ = _ * (_ * (_ * θ s ((1 / 2 : ℚ) • e - _) * θ s ((1 / 2 : ℚ) • e - _) * θ s ((1 / 2 : ℚ) • e - _)))
  rw [e1, hs.w178655.even, Fintype.card_fin]
  field_simp

theorem v895432 {θ : ℂ → w811617 (Fin g) → ℂ} (t : ∀ᶠ s in nhds 0, w392597 (fun t : ℚ => ex t) (θ s))
    (p : w359708 2 (θ 0)) (a : ∀ a, DifferentiableAt ℂ (θ · a) 0)
    (h : ∀ a, 4 • a ∈ w829584 _ → deriv (θ · a) 0 = 0) : ∀ a, w157196 a → deriv (θ · a) 0 = 0 := by
  have key : ∀ (j : ℕ) x, 2 ^ (j + 2) • x ∈ w829584 _ → HasDerivAt (θ · x) 0 0 := by
    intro j
    induction j with
    | zero => exact fun x hx => (a x).hasDerivAt.congr_deriv (h x hx)
    | succ j ih =>
      intro x hx
      obtain ⟨e, he, ne⟩ := p x
      have hy : 2 ^ (j + 3) • (x + e) ∈ w829584 _ := by
        rw [smul_add, pow_succ 2 (j + 2), mul_smul _ _ e]
        exact add_mem hx (nsmul_mem he _)
      have d1 := w165349 t ih hy (e := 0) (by simp)
      have d2 := w165349 t ih hx he
      simp only [add_zero] at d1
      have u1 := (((a (x + e)).hasDerivAt.mul ((a (x + e)).hasDerivAt.fun_pow 3))).unique d1
      have w617143 : deriv (θ · (x + e)) 0 = 0 := by
        have : 4 * θ 0 (x + e) ^ 3 * deriv (θ · (x + e)) 0 = 0 := by refine Eq.trans ?_ u1; push_cast; ring
        simpa [ne] using this
      have w780697 := (((a x).hasDerivAt.mul ((a (x + e)).hasDerivAt.fun_pow 3))).unique d2
      have w020316 : deriv (θ · x) 0 = 0 := by simpa [w617143, ne] using w780697
      exact (a x).hasDerivAt.congr_deriv w020316
  rintro x ⟨j, hj⟩
  refine (key j x ?_).deriv
  rw [pow_add, mul_comm, mul_smul]
  exact nsmul_mem hj _

end w357067.K.w196953

end
