import P.M39829
import P.M03766
import P.M58304
import P.M35035

set_option autoImplicit false
noncomputable section
namespace w299695.w681898
open w810138 Matrix Complex MvPolynomial w299695.P Filter Topology
open w810138.w468798 (w541248 w612121 sym w624951 w901389)
variable {g M b : ℕ}

theorem w144295 {σ : Type} {P : MvPolynomial σ ℂ} {k : ℕ} (hP : P.IsHomogeneous k) (s : ℂ) (x : σ → ℂ) :
    eval (fun i => s * x i) P = s ^ k * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : ∑ i ∈ d.support, d i = k := by
    rw [← hP (mem_support_iff.1 hd)]
    simp [Finsupp.weight_apply, Finsupp.sum]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring

theorem w203377 {σ : Type} [Fintype σ] {P : MvPolynomial σ ℂ} {D : ℕ} {B : ℝ}
    (h : ∀ (t : σ → ℂ) (ρ : ℝ), 1 ≤ ρ → (∀ i, ‖t i‖ ≤ ρ) → ‖eval t P‖ ≤ B * ρ ^ D) : P.totalDegree ≤ D := by
  by_contra! hD
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt hD
  have h0 : P ≠ 0 := by rintro rfl; simp at hD
  obtain ⟨m, hm, e⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.2 h0) fun s => s.sum fun _ e => e
  refine mem_support_iff.1 hm ?_
  suffices homogeneousComponent P.totalDegree P = 0 by
    have := congrArg (fun P : MvPolynomial σ ℂ => P.coeff m) this
    simp only [coeff_homogeneousComponent] at this
    rw [if_pos (show m.degree = P.totalDegree from e.symm)] at this
    simpa using this
  refine MvPolynomial.funext fun t => ?_
  let F : ℝ → ℂ := fun y => ∑ i ∈ Finset.range (P.totalDegree + 1),
    (y : ℂ) ^ (P.totalDegree - i) * eval t (homogeneousComponent i P)
  have h1 : F 0 = eval t (homogeneousComponent P.totalDegree P) := by
    simp only [F]
    rw [Finset.sum_range_succ, Finset.sum_eq_zero fun i hi => by
      rw [ofReal_zero, zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.1 hi)), zero_mul]]
    simp
  have h2 : Tendsto (fun y => ‖F y‖) (𝓝[>] 0) (𝓝 ‖F 0‖) :=
    (show Continuous fun y => ‖F y‖ by fun_prop).continuousWithinAt
  have h3 : Tendsto (fun y : ℝ => B * (‖t‖ + 1) ^ D * y ^ (r + 1)) (𝓝[>] 0) (𝓝 (B * (‖t‖ + 1) ^ D * 0 ^ (r + 1))) :=
    (show Continuous fun y : ℝ => B * (‖t‖ + 1) ^ D * y ^ (r + 1) by fun_prop).continuousWithinAt
  have h4 := le_of_tendsto_of_tendsto h2 h3 (by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with y hy
    have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.1.ne'
    have e1 : F y = (y : ℂ) ^ P.totalDegree * eval (fun i => (y : ℂ)⁻¹ * t i) P := by
      rw [← congrArg (eval _) (sum_homogeneousComponent P), map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [w144295 (homogeneousComponent_isHomogeneous i P), ← mul_assoc, inv_pow,
        pow_sub₀ _ hy0 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
    have hy1 := hy.1
    have := h (fun i => (y : ℂ)⁻¹ * t i) (y⁻¹ * (‖t‖ + 1))
      (one_le_mul_of_one_le_of_one_le ((one_le_inv₀ hy.1).2 hy.2.le) (by simp)) fun i => by
        rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hy.1.le]
        gcongr
        linarith [norm_le_pi_norm t i]
    rw [e1, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hy.1.le, hr]
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq ?_
    rw [mul_pow, inv_pow]
    field_simp
    ring)
  rw [h1] at h4
  simpa using h4

theorem w448561 {κ : Type} [Fintype κ] (Z : Fin g → κ → ℂ) (w : κ → Fin g → ℂ) :
    (of fun i => ∑ d, Z i d • w d).det = ∑ e : Fin g → κ, (∏ i, Z i (e i)) * (of fun j a => w (e a) j).det := by
  refine ((detRowAlternating (n := Fin g) (R := ℂ)).toMultilinearMap.map_sum fun i d => Z i d • w d).trans
    (Finset.sum_congr rfl fun e _ => ?_)
  rw [MultilinearMap.map_smul_univ, ← det_transpose]
  rfl

abbrev U (g : ℕ) := ↥(Prod.fst ⁻¹' w583508 g : Set (w541248 g × ℂ))
def w580876 (M : ℕ) (x : w541248 g × ℂ) : w529675 g M ⊕ (Fin g → w529675 g M) → ℂ :=
  Sum.elim (fun c => exp x.2 * w814753 M (sym x.1) c) fun e => exp x.2 ^ (g + 2) * w113447 M e (sym x.1)
def Y (g M : ℕ) (a : w529675 g M ⊕ (Fin g → w529675 g M)) (x : U g) : ℂ := w580876 M x.1 a

theorem w302419 {σ X : Type} (z : σ → X → ℂ) (P : MvPolynomial σ ℂ) (x : X) : aeval z P x = eval (fun a => z a x) P :=
  comp_aeval_apply z (Pi.evalAlgHom ℂ (fun _ => ℂ) x) P
theorem w850467 {X : Type} {f : X → ℂ} (h : ∀ x, f x ≠ 0) : f ∈ nonZeroDivisors (X → ℂ) :=
  (Pi.isUnit_iff.2 fun x => (h x).isUnit).mem_nonZeroDivisors

theorem w340623 {E ν : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {s : Set E} (f : E → ν → ℂ) (ho : IsOpen s)
    (hc : IsPreconnected s) (hf : ∀ x ∈ s, ∀ a, AnalyticAt ℂ (f · a) x) (x₀ : s) :
    (RingHom.ker (aeval (fun a (x : s) => f x a) : MvPolynomial ν ℂ →ₐ[ℂ] _)).IsPrime := by
  have hk : ∀ P, P ∈ RingHom.ker (aeval (fun a (x : s) => f x a) : MvPolynomial ν ℂ →ₐ[ℂ] _) ↔
      ∀ x ∈ s, aeval (f x) P = 0 := fun P => by
    simp only [RingHom.mem_ker, funext_iff, w302419, Subtype.forall, aeval_eq_eval, Pi.zero_apply]
  refine ⟨fun h => ?_, fun {P Q} h => or_iff_not_imp_left.2 fun hP => ?_⟩
  · simpa using (hk 1).1 (h.ge Submodule.mem_top) _ x₀.2
  rw [hk] at h hP ⊢
  push Not at hP
  obtain ⟨x₁, h0, h1⟩ := hP
  have w464246 : ∀ R : MvPolynomial ν ℂ, AnalyticOnNhd ℂ (fun x => aeval (f x) R) s := fun R x hx =>
    .aeval_mvPolynomial (hf x hx) R
  refine (w464246 Q).eqOn_zero_of_preconnected_of_eventuallyEq_zero hc h0 ?_
  filter_upwards [(w464246 P x₁ h0).continuousAt.eventually_ne h1, ho.mem_nhds h0] with x h2 h3
  have := h x h3
  rw [map_mul] at this
  exact (mul_eq_zero.1 this).resolve_left h2
theorem w880025 (v Δ : w541248 g) (t : ℂ) : sym (v + t • Δ) = sym v + t • sym Δ := by
  ext i j
  simp only [sym, of_apply, Matrix.add_apply, Matrix.smul_apply]
  split_ifs <;> rfl
theorem w143684 (Δ : w541248 g) : (sym Δ).IsSymm := by
  ext i j
  simp only [sym, transpose_apply, of_apply]
  split_ifs with a a' a'
  · cases le_antisymm a a'
    rfl
  · rfl
  · rfl
  · exact absurd (le_of_not_ge a) a'
theorem w597986 {ι κ : Type} [Fintype ι] [Fintype κ] (n : (ι → ℂ) → κ → ℂ) {s : Set (ι → ℂ)} (ho : IsOpen s)
    (hn : ∀ u ∈ s, ∀ c, DifferentiableAt ℂ (n · c) u) {v : ι → ℂ} (w573381 : v ∈ s) {c : κ} (hc : n v c ≠ 0)
    (w729444 : ∀ (Δ : ι → ℂ) (z : ℂ), (∀ c, deriv (fun t : ℂ => n (v + t • Δ) c) 0 = z * n v c) → Δ = 0) :
    ∃ j : Option ι → κ, ∀ P : MvPolynomial (Option ι) ℂ,
      (∀ u ∈ s, ∀ ζ, eval (fun o => exp ζ * n u (j o)) P = 0) → P = 0 := by
  have e := Fintype.equivFin (Option ι)
  have hΦ : Differentiable ℂ fun w : Fin _ → ℂ => v + fun p => w (e (some p)) := by fun_prop
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (ho.preimage hΦ.continuous) 0 (show v + 0 ∈ s by rwa [add_zero])
  have hd : ∀ w ∈ Metric.ball 0 r, DifferentiableAt ℂ
      (fun (w : Fin _ → ℂ) c => exp (w (e none)) * n (v + fun p => w (e (some p))) c) w := fun w hw =>
    differentiableAt_pi.2 fun c => DifferentiableAt.fun_mul (by fun_prop) (DifferentiableAt.comp (g := (n · c)) w (hn _ (hb hw) c) (hΦ w))
  obtain ⟨j, hj⟩ := w747577 _ _ _ r hr (fun w hw => (hd w hw).differentiableWithinAt)
    ((injective_iff_map_eq_zero _).2 fun ξ hξ => by
      have h1 := (hd 0 (Metric.mem_ball_self hr)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ)
        ((hasDerivAt_id (0 : ℂ)).smul_const ξ) (by simp)
      rw [one_smul, hξ] at h1
      have h2 : ∀ c, deriv (fun t : ℂ => n (v + t • fun p => ξ (e (some p))) c) 0 = -ξ (e none) * n v c := fun c => by
        have h3 : HasDerivAt (fun t : ℂ => exp (t * ξ (e none)) * n (v + t • fun p => ξ (e (some p))) c) 0 0 :=
          hasDerivAt_pi.1 h1 c
        simpa [← mul_assoc, ← Complex.exp_add] using
          (((hasDerivAt_id (0 : ℂ)).mul_const (ξ (e none))).fun_neg.cexp.fun_mul h3).deriv
      have h3 := w729444 _ _ h2
      funext i
      obtain ⟨o, rfl⟩ := e.surjective i
      cases o with
      | none => simpa [h3, hc] using h2 c
      | some p => exact congrFun h3 p)
  refine ⟨j ∘ e, fun P hP => rename_injective e e.injective ((hj _ fun w hw => ?_).trans (map_zero _).symm)⟩
  rw [eval_rename]
  exact hP _ (hb hw) _
theorem w446195 {ν F : Type} [CommRing F] [Algebra ℂ F] {y : ν → F} {a a' : F} (h : a ∈ w938601 ℂ y 1) (h' : a' ∈ w938601 ℂ y 1) :
    a * a' ∈ w938601 ℂ y 2 := w773697 (e := 1 + 1) le_rfl (SetLike.mul_mem_graded (A := w938601 ℂ y) h h')

variable (w664351 : w878967)
include w664351
theorem w150156 (c : w529675 g M) (v : w541248 g) : w268332 M c 1 v = w814753 M (sym v) c := ((w664351 g).2.2.2.2.2.2.2 M c v).2.1
theorem w167461 (e : Fin g → w529675 g M) (v : w541248 g) : w113447 M e (sym v) = (of fun j a => w268332 M (e a) (fun u => u j) v).det := by
  simp only [w113447, fun c => ((w664351 g).2.2.2.2.2.2.2 M c v).2.2]

theorem w229821 {x : w541248 g × ℂ} (hx : x.1 ∈ w583508 g) (a) : AnalyticAt ℂ (w580876 M · a) x := by
  have h : ∀ (c : w529675 g M) F, w043594 F → AnalyticAt ℂ (fun x : w541248 g × ℂ => w268332 M c F x.1) x := fun c F hF =>
    AnalyticAt.comp (f := Prod.fst) ((w289422 w664351 M c).w464246 F hF _ (w555021 w664351 hx)) analyticAt_fst
  rcases a with c | e
  · simp only [w580876, Sum.elim_inl, ← w150156 w664351]
    exact analyticAt_snd.cexp'.fun_mul (h c 1 (w660314 w664351))
  · simp only [w580876, Sum.elim_inr, w167461 w664351, det_apply', of_apply]
    exact (analyticAt_snd.cexp'.fun_pow _).fun_mul (Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.fun_mul
      (Finset.analyticAt_fun_prod _ fun i _ => h _ _ (w057905 w664351 _)))

theorem w737224 (x₀ : U g) : (RingHom.ker (aeval (Y g M) : MvPolynomial _ ℂ →ₐ[ℂ] _)).IsPrime := by
  have h1 := (w664351 g).2.2.2.2.2.1.isPreconnected.prod (isPreconnected_univ (α := ℂ))
  rw [Set.prod_univ] at h1
  have h2 := w340623 (w580876 M) ((w664351 g).2.2.2.2.1.preimage continuous_fst) h1 (fun x hx a => w229821 w664351 hx a) x₀
  unfold Y
  exact h2

theorem w873328 (h : w767388 g M b) {v : w541248 g} (w573381 : v ∈ w583508 g) : ∃ j : Option (w612121 g) → w529675 g M,
    ∀ P : MvPolynomial (Option (w612121 g)) ℂ, aeval (Y g M ∘ Sum.inl ∘ j) P = 0 → P = 0 := by
  obtain ⟨T, hT, h4⟩ := h.base.w344779 _ (w555021 w664351 w573381)
  obtain ⟨c, hc⟩ := Finset.card_pos.1 ((h.base.card T hT).symm ▸ (by positivity : 0 < 4 ^ g))
  obtain ⟨j, hj⟩ := w597986 (fun u => w814753 M (sym u)) (w664351 g).2.2.2.2.1 (fun u hu c => by
    simp only [← w150156 w664351]
    exact ((w289422 w664351 M c).w464246 1 (w660314 w664351) _ (w555021 w664351 hu)).differentiableAt) w573381 (Finset.prod_ne_zero_iff.1 h4 c hc)
    fun Δ s h2 => by
      simp only [w880025] at h2
      have h3 := h.base.w729444 _ (w555021 w664351 w573381) _ _ (w143684 Δ) h2
      funext p
      simpa [sym, p.2] using congrFun (congrFun h3 p.1.1) p.1.2
  refine ⟨j, fun P hP => hj P fun u hu ζ => ?_⟩
  have := congrFun hP ⟨(u, ζ), hu⟩
  rw [w302419] at this
  simpa only [Function.comp_apply, Y, w580876, Sum.elim_inl, Pi.zero_apply] using this

theorem w640452 (h : w767388 g M b) (j : Option (w612121 g) → w529675 g M) (a) : ∃ P : MvPolynomial (Option (Option (w612121 g))) ℂ, P ≠ 0 ∧
    P.totalDegree ≤ b ∧ aeval (fun o : Option (Option (w612121 g)) => o.elim (Y g M a) (Y g M ∘ Sum.inl ∘ j)) P = 0 := by
  rcases a with c | e
  · obtain ⟨P, p1, p2, w042049⟩ := h.w152799 fun o => o.elim c j
    refine ⟨map (algebraMap ℤ ℂ) P, (map_ne_zero_iff _ (map_injective _ (algebraMap ℤ ℂ).injective_int)).2 p1,
      w203377 fun t ρ a a' => (congrArg _ (eval_map _ _ _)).trans_le (p2 t ρ a a'), funext fun x => ?_⟩
    rw [w302419, eval_map, ← aeval_def]
    convert w042049 _ (w555021 w664351 x.2) (exp x.1.2) using 3
    funext o
    cases o <;> rfl
  · obtain ⟨P, p1, p2, w042049⟩ := h.w839619 e j
    refine ⟨P, p1, p2, funext fun x => ?_⟩
    rw [w302419]
    convert w042049 _ (w555021 w664351 x.2) (exp x.1.2) using 3
    funext o
    cases o <;> rfl

theorem w835024 (Z : Fin g → w529675 g M → ℂ) : (fun x : U g => exp x.1.2 ^ (g + 2) *
    (of fun i => ∑ d, Z i d • fun j => w268332 M d (fun u => u j) x.1.1).det) ∈ w938601 ℂ (Y g M) 1 := by
  convert sum_mem (t := Finset.univ) fun (e : Fin g → w529675 g M) _ =>
    Submodule.smul_mem _ (∏ i, Z i (e i)) (w505065 (k := ℂ) (y := Y g M) (.inr e)) using 1
  funext x
  simp only [w448561, Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Y, w580876, Sum.elim_inr, w167461 w664351,
    mul_left_comm]

variable (w075181 : w230998) (w410163 : w914625) (hM : 0 < M) (hL : w435135 g M)
include w075181 hM hL
theorem w775191 (k c) : (fun x : U g => exp x.1.2 * w385834 M k c 1 x.1.1) ∈ w938601 ℂ (Y g M) 1 := by
  obtain ⟨z, -, hz⟩ := w075181 g M k c hM (dvd_trans (by norm_num) hL.2)
  convert sum_mem (t := Finset.univ) fun (d : w529675 g M) _ =>
    Submodule.smul_mem _ (z d) (w505065 (k := ℂ) (y := Y g M) (.inl d)) using 1
  funext x
  simp only [hz 1 (w660314 w664351) _ (w555021 w664351 x.2), Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Y, w580876,
    Sum.elim_inl, w150156 w664351, mul_left_comm]

include w410163
omit w664351 w075181 hM in
theorem w889826 (x : U g) (i) : w385834 M (w221971 i) 0 1 x.1.1 ≠ 0 := by
  simpa only [show w221971 (none : Option (Fin g)) = 0 from rfl, add_zero] using ((w410163 g M hL).2.2 _ x.2).1 i none 0

theorem w708834 (a) : w297251 ℂ (Y g M) 2 fun x => w353116 M a x.1.1 := by
  classical
  have hT : ∀ x : U g, w744651 M x.1.1 ≠ 0 := fun x => w889826 w410163 hL x none
  have m0 : (fun x : U g => exp x.1.2 * w744651 M x.1.1) ∈ w938601 ℂ (Y g M) 1 := w775191 w664351 w075181 hM hL 0 0
  rcases a with c | ⟨c, i⟩ | ⟨k, c⟩
  · refine w297251.mono ⟨_, m0, w850467 fun x => mul_ne_zero (exp_ne_zero _) (hT x), ?_⟩ one_le_two
    convert w505065 (k := ℂ) (y := Y g M) (.inl c) using 1
    funext x
    simp only [Pi.mul_apply, w353116, Y, w580876, Sum.elim_inl, w150156 w664351, mul_assoc, mul_div_cancel₀ _ (hT x)]
  · choose Z _ w512847 using fun i => w075181 g M (w221971 (some i)) 0 hM (dvd_trans (by norm_num) hL.2)
    have key : ∀ x : U g, (of fun i => ∑ d, Z i d • fun j => w268332 M d (fun u => u j) x.1.1) =
        diagonal (fun i => w385834 M (w221971 (some i)) 0 1 x.1.1) * w469781 M x.1.1 := fun x => by
      ext i j
      simp only [of_apply, diagonal_mul, w469781, mul_div_cancel₀ _ (w889826 w410163 hL x _), w512847 i _ (w057905 w664351 j) _ (w555021 w664351 x.2),
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨_, w446195 m0 (w835024 w664351 Z), w850467 fun x => mul_ne_zero (mul_ne_zero (exp_ne_zero _) (hT x))
      (mul_ne_zero (pow_ne_zero _ (exp_ne_zero _)) ?_), ?_⟩
    · rw [key, det_mul, det_diagonal]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => w889826 w410163 hL x _) ((w410163 g M hL).2.2 _ x.2).2.1
    convert w446195 (w775191 w664351 w075181 hM hL (w221971 (some i)) 0)
      (w835024 w664351 (Function.update Z i (Pi.single c 1))) using 1
    funext x
    obtain ⟨w, hw⟩ : ∃ w : w529675 g M → Fin g → ℂ, ∀ d, (fun j => w268332 M d (fun u => u j) x.1.1) = w d := ⟨_, fun _ => rfl⟩
    have h1 : w268332 M c (w951289 M x.1.1 i) x.1.1 = (w c ᵥ* (w469781 M x.1.1)⁻¹) i := by
      rw [← hw, show w951289 M x.1.1 i = fun u => ∑ j, (w469781 M x.1.1)⁻¹ j i * u j from
        _root_.funext fun u => by simp only [w951289, vecMul, dotProduct, mul_comm],
        (w289422 w664351 M c).v078602 w664351 (w555021 w664351 x.2) _ _ (w057905 w664351)]
      simp only [vecMul, dotProduct, mul_comm]
    have w456038 := key x
    simp only [hw] at w456038
    have h2 : (of fun i' => ∑ d, Function.update Z i (Pi.single c 1) i' d • w d) = (of fun i => ∑ d, Z i d • w d).updateRow i
        (∑ l, ((w c ᵥ* (w469781 M x.1.1)⁻¹) l / w385834 M (w221971 (some l)) 0 1 x.1.1) • (of fun i => ∑ d, Z i d • w d) l) := by
      ext i' j
      by_cases h : i' = i
      · have := congrFun (vecMul_vecMul (w c) (w469781 M x.1.1)⁻¹ (w469781 M x.1.1)) j
        rw [nonsing_inv_mul _ (((w410163 g M hL).2.2 _ x.2).2.1).isUnit, vecMul_one] at this
        rw [h, updateRow_self, w456038]
        simp only [of_apply, Function.update_self, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, diagonal_mul, ← mul_assoc,
          div_mul_cancel₀ _ (w889826 w410163 hL x _)]
        exact Eq.trans (by simp [Pi.single_apply]) this.symm
      · rw [updateRow_ne h]
        simp only [of_apply, Function.update_of_ne h]
    have h3 := hT x
    have h4 := w889826 w410163 hL x (some i)
    simp only [Pi.mul_apply, w353116, hw, h1, h2, det_updateRow_sum, smul_eq_mul]
    field_simp
  · have h1 := fun x : U g => ((w410163 g M hL).2.2 _ x.2).1 k.1 k.2 fun i => c i
    refine w297251.mono ⟨_, w775191 w664351 w075181 hM hL _ _, w850467 fun x => mul_ne_zero (exp_ne_zero _) (h1 x), ?_⟩ one_le_two
    convert m0 using 1
    funext x
    simp only [Pi.mul_apply, w353116, mul_assoc, mul_div_cancel₀ _ (h1 x)]

theorem w768787 (p : w612121 g) : w297251 ℂ (Y g M) 2 fun x => ex (x.1.1 p + v034202 M x.1.1 p) := by
  refine ⟨_, w446195 (w775191 w664351 w075181 hM hL (w221971 (some p.1.1)) 0) (w775191 w664351 w075181 hM hL (w221971 (some p.1.2)) 0),
    mul_mem (w850467 fun x => mul_ne_zero (exp_ne_zero _) (w889826 w410163 hL x _))
      (w850467 fun x => mul_ne_zero (exp_ne_zero _) (w889826 w410163 hL x _)), ?_⟩
  convert w446195 (w775191 w664351 w075181 hM hL (w221971 (some p.1.1) + w221971 (some p.1.2)) 0)
    (w775191 w664351 w075181 hM hL 0 0) using 1
  funext x
  have h1 := w889826 w410163 hL x (some p.1.1)
  have h2 := w889826 w410163 hL x (some p.1.2)
  simp only [Pi.mul_apply, ((w410163 g M hL).2.2 _ x.2).2.2.2 p, P.w744651]
  field_simp

omit w664351 w075181 w410163 hM hL in
theorem w937142 : w505745 := by
  rintro w664351 w075181 w410163 g M b h f f' ⟨P, p1, p2⟩ ⟨P', p1', p2'⟩ h0
  rcases (w583508 g).eq_empty_or_nonempty with hR | ⟨v₀, hv₀⟩
  · exact ⟨1, one_ne_zero, by simp, by simp [hR]⟩
  have hL : w435135 g M := ⟨h.low, dvd_trans (by norm_num) h.dvd⟩
  have hb : 0 < b := lt_of_lt_of_le (by norm_num) h.w641148
  obtain ⟨j, hj⟩ := w873328 w664351 h hv₀
  have q := w708834 w664351 w075181 w410163 h.v585129 hL
  have w087246 := (w297251.v185148 q p1).v964276 (w297251.v185148 q p1') (z := fun x => f x.1.1 / f' x.1.1)
    (w850467 fun x => by rw [w302419, ← p2' _ x.2]; exact h0 _ x.2)
    (funext fun x => by rw [Pi.mul_apply, w302419, w302419, ← p2 _ x.2, ← p2' _ x.2, mul_div_cancel₀ _ (h0 _ x.2)])
  obtain ⟨Q, r1, r2, w080042⟩ := w424925 (w609506 (w737224 w664351 ⟨(v₀, 0), hv₀⟩) (Sum.inl ∘ j) hj hb (w640452 w664351 h j))
    (Fintype.card_option (α := Option (w612121 g))) (e := b * (Fintype.card (w314287 g M) * 2) + b * (Fintype.card (w314287 g M) * 2) + 2)
    (z := fun o => o.elim (fun x => exp x.1.2 * w744651 M x.1.1) fun o => o.elim (fun x => f x.1.1 / f' x.1.1)
      fun p x => ex (x.1.1 p + v034202 M x.1.1 p)) (by
      rintro (_ | _ | p)
      · exact w297251.mono (e := 1) ⟨1, w773697 zero_le_one (SetLike.one_mem_graded _), one_mem _,
          by rw [one_mul]; exact w775191 w664351 w075181 h.v585129 hL 0 0⟩ (by omega)
      · exact w087246.mono (by omega)
      · exact (w768787 w664351 w075181 w410163 h.v585129 hL p).mono (by omega))
  refine ⟨(optionEquivLeft ℂ _ Q).leadingCoeff, by simpa using r1,
    (totalDegree_coeff_optionEquivLeft_le _ _ Q _).trans (r2.trans (w938564 h.w641148 ?_)), fun v w573381 => ?_⟩
  · have a1 : Fintype.card (w529675 g M) ≤ b := by simpa [two_mul] using h.le.2
    have a2 := h.w131021
    have a3 : ∀ j, Le (j + 1) b (Fintype.card (w612121 g)) := fun j =>
      ((Le.v570375 a2).mul (Le.v570375 a2)).v558824 ((Fintype.card_subtype_le _).trans (by simp))
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_option, Fintype.card_fun (α := Fin g), Fintype.card_fin]
    generalize Fintype.card (w529675 g M) = m at a1
    generalize Fintype.card (w612121 g) = n at a3
    repeat' first
      | exact Le.v570375 a1 | exact Le.v570375 a2 | exact Le.v570375 le_rfl | exact a3 _ | (apply Le.v458496; decide) | apply Le.add
      | apply Le.mul | apply Le.pow
  · have hT : w744651 M v ≠ 0 := w889826 w410163 hL ⟨(v, 0), w573381⟩ none
    have : (optionEquivLeft ℂ _ Q).map (eval fun o : Option (w612121 g) => o.elim (f v / f' v) fun p => ex (v p + v034202 M v p)) = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot _ ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun t ht => ?_)
      have := congrFun w080042 ⟨(v, log (t / w744651 M v)), w573381⟩
      rw [w302419] at this
      refine (optionEquivLeft_elim_eval _ _ _ _ _).symm.trans (Eq.trans ?_ this)
      congr 2
      funext o
      rcases o with _ | _ | p
      · exact ((congrArg (· * w744651 M v) (exp_log (div_ne_zero ht hT))).trans (div_mul_cancel₀ _ hT)).symm
      · rfl
      · rfl
    rw [Polynomial.leadingCoeff, ← Polynomial.coeff_map, this, Polynomial.coeff_zero]

end w299695.w681898
