import P.M03217
import P.M97486
import P.M62152

set_option autoImplicit false
noncomputable section
namespace w299695.P.M
open w810138 Matrix Complex Filter Topology w810138.w468798.w898508 w810138.w468798.w102622
open w810138.w468798 (w541248 w612121 sym w074208 w624951 w901389 w179415 w073886)
variable {g : ℕ}

abbrev w321856 (u : Fin g → ℝ) : w217210 g := fun i => u i
theorem w551843 (u : Fin g → ℝ) : ‖w321856 u‖ ≤ ‖u‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by simpa using norm_le_pi_norm u i
theorem w587695 {F : w217210 g → ℂ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (h : ∀ u, ‖F (w321856 u)‖ ≤ A * Real.exp (B * ‖u‖)) : w043594 F :=
  ⟨A + B, fun u => (h u).trans (by gcongr <;> linarith)⟩
theorem w497197 {F : w217210 g → ℂ} (h : w043594 F) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u, ‖F (w321856 u)‖ ≤ C * Real.exp (C * ‖u‖) :=
  let ⟨C, h⟩ := h; ⟨C, by simpa using (norm_nonneg _).trans (h 0), h⟩
theorem w547074 (w : w217210 g) (u : Fin g → ℝ) : ‖w321856 u ⬝ᵥ w‖ ≤ g * ‖w‖ * ‖u‖ :=
  (w813733 _ _).trans (by rw [mul_assoc, mul_comm ‖w‖]; gcongr; exact w551843 u)
theorem w777558 (z : ℂ) : w043594 fun _ : w217210 g => z := w587695 (norm_nonneg z) le_rfl fun u => by simp
theorem w195034 (w : w217210 g) : w043594 fun u => u ⬝ᵥ w := w587695 (B := g * ‖w‖) zero_le_one (by positivity) fun u =>
  (w547074 w u).trans (by linarith [Real.add_one_le_exp (g * ‖w‖ * ‖u‖)])
theorem w203421 {f : w217210 g → ℂ} (w : w217210 g) (h : ∀ u, ‖f u‖ ≤ ‖u ⬝ᵥ w‖) : w043594 fun u => exp (f u) :=
  w587695 (B := g * ‖w‖) zero_le_one (by positivity) fun u => by
    rw [one_mul]; exact (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ((h _).trans (w547074 w u)))
theorem w476676 {F F' : w217210 g → ℂ} (h : w043594 F) (h' : w043594 F') : w043594 (F + F') := by
  obtain ⟨C, c, h⟩ := w497197 h
  obtain ⟨C', c', h'⟩ := w497197 h'
  refine w587695 (A := C + C') (B := C + C') (by positivity) (by positivity) fun u => (norm_add_le _ _).trans ?_
  rw [add_mul C]
  exact add_le_add ((h u).trans (by gcongr; linarith)) ((h' u).trans (by gcongr; linarith))
theorem w689460 {F F' : w217210 g → ℂ} (h : w043594 F) (h' : w043594 F') : w043594 (F * F') := by
  obtain ⟨C, c, h⟩ := w497197 h
  obtain ⟨C', c', h'⟩ := w497197 h'
  refine w587695 (A := C * C') (B := C + C') (by positivity) (by positivity) fun u => ?_
  rw [Pi.mul_apply, norm_mul, add_mul, Real.exp_add, mul_mul_mul_comm]
  exact mul_le_mul (h u) (h' u) (norm_nonneg _) (by positivity)
theorem w047932 {F : w217210 g → ℂ} (h : w043594 F) (k : ℕ) : w043594 fun u => F u ^ k := by
  induction k with
  | zero => simpa using w777558 1
  | succ k ih => simp only [pow_succ]; exact w689460 ih h

theorem w648733 {Λ : ℕ} (hΛ : 0 < Λ) (a : Fin g → ℝ) (C : ℝ) {ε : ℝ} (hε : 0 < ε) : Summable fun n : Fin g → ℤ =>
    Real.exp (C * ‖fun j => a j + Λ * n j‖ - ε * ‖fun j => a j + Λ * n j‖ ^ 2) := by
  have h1 : (1 : ℝ) ≤ Λ := by exact_mod_cast hΛ
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_)
    ((w668477 (fun _ => (Real.exp_pos _).le) (w250708 one_pos) g).mul_left
      (Real.exp ((C + g) ^ 2 / (4 * ε) + g * ‖a‖)))
  rw [← Real.exp_sum, ← Real.exp_add, Real.exp_le_exp]
  set u : Fin g → ℝ := fun j => a j + Λ * n j
  have k : ∀ j, -(‖u‖ + ‖a‖) ≤ -(1 * |(n j : ℝ)|) := fun j => by
    have e : |(Λ : ℝ) * n j| ≤ |u j| + |a j| := by simpa [u] using abs_sub (u j) (a j)
    have := norm_le_pi_norm u j
    have := norm_le_pi_norm a j
    rw [abs_mul, Nat.abs_cast] at e
    simp only [Real.norm_eq_abs] at *
    nlinarith [abs_nonneg (n j : ℝ)]
  have s := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => k j
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s
  have q : (C + g) * ‖u‖ - ε * ‖u‖ ^ 2 ≤ (C + g) ^ 2 / (4 * ε) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (C + g - 2 * ε * ‖u‖)]
  nlinarith

def v734540 (u : w217210 g) : w541248 g →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
  { toFun := fun v => Real.pi * I * (u ⬝ᵥ sym v *ᵥ u)
    map_add' := fun e e' => by simp only [w880025, add_mulVec, dotProduct_add, mul_add]
    map_smul' := fun c e => by simp only [w041140, smul_mulVec, dotProduct_smul, smul_eq_mul, RingHom.id_apply]; ring }
theorem w876608 (u : w217210 g) (v : w541248 g) : v734540 u v = Real.pi * I * (u ⬝ᵥ sym v *ᵥ u) := rfl
theorem w432501 (u : Fin g → ℝ) : ‖v734540 (w321856 u)‖ ≤ Real.pi * (g ^ 2 * ‖u‖ ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e => ?_
  rw [w876608, norm_mul, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg Real.pi_pos.le, mul_assoc]
  gcongr
  calc _ ≤ g * ‖sym e *ᵥ w321856 u‖ * ‖u‖ := w547074 _ u
    _ ≤ g * (g * (‖e‖ * ‖u‖)) * ‖u‖ := by gcongr; exact (w496149 _ _).trans (by gcongr; exact w551843 u)
    _ = _ := by ring

section
variable (Λ : ℕ) (a b : Fin g → ℝ)
abbrev w916375 (n : Fin g → ℤ) : Fin g → ℝ := fun j => a j + Λ * n j
theorem w546506 (F : w217210 g → ℂ) (v : w541248 g) : w942729 Λ a b F v =
    ∑' n, F (w321856 (w916375 Λ a n)) * ex (w321856 (w916375 Λ a n) ⬝ᵥ w321856 b) * exp (v734540 (w321856 (w916375 Λ a n)) v) := by
  refine tsum_congr fun n => ?_
  have : (fun j => (a j : ℂ) + Λ * n j) = w321856 (w916375 Λ a n) := by funext j; simp [w321856, w916375]
  simp only [this, ex, w876608, mul_assoc (F _), ← exp_add]
  congr 2; ring
variable {Λ} (hΛ : 0 < Λ)
include hΛ
theorem w569409 {F : w217210 g → ℂ} (hF : w043594 F) {v : w541248 g} (w573381 : v ∈ w624951 g) : ∃ r > 0, Summable fun n =>
    ‖F (w321856 (w916375 Λ a n)) * ex (w321856 (w916375 Λ a n) ⬝ᵥ w321856 b)‖ * Real.exp ((v734540 (w321856 (w916375 Λ a n)) v).re + r * ‖v734540 (w321856 (w916375 Λ a n))‖) := by
  obtain ⟨m, hm, hY⟩ := w177893 w573381.2
  obtain ⟨C, c, hF⟩ := w497197 hF
  have p := Real.pi_pos
  refine ⟨m / (2 * (g ^ 2 + 1)), by positivity, Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    ((w648733 hΛ a C (ε := Real.pi * m / 2) (by positivity)).mul_left C)⟩
  generalize hu : w916375 Λ a n = u
  rw [show (fun j => a j + Λ * n j) = u from hu]
  have e1 : ‖ex (w321856 u ⬝ᵥ w321856 b)‖ = 1 := by rw [ex, norm_exp]; simp [dotProduct]
  have e2 : (v734540 (w321856 u) v).re = -(Real.pi * (u ⬝ᵥ (sym v).map im *ᵥ u)) := by
    rw [w876608]; simp [dotProduct, mulVec]
  have w694113 : m / (2 * (g ^ 2 + 1)) * ‖v734540 (w321856 u)‖ ≤ Real.pi * m / 2 * ‖u‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (w432501 u) hm.le, mul_nonneg (mul_pos p hm).le (sq_nonneg ‖u‖)]
  rw [norm_mul, e1, mul_one, e2, sub_eq_add_neg, Real.exp_add (C * _), ← mul_assoc]
  refine mul_le_mul (hF u) (Real.exp_le_exp.2 ?_) (by positivity) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left (hY u) p.le]
theorem w196222 {F : w217210 g → ℂ} (hF : w043594 F) {v : w541248 g} (w573381 : v ∈ w624951 g) : Summable fun n =>
    ‖F (w321856 (w916375 Λ a n)) * ex (w321856 (w916375 Λ a n) ⬝ᵥ w321856 b) * exp (v734540 (w321856 (w916375 Λ a n)) v)‖ := by
  obtain ⟨r, hr, h⟩ := w569409 a b hΛ hF w573381
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) h
  rw [norm_mul, norm_exp]; gcongr; exact le_add_of_nonneg_right (by positivity)
theorem w284116 (h0 : w073886) : w075604 (w942729 Λ a b) where
  add F F' h h' v w573381 := by
    simp only [w546506, Pi.add_apply, add_mul]
    exact (w196222 a b hΛ h w573381).of_norm.tsum_add (w196222 a b hΛ h' w573381).of_norm
  smul z F v := by simp only [w546506, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]
  w464246 F h v w573381 := by
    obtain ⟨r, hr, s⟩ := w569409 a b hΛ h w573381
    rw [funext (w546506 Λ a b F)]; exact (h0 _ _ _ _ v r hr s).1
  w122511 F h v w573381 Δ := by
    obtain ⟨r, hr, s⟩ := w569409 a b hΛ h w573381
    rw [funext (w546506 Λ a b F), ← ((h0 _ _ _ _ v r hr s).2 Δ).tsum_eq, w546506, ← tsum_mul_left]
    exact tsum_congr fun n => by rw [w876608 _ Δ]; ring
  gen w k v w573381 x := by
    let c := fun n => (w321856 (w916375 Λ a n) ⬝ᵥ w) ^ k * ex (w321856 (w916375 Λ a n) ⬝ᵥ w321856 b) * exp (v734540 (w321856 (w916375 Λ a n)) v)
    let ℓ := fun n => ContinuousLinearMap.mul ℂ ℂ (w321856 (w916375 Λ a n) ⬝ᵥ w)
    obtain ⟨w456038, w475049⟩ := h0 ℂ _ c ℓ x 1 one_pos ((w196222 a b hΛ (w689460 (w689460 (w047932 (w195034 w) k) (w203421 (x • w) fun _ => le_rfl))
      (w203421 (f := fun u => (‖u ⬝ᵥ w‖ : ℝ)) w fun _ => by simp)) w573381).congr fun n => by
        simp only [c, ℓ, Pi.mul_apply, norm_mul, norm_exp, Real.exp_add, ContinuousLinearMap.opNorm_mul_apply, one_mul,
          ContinuousLinearMap.mul_apply', dotProduct_smul, smul_eq_mul, ofReal_re, mul_comm x]
        ring)
    have e : (fun x : ℂ => w942729 Λ a b (fun u => (u ⬝ᵥ w) ^ k * exp (u ⬝ᵥ x • w)) v) = fun y => ∑' n, c n * exp (ℓ n y) := by
      funext y; rw [w546506]
      exact tsum_congr fun n => by
        simp only [c, ℓ, ContinuousLinearMap.mul_apply', dotProduct_smul, smul_eq_mul, mul_comm y]; ring
    rw [e]
    refine w456038.differentiableAt.hasDerivAt.congr_deriv ?_
    rw [w546506, deriv, ← (w475049 1).tsum_eq]
    exact tsum_congr fun n => by
      simp only [c, ℓ, ContinuousLinearMap.mul_apply', dotProduct_smul, smul_eq_mul, mul_comm x]; ring
end

theorem w319364 {μ : (w217210 g → ℂ) → w541248 g → ℂ} (f : w075604 μ) (z : ℂ) : w075604 fun F v => z * μ F v where
  add F F' h h' v w573381 := by rw [f.add F F' h h' v w573381, mul_add]
  smul y F v := by rw [f.smul]; ring
  w464246 F h v w573381 := analyticAt_const.fun_mul (f.w464246 F h v w573381)
  w122511 F h v w573381 Δ := by
    rw [fderiv_const_mul (f.w464246 F h v w573381).differentiableAt, ContinuousLinearMap.smul_apply, f.w122511 F h v w573381, smul_eq_mul]; ring
  gen w k v w573381 x := (f.gen w k v w573381 x).const_mul z

theorem w877482 (M : ℕ) (c : w529675 g M) (F : w217210 g → ℂ) (v : w541248 g) : w268332 M c F v = ∑' n : Fin g → ℤ,
    F (fun j => n j - ((c (.inr j) : ℕ) : ℂ) / M) * w179415 (sym v) (fun i => ((c i : ℕ) : ℂ) / M) n := by
  rw [w268332, w942729, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have : (fun j => ((-((c (.inr j) : ℕ) : ℝ) / M : ℝ) : ℂ) + (1 : ℕ) * n j) = fun j => (n j : ℂ) - ((c (.inr j) : ℕ) : ℂ) / M := by
    funext j; push_cast; ring
  simp only [this, w179415, ex]
  rw [mul_left_comm, ← exp_add]
  congr 2
  have : (fun j => ((c (.inr j) : ℕ) : ℂ) / M) ⬝ᵥ (fun j => ((c (.inl j) : ℕ) : ℂ) / M) =
      (∑ j, ((c (.inr j) : ℕ) : ℂ) * (c (.inl j) : ℕ)) / M ^ 2 := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [this]; push_cast; ring

theorem w052814 (i j : Fin g) : Continuous fun v : w541248 g => w580876 v i j := by
  simp only [w580876, sym, of_apply]; split_ifs <;> fun_prop
theorem w307302 (i j : Fin g) (a b : ℝ) (x y : w541248 g) : w580876 (a • x + b • y) i j = a * w580876 x i j + b * w580876 y i j := by
  simp only [w580876, sym, of_apply]; split_ifs <;> simp
theorem w267228 (v : w541248 g) (m : Fin g → ℝ) : m ⬝ᵥ (sym v).map im *ᵥ m = ∑ i, ∑ j, m i * m j * w580876 v i j := by
  simp only [dotProduct, mulVec, map_apply, w580876, Finset.mul_sum, mul_assoc, mul_comm (m _) (im _)]

theorem w826244 (h0 : w073886) : w878967 := by
  intro g
  have n0 : (0 : ℝ) < o153732 g := by unfold o153732; positivity
  refine ⟨w777558, fun w => ⟨w195034 w, w203421 w fun _ => le_rfl⟩, fun F F' h h' => ⟨w476676 h h', w689460 h h'⟩, ?_, ?_, ?_,
    fun Λ a b h => w284116 a b h h0, fun M c v => ⟨w319364 (w284116 _ _ one_pos h0) _, ?_, fun j => w877482 M c _ v⟩⟩
  · rintro v ⟨h1, -, h3, -⟩
    refine ⟨w622025 v, PosDef.of_dotProduct_mulVec_pos ?_ fun m hm => ?_⟩
    · exact isHermitian_iff_isSymm.2 ((w622025 v).map _)
    · refine (mul_pos_iff_of_pos_left n0).1 ?_
      exact lt_of_le_of_lt (Finset.sum_nonneg fun i _ =>
        mul_nonneg ((mul_pos_iff_of_pos_left n0).1 (zero_lt_one.trans (h1 i))).le (sq_nonneg _)) (h3 m hm)
  · have c := w052814 (g := g)
    refine isOpen_iff_mem_nhds.2 fun v ⟨h1, h2, h3, h4⟩ => ?_
    have k : ∀ᶠ u in 𝓝 v, ∀ m ∈ Metric.sphere (0 : Fin g → ℝ) 1,
        ∑ i, w580876 u i i * m i ^ 2 < o153732 g * ∑ i, ∑ j, m i * m j * w580876 u i j :=
      (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun m hm =>
        ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by
          rw [← w267228]; exact h3 m (ne_zero_of_mem_unit_sphere ⟨m, hm⟩))
    filter_upwards [k, eventually_all.2 fun i => ContinuousAt.eventually_lt (f := fun _ => (1 : ℝ))
        (g := fun u => o153732 g * w580876 u i i) (by fun_prop) (by fun_prop) (h1 i),
      eventually_all.2 fun i => eventually_all.2 fun j => ContinuousAt.eventually_lt (f := fun u => |w580876 u i j|)
        (g := fun u => o153732 g * w580876 u i i) (by fun_prop) (by fun_prop) (h2 i j),
      eventually_all.2 fun p => ContinuousAt.eventually_lt (f := fun u : w541248 g => |(u p).re|) (g := fun _ => (2 : ℝ))
        (Continuous.continuousAt (by fun_prop)) (by fun_prop) (h4 p)] with u k w456038 w475049 w824431
    refine ⟨w456038, w475049, fun m hm => ?_, w824431⟩
    have p := norm_pos_iff.2 hm
    have := k (‖m‖⁻¹ • m) (by simp [norm_smul, p.ne'])
    rw [← w267228, mulVec_smul, smul_dotProduct, dotProduct_smul] at this
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, mul_left_comm (w580876 u _ _), ← Finset.mul_sum] at this
    exact lt_of_mul_lt_mul_left (a := ‖m‖⁻¹ ^ 2) (this.trans_eq (by ring)) (by positivity)
  · rintro x ⟨x1, w838305, w862646, w023185⟩ y ⟨w223984, y2, w501625, w822701⟩ a b ha hb hab
    have k : ∀ {p q p' q' : ℝ}, p < q → p' < q' → a * p + b * p' < a * q + b * q' := fun h h' => by
      rcases ha.eq_or_lt with rfl | h1
      · simp only [zero_add] at hab; subst hab; linarith
      · nlinarith
    have t : ∀ p p' : ℝ, |a * p + b * p'| ≤ a * |p| + b * |p'| := fun p p' => (abs_add_le _ _).trans_eq (by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    refine ⟨fun i => ?_, fun i j => ?_, fun m hm => ?_, fun p => ?_⟩
    · have := k (x1 i) (w223984 i); rw [w307302]; linarith
    · have := k (w838305 i j) (y2 i j); rw [w307302, w307302]; linarith [t (w580876 x i j) (w580876 y i j)]
    · have := k (w862646 m hm) (w501625 m hm)
      simp only [w267228, w307302, mul_add, add_mul, Finset.sum_add_distrib, mul_assoc, mul_left_comm _ a, mul_left_comm _ b,
        ← Finset.mul_sum] at this ⊢
      exact this
    · have := k (w023185 p) (w822701 p)
      simp only [Pi.add_apply, Pi.smul_apply, add_re, smul_re, smul_eq_mul]
      linarith [t (x p).re (y p).re]
  · rw [w877482, w814753, w456816]
    refine tsum_congr fun n => ?_
    simp only [w179415, Pi.one_apply, one_mul, sub_eq_add_neg]
    congr 1
    push_cast
    simp only [dotProduct, neg_mul, Finset.sum_neg_distrib, neg_div, neg_neg]

end w299695.P.M
