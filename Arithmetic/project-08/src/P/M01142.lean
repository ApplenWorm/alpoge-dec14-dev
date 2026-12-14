module
public import P.M69495

@[expose] public section

namespace w387988.w023717

open UpperHalfPlane Filter Topology Metric

noncomputable def w593185 (f : ℂ → ℂ) (m : ℕ) : ℂ :=
  iteratedDeriv m f 0 / (m.factorial : ℂ)

def w449212 (R : Subring ℂ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (ball 0 1) ∧ ∀ m, w593185 f m ∈ R

lemma w957729 {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) (n : ℕ) :
    ContDiffAt ℂ n f 0 :=
  (hf.contDiffOn isOpen_ball).contDiffAt (ball_mem_nhds 0 one_pos)

lemma w449212.v329916 {R : Subring ℂ} {f : ℂ → ℂ} (h : w449212 R f) {x : ℂ}
    (hx : ‖x‖ < 1) : HasSum (fun m => w593185 f m * x ^ m) (f x) := by
  have := Complex.hasSum_taylorSeries_on_ball h.1 (z := x) (by simpa using hx)
  convert this using 1
  funext m
  simp only [w593185, sub_zero, smul_eq_mul]
  ring

lemma w131431 {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) (m : ℕ) :
    w593185 f m = w593185 g m := by
  simp only [w593185, h.iteratedDeriv_eq]

lemma w603131 {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hg : DifferentiableOn ℂ g (ball 0 1)) (m : ℕ) :
    w593185 (fun x => f x * g x) m =
      ∑ i ∈ Finset.range (m + 1), w593185 f i * w593185 g (m - i) := by
  unfold w593185
  rw [iteratedDeriv_fun_mul (w957729 hf m) (w957729 hg m), Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hc : (m.choose i : ℂ) * i.factorial * (m - i).factorial = m.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  rw [← hc]
  have h1 : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have h2 : ((m - i).factorial : ℂ) ≠ 0 := by exact_mod_cast (m - i).factorial_ne_zero
  have h3 : (m.choose i : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi').ne'
  field_simp

lemma w449212.mul {R : Subring ℂ} {f g : ℂ → ℂ} (hf : w449212 R f)
    (hg : w449212 R g) : w449212 R (fun x => f x * g x) :=
  ⟨hf.1.mul hg.1, fun m => by
    rw [w603131 hf.1 hg.1]
    exact Subring.sum_mem _ fun i _ => Subring.mul_mem _ (hf.2 i) (hg.2 _)⟩

lemma w815195 (c : ℂ) (m : ℕ) :
    w593185 (fun _ => c) m = if m = 0 then c else 0 := by
  unfold w593185
  rw [iteratedDeriv_const]
  split_ifs with h <;> simp [h]

lemma w080554 {R : Subring ℂ} {c : ℂ} (hc : c ∈ R) :
    w449212 R (fun _ => c) :=
  ⟨differentiableOn_const c, fun m => by
    rw [w815195]; split_ifs
    · exact hc
    · exact Subring.zero_mem _⟩

lemma w325494 (c : ℂ) (k m : ℕ) :
    w593185 (fun x => 1 - c * x ^ k) m =
      (if m = 0 then 1 else 0) - c * (if m = k then 1 else 0) := by
  unfold w593185
  have h1 : ContDiffAt ℂ m (fun _ : ℂ => (1 : ℂ)) 0 := contDiffAt_const
  have h2 : ContDiffAt ℂ m (fun x : ℂ => x ^ k) 0 := by fun_prop
  have h3 : ContDiffAt ℂ m (fun x : ℂ => c * x ^ k) 0 := by fun_prop
  rw [iteratedDeriv_fun_sub h1 h3, iteratedDeriv_const, iteratedDeriv_const_mul c h2,
    iteratedDeriv_pow]
  have hf : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  rcases lt_trichotomy m k with w062960 | rfl | w062960
  · have : k - m ≠ 0 := by omega
    rw [ite_eq_right w062960.ne, zero_pow this]
    split_ifs with h0
    · subst h0; simp
    · simp
  · rw [ite_eq_left rfl, Nat.descFactorial_self, Nat.sub_self, pow_zero]
    split_ifs with h0
    · subst h0; simp
    · field_simp; ring
  · rw [ite_eq_right w062960.ne', (Nat.descFactorial_eq_zero_iff_lt).mpr w062960]
    split_ifs with h0
    · subst h0; simp
    · simp

lemma w414975 {R : Subring ℂ} {c : ℂ} (hc : c ∈ R) (k : ℕ) :
    w449212 R (fun x => 1 - c * x ^ k) :=
  ⟨by fun_prop, fun m => by
    rw [w325494]
    refine Subring.sub_mem _ ?_ (Subring.mul_mem _ hc ?_) <;> split_ifs <;>
      first | exact Subring.one_mem _ | exact Subring.zero_mem _⟩

lemma w449212.pow {R : Subring ℂ} {f : ℂ → ℂ} (hf : w449212 R f) (n : ℕ) :
    w449212 R (fun x => f x ^ n) := by
  induction n with
  | zero => simpa using w080554 (Subring.one_mem R)
  | succ n ih => simpa [pow_succ] using ih.mul hf

lemma w449212.v308409 {R : Subring ℂ} {f : ℂ → ℂ} (h : w449212 R f)
    (w713276 : ∀ x, ‖x‖ < 1 → f x ≠ 0) (h0 : f 0 = 1) : w449212 R (fun x => (f x)⁻¹) := by
  have hd : DifferentiableOn ℂ (fun x => (f x)⁻¹) (ball 0 1) :=
    h.1.inv fun x hx => w713276 x (by simpa using hx)
  refine ⟨hd, ?_⟩
  have w728137 : ∀ m, ∑ i ∈ Finset.range (m + 1),
      w593185 f i * w593185 (fun x => (f x)⁻¹) (m - i) = if m = 0 then 1 else 0 := by
    intro m
    rw [← w603131 h.1 hd, ← w815195]
    apply w131431
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with x hx
    exact mul_inv_cancel₀ (w713276 x (by simpa using hx))
  have w029106 : w593185 f 0 = 1 := by simp [w593185, h0]
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hm := w728137 m
    rw [Finset.sum_range_succ', w029106, one_mul, Nat.sub_zero] at hm
    have he : w593185 (fun x => (f x)⁻¹) m = (if m = 0 then 1 else 0) -
        ∑ i ∈ Finset.range m, w593185 f (i + 1) *
          w593185 (fun x => (f x)⁻¹) (m - (i + 1)) := by
      rw [← hm]; ring
    rw [he]
    refine Subring.sub_mem _ (by split_ifs <;> first | exact Subring.one_mem _ |
      exact Subring.zero_mem _) (Subring.sum_mem _ fun i hi => Subring.mul_mem _ (h.2 _) ?_)
    have := Finset.mem_range.mp hi
    exact ih _ (by omega)

lemma w253855 {R : Subring ℂ} (u : ℕ → ℂ) (k : ℕ → ℕ) (hu : ∀ n, u n ∈ R)
    (N : ℕ) : w449212 R (fun x => ∏ n ∈ Finset.range N, (1 - u n * x ^ k n)) := by
  induction N with
  | zero => simpa using w080554 (Subring.one_mem R)
  | succ N ih => simpa [Finset.prod_range_succ] using ih.mul (w414975 (hu N) (k N))

lemma w166130 {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (c : ℂ) {k m : ℕ} (w062960 : m < k) :
    w593185 (fun x => f x * (1 - c * x ^ k)) m = w593185 f m := by
  rw [w603131 hf (by fun_prop), Finset.sum_eq_single m]
  · rw [Nat.sub_self, w325494, ite_eq_left rfl, ite_eq_right (by omega)]; ring
  · intro i hi w588651
    have := Finset.mem_range.mp hi
    rw [w325494, ite_eq_right (by omega), ite_eq_right (by omega)]; ring
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) h

lemma w553607 {R : Subring ℂ} (u : ℕ → ℂ) (k : ℕ → ℕ) (hu : ∀ n, u n ∈ R)
    (hu1 : ∀ n, ‖u n‖ ≤ 1) (hk : ∀ n, n + 1 ≤ k n) :
    w449212 R (fun x => ∏' n, (1 - u n * x ^ k n)) ∧
      (∀ x : ℂ, ‖x‖ < 1 → ∏' n, (1 - u n * x ^ k n) ≠ 0) ∧ ∏' n, (1 - u n * (0 : ℂ) ^ k n) = 1 := by
  have hbound : ∀ x : ℂ, ∀ r : ℝ, ‖x‖ ≤ r → r < 1 → ∀ n, ‖-(u n * x ^ k n)‖ ≤ r ^ (n + 1) := by
    intro x r hxr hr n
    have hx1 : ‖x‖ ≤ 1 := hxr.trans hr.le
    rw [norm_neg, norm_mul, norm_pow]
    calc ‖u n‖ * ‖x‖ ^ k n ≤ 1 * ‖x‖ ^ (n + 1) :=
          mul_le_mul (hu1 n) (pow_le_pow_of_le_one (norm_nonneg _) hx1 (hk n))
            (by positivity) zero_le_one
      _ ≤ r ^ (n + 1) := by rw [one_mul]; exact pow_le_pow_left₀ (norm_nonneg _) hxr _
  have hloc : HasProdLocallyUniformlyOn (fun n x => 1 - u n * x ^ k n)
      (fun x => ∏' n, (1 - u n * x ^ k n)) (ball (0 : ℂ) 1) := by
    simp_rw [sub_eq_add_neg]
    apply hasProdLocallyUniformlyOn_of_forall_compact isOpen_ball
    intro K hK w982931
    rcases K.eq_empty_or_nonempty with hN | hN
    · simpa [hasProdUniformlyOn_iff_tendstoUniformlyOn, hN] using tendstoUniformlyOn_empty
    · obtain ⟨q₀, hq₀, _, w231710⟩ := w982931.exists_sSup_image_eq_and_ge hN
        (show ContinuousOn (fun q : ℂ ↦ ‖q‖) K by fun_prop)
      have hr : ‖q₀‖ < 1 := by simpa [mem_ball, dist_zero_right] using hK hq₀
      exact ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _)
        hr)).hasProdUniformlyOn_nat_one_add w982931
        (.of_forall fun n x hx ↦ hbound x _ (w231710 x hx) hr n) (fun _ ↦ by fun_prop)
  have w578535 : ∀ N, Differentiable ℂ (fun x => ∏ n ∈ Finset.range N, (1 - u n * x ^ k n)) :=
    fun N => by fun_prop
  have htend := hloc.tendstoLocallyUniformlyOn_finsetRange
  have hdiff : DifferentiableOn ℂ (fun x => ∏' n, (1 - u n * x ^ k n)) (ball 0 1) :=
    htend.differentiableOn (.of_forall fun N ↦ (w578535 N).differentiableOn) isOpen_ball
  have w453135 : ∀ m, TendstoLocallyUniformlyOn
      (fun N => iteratedDeriv m (fun x => ∏ n ∈ Finset.range N, (1 - u n * x ^ k n)))
      (iteratedDeriv m (fun x => ∏' n, (1 - u n * x ^ k n))) atTop (ball 0 1) := by
    intro m
    induction m with
    | zero => simpa [iteratedDeriv_zero, Finset.prod_fn] using htend
    | succ m ih =>
      simp only [iteratedDeriv_succ]
      exact ih.deriv (.of_forall fun N => (ContDiff.differentiable_iteratedDeriv' m
        (w578535 N).contDiff).differentiableOn) isOpen_ball
  have hstab : ∀ m N, m ≤ N → w593185 (fun x => ∏ n ∈ Finset.range N, (1 - u n * x ^ k n)) m =
      w593185 (fun x => ∏ n ∈ Finset.range m, (1 - u n * x ^ k n)) m := by
    intro m N hmN
    induction N, hmN using Nat.le_induction with
    | base => rfl
    | succ N hmN ih =>
      rw [← ih]
      simp only [Finset.prod_range_succ]
      exact w166130 (w578535 N).differentiableOn _ (by have := hk N; omega)
  refine ⟨⟨hdiff, fun m => ?_⟩, fun x hx => ?_, ?_⟩
  · have h1 := (w453135 m).tendsto_at (mem_ball_self one_pos)
    have h2 : Tendsto (fun N => iteratedDeriv m
        (fun x => ∏ n ∈ Finset.range N, (1 - u n * x ^ k n)) 0) atTop
        (𝓝 (iteratedDeriv m (fun x => ∏ n ∈ Finset.range m, (1 - u n * x ^ k n)) 0)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop m] with N hN
      have := hstab m N hN
      have hf : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
      simp only [w593185, div_left_inj' hf] at this
      exact this.symm
    have he := tendsto_nhds_unique h1 h2
    have hmem := (w253855 u k hu m).2 m
    simp only [w593185] at hmem ⊢
    rw [he]; exact hmem
  · refine tprod_one_add_ne_zero_of_summable (f := fun n => -(u n * x ^ k n)) ?_ ?_
    · intro n h
      have := hbound x ‖x‖ le_rfl hx n
      have h' : -(u n * x ^ k n) = -1 := by linear_combination h
      rw [h', norm_neg, norm_one] at this
      exact absurd this (not_le.mpr (pow_lt_one₀ (norm_nonneg _) hx (by omega)))
    · exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hbound x ‖x‖ le_rfl hx)
        ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hx))
  · have : ∀ n, (1 : ℂ) - u n * 0 ^ k n = 1 := fun n => by
      rw [zero_pow (by have := hk n; omega)]; ring
    simp [this]

noncomputable def w244519 (w : ℂ) : ℂ := ∏' n : ℕ, (1 - w ^ (n + 1))

lemma w556483 (z : ℍ) :
    ModularForm.discriminant z =
      Function.Periodic.qParam 1 z * w244519 (Function.Periodic.qParam 1 z) ^ 24 := by
  rw [ModularForm.discriminant_eq_q_prod, w244519,
    ← (ModularForm.multipliable_one_sub_pow (Function.Periodic.norm_qParam_lt_one one_pos
      (by simpa using z.im_pos))).tprod_pow]

lemma w713543 (R : Subring ℂ) {e : ℕ} (he : 1 ≤ e) :
    w449212 R (fun x => w244519 (x ^ e)) ∧
      (∀ x : ℂ, ‖x‖ < 1 → w244519 (x ^ e) ≠ 0) ∧ w244519 ((0 : ℂ) ^ e) = 1 := by
  have h := w553607 (R := R) (fun _ => 1) (fun n => e * (n + 1))
    (fun _ => Subring.one_mem R) (fun _ => by simp) (fun n => by nlinarith)
  have w990265 : ∀ x : ℂ, w244519 (x ^ e) = ∏' n, (1 - 1 * x ^ (e * (n + 1))) := fun x => by
    simp only [w244519, one_mul, pow_mul]
  simp only [w990265]
  exact h

lemma w243899 {R : Subring ℂ} {ζ : ℂ} (hζ : ζ ∈ R) (hζ1 : ‖ζ‖ = 1) :
    w449212 R (fun x => w244519 (ζ * x)) ∧
      (∀ x : ℂ, ‖x‖ < 1 → w244519 (ζ * x) ≠ 0) ∧ w244519 (ζ * 0) = 1 := by
  have h := w553607 (R := R) (fun n => ζ ^ (n + 1)) (fun n => n + 1)
    (fun n => Subring.pow_mem _ hζ _) (fun n => by simp [hζ1]) (fun n => le_rfl)
  have w990265 : ∀ x : ℂ, w244519 (ζ * x) = ∏' n, (1 - ζ ^ (n + 1) * x ^ (n + 1)) := fun x => by
    simp only [w244519, mul_pow]
  simp only [w990265]
  exact h

lemma w115709 (R : Subring ℂ) (k : ℕ) : w449212 R (fun x => x ^ k) := by
  have h := w414975 (R := R) (c := -1) (Subring.neg_mem _ (Subring.one_mem _)) k
  have h1 := (w080554 (R := R) (Subring.one_mem R)).2
  refine ⟨by fun_prop, fun m => ?_⟩
  have e1 : (fun x : ℂ => x ^ k) = fun x => (1 - -1 * x ^ k) - 1 := by funext x; ring
  unfold w593185
  rw [e1, iteratedDeriv_fun_sub (by fun_prop) contDiffAt_const, sub_div]
  exact Subring.sub_mem _ (h.2 m) (h1 m)

lemma w399707 (p : ℕ) [Fact p.Prime] :
    (ZMod.stdAddChar (1 : ZMod p) : ℂ) = Complex.exp (2 * Real.pi * Complex.I / p) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, ZMod.val_one]
  simp

end w387988.w023717
