import P.M37447
import P.M56479
import P.M52385
set_option autoImplicit false

noncomputable section
namespace w810138.w994896
open Matrix Complex Filter Topology
variable {g : ℕ}

def term (τ : w300491 g) (y : w613553 g → ℂ) (n : Fin g → ℤ) : ℂ :=
  ex ((w684624 n - y ∘ .inr) ⬝ᵥ τ *ᵥ (w684624 n - y ∘ .inr) / 2 + (w684624 n - y ∘ .inr) ⬝ᵥ (y ∘ .inl) + (y ∘ .inr) ⬝ᵥ (y ∘ .inl) / 2)
def w864701 (τ : w300491 g) (y : w613553 g → ℂ) : ℂ := ∑' n, term τ y n
def w344779 (m : w613553 g → ℤ) : ℂ := ex (w684624 (m ∘ .inl) ⬝ᵥ w684624 (m ∘ .inr) / 2)
def w909488 (τ : w300491 g) (z : Fin g → ℂ) (n : Fin g → ℤ) : ℂ := ex (w684624 n ⬝ᵥ τ *ᵥ w684624 n / 2 + w684624 n ⬝ᵥ z)
theorem w416130 (τ : w300491 g) (y : w613553 g → ℚ) : w456816 τ y = w864701 τ fun i => (y i : ℂ) := by
  unfold w456816 w864701 term
  congr 1; ext n; congr 1
  simp [dotProduct, mulVec, w252276, sub_eq_add_neg, neg_div]
theorem w825177 (x y : w613553 g → ℂ) : v407895 (J (Fin g) ℤ) x y = -((x ∘ .inl) ⬝ᵥ (y ∘ .inr)) + (x ∘ .inr) ⬝ᵥ (y ∘ .inl) := by
  simp [v407895, J, dotProduct, mulVec, w899086, one_apply]
theorem w911025 : w042895 (J (Fin g) ℤ) := ⟨J_transpose _ _, J_squared _ _⟩
theorem w879750 : w093127 (J (Fin g) ℤ) = J (Fin g) ℝ := by
  ext (i | i) (j | j) <;> simp [J, w610740, one_apply]
theorem w951634 {κ : Type} [Fintype κ] (a b : κ → ℤ) : w684624 a ⬝ᵥ w684624 b = (a ⬝ᵥ b : ℤ) := by simp [dotProduct, w252276]
theorem w777306 {τ : w300491 g} (h : τ.IsSymm) (a b : Fin g → ℂ) : a ⬝ᵥ τ *ᵥ b = b ⬝ᵥ τ *ᵥ a := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h.eq, dotProduct_comm]
theorem w177974 (τ : w300491 g) (m : w613553 g → ℤ) (y : w613553 g → ℂ) :
    w864701 τ (y + w684624 m) = w344779 m * ex (v407895 (J (Fin g) ℤ) (w684624 m) y / 2) * w864701 τ y := by
  rw [w864701, w864701, ← tsum_mul_left, ← (Equiv.addRight (m ∘ .inr)).tsum_eq]
  congr 1; ext n
  have e1 : (y + w684624 m) ∘ .inl = y ∘ .inl + w684624 (m ∘ .inl) := rfl
  have e2 : (y + w684624 m) ∘ .inr = y ∘ .inr + w684624 (m ∘ .inr) := rfl
  have w694113 : (w684624 m) ∘ .inl = w684624 (m ∘ .inl) := rfl
  have w033666 : (w684624 m) ∘ .inr = w684624 (m ∘ .inr) := rfl
  simp only [term, w344779, ← w958366, Equiv.coe_addRight, e1, e2, w694113, w033666, map_add, add_sub_add_right_eq_sub, w825177]
  refine w001669 (n ⬝ᵥ (m ∘ .inl)) ?_
  rw [← w951634]
  simp only [dotProduct_add, add_dotProduct, sub_dotProduct, dotProduct_comm (w684624 (m ∘ .inl))]
  ring
theorem w695677 {τ : w300491 g} (h : τ.IsSymm) (w : Fin g → ℂ) : v050344 (J (Fin g) ℤ) (w864701 τ) (Sum.elim (τ *ᵥ w) w) := by
  intro y
  rw [w864701, w864701, ← tsum_mul_left]
  congr 1; ext n
  have e1 : (y + Sum.elim (τ *ᵥ w) w) ∘ .inl = y ∘ .inl + τ *ᵥ w := rfl
  have e2 : (y + Sum.elim (τ *ᵥ w) w) ∘ .inr = y ∘ .inr + w := rfl
  simp only [term, ← w958366, e1, e2, w825177, Sum.elim_comp_inl, Sum.elim_comp_inr, ← sub_sub]
  generalize w684624 n - y ∘ .inr = u
  congr 1
  simp only [dotProduct_add, add_dotProduct, sub_dotProduct, dotProduct_sub, mulVec_sub, dotProduct_comm (τ *ᵥ w),
    w777306 h w u]
  ring
theorem w510315 {τ : w300491 g} (h : τ.IsSymm) (y : w613553 g → ℂ) (n : Fin g → ℤ) : term τ y n =
    ex (((y ∘ .inr) ⬝ᵥ τ *ᵥ (y ∘ .inr) - (y ∘ .inr) ⬝ᵥ (y ∘ .inl)) / 2) * w909488 τ (y ∘ .inl - τ *ᵥ (y ∘ .inr)) n := by
  simp only [term, w909488, ← w958366]
  congr 1
  simp only [sub_dotProduct, dotProduct_sub, mulVec_sub, w777306 h (y ∘ .inr) (w684624 n)]
  ring
theorem w325460 {f : ℤ → ℝ} (h0 : ∀ n, 0 ≤ f n) (hf : Summable f) : Summable fun n : Fin g → ℤ => ∏ i, f (n i) := by
  refine summable_of_sum_le (c := ∏ _i : Fin g, ∑' n, f n) (fun n => Finset.prod_nonneg fun i _ => h0 _) fun s => ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Fintype.piFinset fun i => s.image (· i))
    (fun n hn => Fintype.mem_piFinset.2 fun i => Finset.mem_image_of_mem _ hn)
    fun n _ _ => Finset.prod_nonneg fun i _ => h0 _).trans ?_
  rw [← Finset.prod_univ_sum _ fun _ n => f n]
  gcongr <;> first
    | exact hf.sum_le_tsum _ fun n _ => h0 n
    | exact fun i _ => Finset.sum_nonneg fun n _ => h0 n
    | exact Finset.sum_nonneg fun n _ => h0 n
theorem w982392 {Y : Matrix (Fin g) (Fin g) ℝ} (h : Y.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Fin g → ℝ, c * ∑ i, x i ^ 2 ≤ x ⬝ᵥ Y *ᵥ x := by
  obtain ⟨c, hc, H⟩ := (isCompact_sphere (0 : Fin g → ℝ) 1).exists_forall_le' (f := fun x => x ⬝ᵥ Y *ᵥ x) (a := 0)
    (by unfold mulVec dotProduct; fun_prop) fun x hx => by
      simpa using h.dotProduct_mulVec_pos (x := x) (by rintro rfl; simp at hx)
  refine ⟨c / (g + 1), by positivity, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hn := norm_pos_iff.2 hx
  have h1 := H (‖x‖⁻¹ • x) (by simp [norm_smul, hn.ne'])
  simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at h1
  have h2 : ∑ i, x i ^ 2 ≤ g * ‖x‖ ^ 2 := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun i => x i ^ 2) (‖x‖ ^ 2) fun i _ =>
      sq_le_sq' (neg_le_of_abs_le (norm_le_pi_norm x i)) (le_of_abs_le (norm_le_pi_norm x i))
    simpa using this
  rw [← mul_assoc, ← mul_inv, le_inv_mul_iff₀ (by positivity)] at h1
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h2 hc.le, mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) g),
    mul_pos (mul_pos hn hn) hc]
def w375114 (c R : ℝ) (n : Fin g → ℤ) : ℝ := ∏ i, Real.exp (-Real.pi * (c * (n i) ^ 2 - 2 * R * |n i|))
theorem w935561 {c : ℝ} (hc : 0 < c) (R : ℝ) : Summable (w375114 (g := g) c R) :=
  w325460 (f := fun n => Real.exp (-Real.pi * (c * n ^ 2 - 2 * R * |n|))) (fun _ => (Real.exp_pos _).le)
    (by simpa using summable_pow_mul_jacobiTheta₂_term_bound R hc 0)
theorem w951935 {τ : w300491 g} {c R : ℝ} (hc : ∀ x : Fin g → ℝ, c * ∑ i, x i ^ 2 ≤ x ⬝ᵥ τ.map im *ᵥ x) {z : Fin g → ℂ}
    (hz : ‖z‖ ≤ R) (n : Fin g → ℤ) : ‖w909488 τ z n‖ ≤ w375114 c R n := by
  rw [w909488, w023310, w375114, ← Real.exp_sum, Real.exp_le_exp, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h1 : (w684624 n ⬝ᵥ τ *ᵥ w684624 n / 2 + w684624 n ⬝ᵥ z).im =
      ((fun i => (n i : ℝ)) ⬝ᵥ τ.map im *ᵥ fun i => (n i : ℝ)) / 2 + ∑ i, n i * (z i).im := by
    simp [dotProduct, mulVec, w252276]
  have h2 : -∑ i, 2 * R * ((|n i| : ℤ) : ℝ) ≤ 2 * ∑ i, n i * (z i).im := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have a := ((abs_im_le_norm (z i)).trans (norm_le_pi_norm z i)).trans hz
    have b := neg_abs_le (n i * (z i).im)
    rw [abs_mul] at b
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left a (abs_nonneg (n i : ℝ))]
  rw [h1]
  nlinarith [hc fun i => (n i : ℝ), Real.pi_pos]
theorem w483592 {τ : w300491 g} (h : τ ∈ w499241 g) (z : Fin g → ℂ) : Summable fun n => ‖w909488 τ z n‖ := by
  obtain ⟨c, hc, H⟩ := w982392 h.2
  exact (w935561 hc ‖z‖).of_nonneg_of_le (fun _ => norm_nonneg _) (w951935 H le_rfl)
theorem w942234 {τ : w300491 g} (h : τ ∈ w499241 g) (y : w613553 g → ℂ) : Summable fun n => ‖term τ y n‖ := by
  simp only [w510315 h.1, norm_mul]; exact (w483592 h _).mul_left _
theorem w623591 {κ : Type} [Fintype κ] {f : (κ → ℂ) → ℂ} (h : Differentiable ℂ f) : w932335 f :=
  ⟨h.continuous, fun p q => h.comp (by fun_prop)⟩
theorem w962257 {τ : w300491 g} (h : τ ∈ w499241 g) : w932335 fun z => ∑' n, w909488 τ z n := by
  obtain ⟨c, hc, H⟩ := w982392 h.2
  have ht : ∀ n, w932335 fun z => w909488 τ z n := fun n => w623591 (by unfold w909488 dotProduct; fun_prop)
  refine ⟨continuous_iff_continuousAt.2 fun z => ?_, fun p q ζ => ?_⟩
  · exact (continuousOn_tsum (s := Metric.ball 0 (‖z‖ + 1)) (fun n => (ht n).1.continuousOn) (w935561 hc _)
      fun n x hx => w951935 H (mem_ball_zero_iff.1 hx).le n).continuousAt
      (Metric.isOpen_ball.mem_nhds (by simp))
  · refine (differentiableOn_tsum_of_summable_norm (U := Metric.ball 0 (‖ζ‖ + 1))
      (w935561 hc (‖p‖ + (‖ζ‖ + 1) * ‖q‖)) (fun n => ((ht n).2 p q).differentiableOn) Metric.isOpen_ball
      fun n x hx => w951935 H ((norm_add_le _ _).trans ?_) n).differentiableAt
      (Metric.isOpen_ball.mem_nhds (by simp))
    rw [norm_smul]; gcongr; exact (mem_ball_zero_iff.1 hx).le
theorem w689125 {τ : w300491 g} (h : τ ∈ w499241 g) : w932335 (w864701 τ) := by
  unfold w864701
  simp only [w510315 h.1, tsum_mul_left]
  refine (w623591 (by unfold mulVec dotProduct Function.comp; fun_prop)).mul ?_
  have := (w962257 h).comp (LinearMap.funLeft ℂ ℂ (Sum.inl : _ → w613553 g) - τ.mulVecLin ∘ₗ LinearMap.funLeft ℂ ℂ Sum.inr) 0
  simp only [add_zero] at this; exact this
theorem w235055 {τ : w300491 g} (h : τ ∈ w499241 g) : w864701 τ ≠ 0 := by
  intro h0
  have := w020096 (w483592 h 0) id (fun t => by
    refine Eq.trans ?_ (congrFun h0 (Sum.elim (v054026 t) 0))
    simp [w864701, term, w909488, w958366]) 0
  have h2 := this.unique (hasSum_single (0 : Fin g → ℤ) fun b hb => by simp [hb.symm])
  simp [w909488, w287139] at h2
theorem w104985 (l1 : v804937) {τ : w300491 g} (h : τ ∈ w499241 g) (v : w613553 g → ℂ) :
    v708981 (w040329 τ) *ᵥ v = I • v ↔ ∃ w, v = Sum.elim (τ *ᵥ w) w := by
  have h1 : ∀ w, v708981 (w040329 τ) *ᵥ Sum.elim (τ *ᵥ w) w = I • Sum.elim (τ *ᵥ w) w := fun w => by
    have := congrArg (· *ᵥ w) ((((l1 g).1 τ h).2.2.2.2 _).2 rfl)
    simp only [← mulVec_mulVec, smul_mulVec, fromRows_mulVec, one_mulVec] at this
    exact this
  refine ⟨fun w573381 => ⟨v ∘ .inr, ?_⟩, by rintro ⟨w, rfl⟩; exact h1 w⟩
  set z := v ∘ .inl - τ *ᵥ (v ∘ .inr) with hz
  have e : v - Sum.elim (τ *ᵥ (v ∘ .inr)) (v ∘ .inr) = Sum.elim z 0 := by ext (i | i) <;> simp [hz]
  have h2 : v708981 (w040329 τ) *ᵥ Sum.elim z 0 = I • Sum.elim z 0 := by rw [← e, mulVec_sub, w573381, h1, smul_sub]
  have h3 : v708981 (τ.map im)⁻¹ *ᵥ z = 0 := by
    ext i; simpa [w040329, mulVec, dotProduct, w399747] using congrFun h2 (.inr i)
  have h4 : z = 0 := by
    have := congrArg (v708981 (τ.map im) *ᵥ ·) h3
    simpa [← map_mul, mul_nonsing_inv _ h.2.det_pos.ne'.isUnit] using this
  rw [← sub_eq_zero, e, h4]; simp
theorem w335355 (l1 : v804937) {τ : w300491 g} (h : τ ∈ w499241 g) : w194980 (J (Fin g) ℤ) w344779 (w040329 τ) (w864701 τ) := by
  have hH : w864701 τ ∈ v549765 (J (Fin g) ℤ) (w040329 τ) := ⟨w689125 h, fun v w573381 => by
    obtain ⟨w, rfl⟩ := (w104985 l1 h v).1 w573381; exact w695677 h.1 w⟩
  have hL : ∀ m, L (J (Fin g) ℤ) (w684624 m) (w864701 τ) = w344779 m • w864701 τ := fun m => w621164.2 (w177974 τ m)
  have A : ∀ f ∈ v549765 (J (Fin g) ℤ) (w040329 τ), (∀ m, L (J (Fin g) ℤ) (w684624 m) f = w344779 m • f) →
      w932335 (fun z => f (Sum.elim z 0)) ∧ w949109 (fun z => f (Sum.elim z 0)) ∧
        (v588094 (fun z => f (Sum.elim z 0)) 0 = 0 → f = 0) := fun f hf hl => by
    have hx := fun w => hf.2 _ ((w104985 l1 h _).2 ⟨w, rfl⟩)
    have a1 : w932335 (fun z => f (Sum.elim z 0)) := by
      convert hf.1.comp (fromRows (1 : w300491 g) (0 : w300491 g)).mulVecLin 0 using 3
      ext (i | i) <;> simp
    have a2 : w949109 (fun z => f (Sum.elim z 0)) := fun z m => by
      have := w621164.1 (hl (Sum.elim m 0)) (Sum.elim z 0)
      have e : w684624 (Sum.elim m 0 : w613553 g → ℤ) = Sum.elim (w684624 m) 0 := by ext (i | i) <;> simp [w252276]
      rw [e, w825177] at this
      simpa [← Sum.elim_add_add, w344779, w287139] using this
    refine ⟨a1, a2, fun h0 => funext fun y => ?_⟩
    have a3 := w415531 a1 a2 (fun n => ⟨ex (w684624 n ⬝ᵥ τ *ᵥ w684624 n / 2), τ *ᵥ (-w684624 n), fun z => by
      have w747348 := w621164.1 (hl (Sum.elim 0 n)) (Sum.elim z 0)
      have e : w684624 (Sum.elim 0 n : w613553 g → ℤ) = Sum.elim (0 : Fin g → ℂ) (w684624 n) := by ext (i | i) <;> simp [w252276]
      have w583709 := hx (-w684624 n) (Sum.elim z (w684624 n))
      rw [e, w825177] at w747348
      rw [w825177] at w583709
      simp only [← Sum.elim_add_add, w344779, Sum.elim_comp_inl, Sum.elim_comp_inr, add_zero, zero_add, map_zero,
        zero_dotProduct, zero_div, w287139, neg_zero, one_mul, add_neg_cancel] at w747348 w583709
      rw [add_comm, w583709, w747348, ← mul_assoc, ← mul_assoc, ← w958366, ← w958366]
      congr 2
      simp only [mulVec_neg, neg_dotProduct, dotProduct_comm (τ *ᵥ w684624 n)]
      ring⟩) h0
    have := hx (y ∘ .inr) (Sum.elim (y ∘ .inl - τ *ᵥ (y ∘ .inr)) 0)
    rw [a3, mul_zero, ← Sum.elim_add_add] at this
    simpa using this
  refine ⟨w911025, ((l1 g).1 τ h).1, by rw [w879750]; exact ((l1 g).1 τ h).2.1, fun m => ?_, hH, hL, w235055 h,
    fun f hf hl => ?_⟩
  · rw [w344779, ← w958366, add_halves, w951634, w158689]
  · obtain ⟨a1, a2, a3⟩ := A _ hH hL
    obtain ⟨w747348, w583709, -⟩ := A f hf hl
    have h0 := fun h' => w235055 h (a3 h')
    set c := v588094 (fun z => f (Sum.elim z 0)) 0 / v588094 (fun z => w864701 τ (Sum.elim z 0)) 0 with hc
    refine ⟨c, sub_eq_zero.1 ((A _ (sub_mem hf (Submodule.smul_mem _ c hH)) fun m => ?_).2.2 ?_)⟩
    · rw [map_sub, map_smul, hl, hL, smul_sub, smul_comm]
    · have := MeasureTheory.integral_sub (w998095 w747348.1 w583709 0) ((w998095 a1.1 a2 0).const_mul c)
      rw [MeasureTheory.integral_const_mul] at this
      refine this.trans ?_
      change v588094 _ 0 - c * v588094 _ 0 = 0
      rw [hc, div_mul_cancel₀ _ h0, sub_self]

end w810138.w994896
