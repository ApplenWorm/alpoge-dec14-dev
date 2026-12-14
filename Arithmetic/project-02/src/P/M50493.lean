import P.M65550
import P.M55407

open w403962.w730371
namespace w403962.w732699

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ}

section
open MeasureTheory Filter Topology

variable {k : ℝ} {F : w340506 n → ℂ}

noncomputable def w579731 (k : ℝ) (F : w340506 n → ℂ) (a : n → ℝ) (l : n → ℤ) : ℂ :=
  ∫ x in w848755 0,
    w244397 (-(k * (w903786 a ⬝ᵥ w903786 x) + 2 * (w111764 l ⬝ᵥ w903786 x))) *
    F (a, x)

structure w962226 (k : ℝ) (F : w340506 n → ℂ) : Prop where
  p₁ : ∀ a x m, F (a, x + w509488 m) = w244397 (k * (w903786 a ⬝ᵥ w111764 m)) * F (a, x)
  p₂ : ∀ x m, F (w509488 m, x) = w244397 (-(k * (w111764 m ⬝ᵥ w903786 x))) * F (0, x)

omit [DecidableEq n] in
theorem w157390 (a b : n → ℝ) :
    ((a ⬝ᵥ b : ℝ) : ℂ) = w903786 a ⬝ᵥ w903786 b := by simp [dotProduct, w903786]

omit [DecidableEq n] in
theorem w806855 {e : (n → ℤ) × (n → ℤ) → ℤ} (he : ∀ l, l.1 ⬝ᵥ l.2 = 0 →
    e l = 0)
    (h : ∀ l, w360844 k (w099752 l) F = (-1 : ℂ) ^ e l • F) : w962226 k F := by
  have l1 (m : n → ℤ) : w099752 (0, m) = (0, w509488 m) := by
    ext i <;> simp [w099752, w509488]
  have w079641 (m : n → ℤ) : w099752 (m, 0) = (w509488 m, 0) := by
    ext i <;> simp [w099752, w509488]
  refine ⟨fun a x m => ?_, fun x m => ?_⟩
  · have := congrFun (h (0, m)) (a, x)
    rw [he _ (by simp), zpow_zero, one_smul, w360844, l1, w040172] at this
    simp only [zero_dotProduct, zero_sub, ofReal_neg, w157390, w837696,
      Prod.mk_add_mk, add_zero] at this
    rw [← this, ← mul_assoc, ← w928827, dotProduct_comm]
    simp [w922061]
  · have := congrFun (h (m, 0)) (0, x)
    rw [he _ (by simp), zpow_zero, one_smul, w360844, w079641, w040172] at this
    simp only [zero_dotProduct, sub_zero, w157390, w837696,
      Prod.mk_add_mk, add_zero, zero_add] at this
    rw [← this, ← mul_assoc, ← w928827]
    simp [w922061]

theorem w047916 (h : w021954 Ω) (hF : w547856 Ω k F)
    (hi : w962226 k F) (a : n → ℝ) (l : n → ℤ) :
    w579731 k F a l = w244397 (k * (w903786 a ⬝ᵥ Ω *ᵥ w903786 a) + 2 *
      (w111764 l ⬝ᵥ Ω *ᵥ w903786 a)) * w579731 k F 0 l := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨P, hP⟩ := h.w643088
  have p (z : n → ℂ) (m : n → ℤ) : f (z + w111764 m) = f z := by
    obtain ⟨⟨a, x⟩, rfl⟩ := P.surjective z
    have := hi.p₁ a x m
    simp only [e, w635763, w020947, w837696, ← add_assoc] at this
    rw [dotProduct_add _ _ (w111764 m), mul_add, w928827, mul_comm (w244397 _),
      mul_assoc] at this
    simpa only [hP, w635763] using mul_left_cancel₀ (w660276 _)
      (mul_left_cancel₀ (w660276 _) this)
  have c := w278682 (h := fun z =>
    w244397 (-(2 * (w111764 l ⬝ᵥ z))) * f z)
    (w261537 isOpen_univ (Differentiable.differentiableOn (by
      refine (w230902.comp ?_).mul hf
      unfold dotProduct
      fun_prop))) (fun z m => by
      rw [p, dotProduct_add, mul_add, neg_add, w928827, ← mul_neg _ (_ ⬝ᵥ w111764 m),
        ← dotProduct_neg, show -w111764 m = w111764 (-m) from funext fun i => by
          simp [w111764], w666130, mul_one])
    (Ω *ᵥ w903786 a)
  simp only [w579731, e, w635763, w433723, mulVec_zero, zero_dotProduct,
    mul_zero, zero_add, w922061, one_mul]
  rw [← c, ← integral_const_mul]
  congr 1
  funext x
  rw [← mul_assoc, ← mul_assoc, ← w928827, ← w928827]
  simp only [dotProduct_add]
  ring_nf

theorem w528597 {k : ℕ} (hk : k ≠ 0) (h : w021954 Ω)
    (hF : w547856 Ω k F) (hi : w962226 k F)
    (h0 : ∀ r : n → Fin k, w579731 k F 0 (fun i => r i) = 0) : F = 0 := by
  have w450000 : (0 : ℤ) < k := by omega
  have h1 (l : n → ℤ) : w579731 k F 0 l = 0 := by
    let r : n → Fin k := fun i => ⟨(l i % k).toNat, by
      have := Int.emod_lt_of_pos (l i) w450000
      have := Int.emod_nonneg (l i) w450000.ne'
      omega⟩
    have e : w111764 l = w111764 (fun i => r i) + (k : ℂ) • w111764 fun i =>
      l i / k := funext fun i => by
      have h2 : l i = (r i : ℕ) + k * (l i / k) := by
        simp only [r, Int.toNat_of_nonneg (Int.emod_nonneg (l i) w450000.ne'), Int.emod_add_mul_ediv]
      simp only [w111764, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact_mod_cast h2
    have := w047916 h hF hi (w509488 fun i => l i / k) fun i => r i
    rw [h0, mul_zero] at this
    rw [← this, w579731, w579731]
    congr 1
    funext x
    rw [hi.p₂, ← mul_assoc, ← w928827, e, w837696, w433723]
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct, ofReal_natCast]
    ring_nf
  funext ⟨a, x⟩
  have c := hF.v887515
  have := w153468 (g := fun x =>
    w244397 (-(k * (w903786 a ⬝ᵥ w903786 x))) * F (a, x)) (fun x m => by
    simp only [hi.p₁, w020947, w837696, dotProduct_add, ← mul_assoc,
      ← w928827, ofReal_natCast]
    ring_nf) (by fun_prop) fun l => by
      have := w047916 h hF hi a l
      rw [h1, mul_zero] at this
      simpa only [w579731, ← mul_assoc, ← w928827, neg_add, add_comm,
        ofReal_natCast] using this
  exact (mul_eq_zero.1 (congrFun this x)).resolve_left (w660276 _)

omit [DecidableEq n] in
theorem w212549 {α : Type} [Fintype α] {F : α → w340506 n → ℂ} (c : ∀ i,
    Continuous (F i)) (g : α → ℂ)
    (a : n → ℝ) (l : n → ℤ) :
      w579731 k (∑ i, g i • F i) a l = ∑ i, g i * w579731 k (F i) a l := by
  simp only [w579731, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← integral_const_mul, mul_left_comm _ (g _)]
  exact integral_finsetSum _ fun i _ => w939461 (by have := c i; fun_prop)

omit [DecidableEq n] in
theorem w962226.v078602 {α : Type} [Fintype α] {F : α → w340506 n → ℂ} (h : ∀ i,
    w962226 k (F i)) (g : α → ℂ) :
    w962226 k (∑ i, g i • F i) :=
  ⟨fun a x m => by simp [(h _).p₁, Finset.mul_sum, mul_left_comm],
    fun x m => by simp [(h _).p₂, Finset.mul_sum, mul_left_comm]⟩

theorem w640492 {α : Type} [Fintype α] {F : α → w340506 n → ℂ} (h : ∀ i,
    w547856 Ω k (F i)) (g : α → ℂ) :
    w547856 Ω k (∑ i, g i • F i) :=
  Finset.sum_induction _ (w547856 Ω k) (fun _ _ => w547856.add) ⟨0,
    differentiable_const _, by simp⟩
    fun i _ => (h i).smul _

theorem w772252 (h : w021954 Ω) : w962226 1 (w498431 Ω) :=
  w806855 (fun _ => id) h.w065110

theorem w224492 (h : w021954 Ω) (a : n → ℝ) :
    w579731 1 (w498431 Ω) a 0 = w244397 (w903786 a ⬝ᵥ Ω *ᵥ w903786 a) := by
  have z : w111764 (0 : n → ℤ) = 0 := funext fun i => by simp [w111764]
  have e (l : n → ℤ) (x : n → ℝ) :
    w244397 (w111764 l ⬝ᵥ (Ω *ᵥ w111764 l + 2 • w903786 x)) =
      w244397 (w111764 l ⬝ᵥ Ω *ᵥ w111764 l) * w244397
        (2 * (w111764 l ⬝ᵥ w903786 x)) := by
    rw [dotProduct_add, w928827, dotProduct_smul, nsmul_eq_mul, Nat.cast_ofNat]
  have n1 (l : n → ℤ) (x : n → ℝ) : ‖w244397 (2 * (w111764 l ⬝ᵥ w903786 x))‖ = 1 := by
    rw [← w837696, ← w157390, w244397, norm_exp]
    simp
  have w570428 (l : n → ℤ) : ‖w244397 (w111764 l ⬝ᵥ Ω *ᵥ w111764 l)‖ =
      Real.exp (-(Real.pi * (w509488 l ⬝ᵥ Ω.map im *ᵥ w509488 l))) := by
    rw [w244397, norm_exp]
    simp [w111764, w509488, dotProduct, mulVec]
  have h1 : w579731 1 (w498431 Ω) 0 0 = 1 := by
    simp only [w579731, w498431, w798998, w635763, w433723, z,
      zero_dotProduct, mulVec_zero, mul_zero, zero_add,
      neg_zero, w922061, one_mul]
    change ∫ x in w848755 0, ∑' l :
      n → ℤ, w244397 (w111764 l ⬝ᵥ (Ω *ᵥ w111764 l + 2 • w903786 x)) = 1
    simp only [e]
    rw [← integral_tsum_of_summable_integral_norm (fun l => w939461 (by fun_prop)) (by
      simpa [n1, w570428, measureReal_def, w272460] using w653092 h.2)]
    simp only [integral_const_mul, w017369]
    rw [tsum_eq_single 0 fun l hl => by simp [hl]]
    simp [z, w922061]
  rw [w047916 h h.w515119 (w772252 h),
    h1]
  simp [z]

theorem w642243 {q : ℂ → ℂ} {q' τ : ℂ} (h : HasDerivAt q q' τ) :
    HasDerivAt (fun u => w244397 (q u)) (Real.pi * I * q' * w244397 (q τ)) τ := by
  rw [mul_comm]
  exact (h.const_mul _).cexp

end

theorem w021954.w071314 (h : w021954 Ω) : w498431 Ω ≠ 0 := by
  intro e
  have := w224492 h 0
  rw [e] at this
  exact w660276 _ (this.symm.trans (by simp [w579731]))

theorem w021954.w666902 (h : w021954 Ω) {k : ℕ} (hk : k ≠ 0)
    {α : Type} [Fintype α] {F : α → w340506 n → ℂ}
    (hF : ∀ i, w547856 Ω k (F i))
    (hl : ∀ i l, w360844 k (w099752 l) (F i) = (-1 : ℂ) ^ (k * (l.1 ⬝ᵥ l.2)) • F i)
    (hi : LinearIndependent ℂ F) : Fintype.card α ≤ k ^ Fintype.card n := by
  have w674330 := fun i => w806855 (k := k) (e := fun l =>
    k * (l.1 ⬝ᵥ l.2)) (fun l e => by simp [e]) (hl i)
  have : LinearIndependent ℂ fun i (r : n → Fin k) => w579731 k (F i) 0 fun j => r j :=
    Fintype.linearIndependent_iff.2 fun g hg => Fintype.linearIndependent_iff.1 hi g
      (w528597 hk h (w640492 hF g)
        (w962226.v078602 w674330 g) fun r => by
        rw [w212549 fun i => (hF i).v887515]
        simpa using congrFun hg r)
  simpa using this.fintype_card_le_finrank

theorem w021954.w856725 (h : w021954 Ω) {F : w340506 n →
    ℂ} (hF : w547856 Ω 1 F)
    (hl : ∀ l, w360844 1 (w099752 l) F = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) • F) :
      ∃ c : ℂ, F = c • w498431 Ω := by
  have h1 : ∀ i : Fin 2, w547856 Ω 1 (![F, w498431 Ω] i) :=
    Fin.forall_fin_two.2 ⟨hF, h.w515119⟩
  have h2 : ∀ i : Fin 2, w962226 1 (![F, w498431 Ω] i) :=
    Fin.forall_fin_two.2 ⟨w806855 (fun _ => id) hl,
      w772252 h⟩
  have := w528597 (k := 1) one_ne_zero h (F := ∑ i,
    ![1, -w579731 1 F 0 0] i • ![F, w498431 Ω] i)
    (by rw [Nat.cast_one]; exact w640492 h1 _) (by
      rw [Nat.cast_one]; exact w962226.v078602 h2 _) fun r => by
      rw [Nat.cast_one, w212549 fun i => (h1 i).v887515,
        show (fun i => ((r i : ℕ) : ℤ)) = 0 from funext fun i => by simp]
      simp [w224492 h, w433723, w922061]
  exact ⟨w579731 1 F 0 0, by simpa [add_neg_eq_zero] using this⟩

theorem w492968 {U : Set ℂ} (hU : IsOpen U) {W : ℂ → Matrix n n ℂ}
    (hW : ∀ i j, DifferentiableOn ℂ (fun u => W u i j) U) (h : ∀ u ∈ U,
      w021954 (W u)) {τ c : ℂ}
    (hτ : τ ∈ U) (k : ∀ a, w221534 a → deriv (fun u => w498431 (W u) a) τ = c * w498431
      (W τ) a) (i j : n) :
    deriv (fun u => W u i j) τ = 0 := by
  let Φ : ℂ × (n → ℂ) × (n → ℂ) → ℂ := fun z =>
    w244397 (z.2.1 ⬝ᵥ (W z.1 *ᵥ z.2.1 + z.2.2)) * w798998 (W z.1) (W z.1 *ᵥ z.2.1 + z.2.2)
  have o : IsOpen (U ×ˢ (Set.univ : Set ((n → ℂ) × (n → ℂ)))) := hU.prod isOpen_univ
  have w (i j) : DifferentiableOn ℂ (fun z : ℂ × (n → ℂ) × (n → ℂ) => W z.1 i j) (U ×ˢ Set.univ) :=
    (hW i j).comp differentiableOn_fst fun _ hz => hz.1
  have w617143 : DifferentiableOn ℂ (fun z : ℂ × (n → ℂ) × (n → ℂ) => W z.1 *ᵥ z.2.1 + z.2.2)
      (U ×ˢ Set.univ) := differentiableOn_pi.2 fun i => by
    simp only [Pi.add_apply, mulVec, dotProduct]
    exact (DifferentiableOn.fun_sum fun j _ => (w i j).fun_mul (by fun_prop)).fun_add (by fun_prop)
  have w464246 : AnalyticOnNhd ℂ Φ (U ×ˢ Set.univ) :=
    (w261537 o (w230902.comp_differentiableOn
      (DifferentiableOn.fun_sum fun j _ => DifferentiableOn.fun_mul (by fun_prop)
        (differentiableOn_pi.1 w617143 j)))).mul (w196187 o w w617143 fun z hz => h _ hz.1)
  have e1 : (fun a : w340506 n => fderiv ℂ Φ (τ, w903786 a.1, w903786 a.2) (1,
    0)) = fun a => c * w498431 (W τ) a :=
    Continuous.ext_on w573691 ((w592955 w464246).comp_continuous
      (f := fun a : w340506 n => (τ, w903786 a.1, w903786 a.2)) (by
        fun_prop) fun _ => ⟨hτ, trivial⟩)
      (continuous_const.mul (h τ hτ).w515119.v887515)
      fun a ha => (w033299 w464246 hτ (w903786 a.1,
        w903786 a.2)).deriv.symm.trans (k a ha)
  let D : Matrix n n ℂ := of fun i j => deriv (fun u => W u i j) τ
  have e2 (a : n → ℝ) : Real.pi * I * (w903786 a ⬝ᵥ D *ᵥ w903786 a) = c := by
    have d1 := w170739 hU w464246 (p := fun x => (w903786 a, w903786 x))
      (by fun_prop)
      (w := fun x =>
        w244397 (-((1 : ℝ) * (w903786 a ⬝ᵥ w903786 x) + 2 *
          (w111764 0 ⬝ᵥ w903786 x)))) (by fun_prop) hτ
    have d2 : HasDerivAt (fun u => w903786 a ⬝ᵥ W u *ᵥ w903786 a)
      (w903786 a ⬝ᵥ D *ᵥ w903786 a) τ :=
      HasDerivAt.fun_sum fun i _ => (HasDerivAt.fun_sum fun j _ =>
        ((hW i j).hasDerivAt (hU.mem_nhds hτ)).mul_const _).const_mul _
    have d3 := d1.unique ((w642243 d2).congr_of_eventuallyEq
      (Filter.mem_of_superset (hU.mem_nhds hτ) fun u hu => w224492 (h u hu) a))
    simp only [fun x => congrFun e1 (a, x), mul_left_comm _ c,
      MeasureTheory.integral_const_mul] at d3
    change c * w579731 1 (w498431 (W τ)) a 0 = _ at d3
    rw [w224492 (h τ hτ)] at d3
    exact (mul_right_cancel₀ (w660276 _) d3).symm
  have c0 : c = 0 := by simpa [w433723] using (e2 0).symm
  have s : D.IsSymm := IsSymm.ext fun i j => Filter.EventuallyEq.deriv_eq
    (Filter.mem_of_superset (hU.mem_nhds hτ) fun u hu => (h u hu).1.apply i j)
  exact congrFun (congrFun (w288854 s fun a => by simpa [c0] using e2 a) i) j

end w403962.w732699
