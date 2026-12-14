import P.M31669

set_option autoImplicit false
noncomputable section
namespace w581521.L
open Matrix Finset
open NormedSpace (exp)
variable {n : ℕ} {L : w148367 n} {y y' z Y Y' b v : Fin n → ℝ} {m μ : ℝ} {ι : Type} [Fintype ι] {e : ι → Fin n → ℝ}

variable (L) in
def w357067 (y : Fin n → ℝ) (e : ι → Fin n → ℝ) (τ : ι → ℝ) : Fin n → ℝ := ∑ i, τ i • v054026 L y (e i)
variable (L) in
def w253539 (y : Fin n → ℝ) (e : ι → Fin n → ℝ) : Fin n → ℝ := y - ∑ j, (e j + w178655 L y *ᵥ e j)
theorem w835098.v452230 (o : w835098 L y e) (i : ι) : ad L ℝ (v054026 L y (e i)) *ᵥ e i = e i := by
  rw [v054026, w758509, smul_mulVec, o.sl2]; module
theorem w835098.v799816 (o : w835098 L y e) {i j : ι} (d : i ≠ j) : ad L ℝ (v054026 L y (e i)) *ᵥ e j = 0 := by
  rw [v054026, w758509, smul_mulVec, w343292, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, (o.w067924 i j).1, w605519 _ (e j),
    (o.w067924 j i).2 d.symm]
  simp
theorem w835098.v501544 (o : w835098 L y e) (τ : ι → ℝ) (j : ι) : ad L ℝ (w357067 L y e τ) *ᵥ e j = τ j • e j := by
  rw [w357067, w963047, sum_mulVec, sum_eq_single j (fun i _ d => by rw [w758509, smul_mulVec, o.v799816 d, smul_zero]) (by simp), w758509,
    smul_mulVec, o.v452230]
variable (h : y ∈ w715738 L)
include h
theorem w434698 (τ : ι → ℝ) : w728383 L y (w357067 L y e τ) := by
  rw [w728383, w357067, mulVec_sum, ← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by rw [mulVec_smul, w811835 h, smul_neg]
theorem w746611 : w178655 L y *ᵥ w253539 L y e = w253539 L y e := by
  simp only [w253539, mulVec_sub, w805931, mulVec_sum, mulVec_add, v594492 h, add_comm]
namespace w835098
variable (o : w835098 L y e) (τ : ι → ℝ)
include o
theorem v229546 (j : ι) : ad L ℝ (w357067 L y e τ) *ᵥ w178655 L y *ᵥ e j = -τ j • w178655 L y *ᵥ e j := (w434698 h τ).w648953 h (o.v501544 τ j)
theorem v073874 (i : ι) : ad L ℝ (w253539 L y e) *ᵥ w178655 L y *ᵥ e i = 0 := by
  rw [← w746611 h, ← (w582246 h.1).w059037, show ad L ℝ (w253539 L y e) *ᵥ e i = 0 from o.w433116 i, mulVec_zero]
theorem v750528 : ad L ℝ (w357067 L y e τ) *ᵥ w253539 L y e = (0 : ℝ) • w253539 L y e := by
  rw [w605519, w357067, mulVec_sum, sum_eq_zero, neg_zero, zero_smul]
  intro i _
  rw [v054026, mulVec_smul, mulVec_smul, v511422, o.v073874 h, show ad L ℝ (w253539 L y e) *ᵥ e i = 0 from o.w433116 i, w611040]
  simp
theorem v674267 (τ' : ι → ℝ) : ad L ℝ (w357067 L y e τ) *ᵥ w357067 L y e τ' = 0 := by
  nth_rw 2 [w357067]
  rw [mulVec_sum]
  exact sum_eq_zero fun i _ => by rw [v054026, mulVec_smul, mulVec_smul, w533350 (o.v501544 τ i) (o.v229546 h τ i)]; simp
theorem v987712 (c : w609625 (w814766 L y) (ad L ℝ (w357067 L y e τ))) (f : ℝ → ℝ) :
    c.F f *ᵥ y = f 0 • w253539 L y e + ∑ i, (f (τ i) • e i + f (-τ i) • w178655 L y *ᵥ e i) := by
  rw [← c.v987712 (o.v750528 h τ), w253539, mulVec_sub, mulVec_sum]
  simp only [mulVec_add, c.v987712 (o.v501544 τ _), c.v987712 (o.v229546 h τ _), sub_add_cancel]
theorem le (z : 0 ≤ μ) (t : ∀ i, |τ i| ≤ μ) (k : ad L ℝ (w357067 L y e τ) *ᵥ v = m • v) (d : v ≠ 0) : m ≤ μ :=
  (w434698 h τ).le h z (Set.mem_of_eq_of_mem (sub_add_cancel y _).symm (add_mem
    (Submodule.subset_span ⟨0, neg_nonpos.2 z, o.v750528 h τ⟩) (sum_mem fun i _ => add_mem
      (Submodule.subset_span ⟨_, (abs_le.1 (t i)).1, o.v501544 τ i⟩)
      (Submodule.subset_span ⟨_, neg_le_neg (abs_le.1 (t i)).2, o.v229546 h τ i⟩)))) k d
theorem v494659 (z : 0 ≤ μ) (t : ∀ i, |τ i| ≤ μ) (k : ad L ℝ (w357067 L y e τ) *ᵥ v = m • v) (d : v ≠ 0) : -m ≤ μ :=
  o.le h τ z t ((w434698 h τ).w648953 h k) fun q => d (by rw [← v594492 h v, q, mulVec_zero])
theorem nil' (t : ∀ i, |τ i| ≤ 1) (k : ad L ℝ (w357067 L y e τ) *ᵥ v = (1 : ℝ) • v) : ad L ℝ v ^ 3 = 0 := by
  obtain ⟨c⟩ := w240553 (w396750 h) ((w434698 (e := e) h τ).sym h)
  refine c.ext' fun a _ u q => by_contra fun d => ?_
  rw [zero_mulVec, pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at d
  linarith [o.le h τ zero_le_one t (w533350 k (w533350 k (w533350 k q))) d,
    o.v494659 h τ zero_le_one t q fun w => d (by simp only [w, mulVec_zero])]
theorem v509967 (s t : Finset ι) (d : Disjoint s t) : ad L ℝ (∑ i ∈ s, e i + ∑ i ∈ t, w178655 L y *ᵥ e i) ^ 3 = 0 := by
  classical
  refine o.nil' h (fun i => if i ∈ s then 1 else -1) (fun i => by split_ifs <;> simp) ?_
  rw [mulVec_add, mulVec_sum, mulVec_sum, one_smul]
  exact congrArg₂ (· + ·) (sum_congr rfl fun i a => by rw [o.v501544, if_pos a, one_smul])
    (sum_congr rfl fun i a => by rw [o.v229546 h, if_neg (disjoint_right.1 d a), neg_neg, one_smul])
theorem w836540 (t : ∀ i, |τ i| < 1) : (w814766 L y * (1 - ad L ℝ (w357067 L y e τ))).PosDef := by
  obtain ⟨c⟩ := w240553 (w396750 h) ((w434698 (e := e) h τ).sym h)
  have := c.pos (1 - id) fun a q => by
    obtain ⟨v, d, k⟩ := c.w648953 a q
    exact sub_pos.2 ((o.le h τ (norm_nonneg τ) (norm_le_pi_norm τ) k d).trans_lt ((pi_norm_lt_iff one_pos).2 t))
  rwa [map_sub, map_one, c.id] at this
end w835098
omit h in
theorem w623490 {Q : Matrix (Fin n) (Fin n) ℝ} (c : w609625 Q (ad L ℝ Y)) :
    exp (ad L ℝ Y) = c.F Real.exp ∧ exp (-ad L ℝ Y) = c.F (Real.exp ∘ Neg.neg) :=
  ⟨(congrArg exp c.id.symm).trans (c.exp id), (congrArg exp (by rw [map_neg, c.id])).trans (c.exp (-id))⟩
omit h in
theorem w426225 (A : Matrix (Fin n) (Fin n) ℝ) : exp A * exp (-A) = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_right, add_neg_cancel, NormedSpace.exp_zero]
theorem w835098.v233583 (o : w835098 L y e) (τ l : ι → ℝ) (t : ∀ i, (1 - τ i) * Real.exp (l i) = 1 + τ i) :
    (1 - ad L ℝ (w357067 L y e τ)) *ᵥ exp (ad L ℝ (w357067 L y e l)) *ᵥ y = (1 + ad L ℝ (w357067 L y e τ)) *ᵥ y := by
  obtain ⟨c⟩ := w240553 (w396750 h) ((w434698 (e := e) h l).sym h)
  have := o.v987712 h l c 1
  rw [map_one, one_mulVec] at this
  rw [(w623490 c).1, o.v987712 h, congrArg (1 + ad L ℝ (w357067 L y e τ)).mulVec this]
  simp only [sub_mulVec, add_mulVec, one_mulVec, mulVec_add, mulVec_sum, mulVec_smul, o.v501544, o.v229546 h, o.v750528 h, Real.exp_zero,
    Pi.one_apply, one_smul, zero_smul, add_zero, sub_zero]
  refine congrArg _ (sum_congr rfl fun i _ => ?_)
  have k : (1 + τ i) * Real.exp (-l i) = 1 - τ i := by rw [← t, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  linear_combination (norm := module) t i • e i + k • w178655 L y *ᵥ e i
theorem w728383.ex (p : w728383 L y Y) : w954675 L (exp (ad L ℝ Y)) ∧ exp (ad L ℝ Y) * w178655 L y = w178655 L y * exp (-ad L ℝ Y) ∧
    (w814766 L y * exp (-ad L ℝ Y)).PosDef ∧ ∀ b, ad L ℝ Y *ᵥ b = 0 → exp (ad L ℝ Y) *ᵥ b = b := by
  obtain ⟨c⟩ := w240553 (w396750 h) (p.sym h)
  rw [(w623490 c).1, (w623490 c).2]
  refine ⟨c.v777704 (f := (AddMonoidHom.mulLeft (c.F Real.exp)).comp (w447472 L ℝ).toAddMonoidHom)
    (g := (AddMonoidHom.mulRight (c.F Real.exp)).comp (w447472 L ℝ ∘ₗ mulVecLin (c.F Real.exp)).toAddMonoidHom) fun a _ u k => ?_,
    c.w731930 c (fun _ _ _ k => p.w648953 h k) _, c.pos _ fun _ _ => Real.exp_pos _, fun b k => by
      rw [c.v987712 (k.trans (zero_smul ℝ b).symm), Real.exp_zero, one_smul]⟩
  change _ * ad L ℝ u = ad L ℝ (_ *ᵥ u) * _
  rw [c.w731930 c (φ := (a + ·)) fun _ _ _ k' => w533350 k k', c.v987712 k, w758509, smul_mul_assoc, ← mul_smul_comm, ← map_smul]
  exact congrArg _ (c.ext _ _ fun x _ => Real.exp_add a x)
theorem w728383.w877376 (p : w728383 L y Y) : exp (ad L ℝ Y) *ᵥ y ∈ w715738 L := (p.ex h).1.w715738 (w426225 _) h
theorem w133764 (h' : y' ∈ w715738 L) : ∃ Y, w728383 L y Y ∧ ∃ z ∈ w715738 L, w178655 L z = w178655 L y ∧ y' = exp (ad L ℝ Y) *ᵥ z := by
  have q : (w814766 L y * (w178655 L y' * w178655 L y)).PosDef := by
    have := (w396750 h').conjTranspose_mul_mul_same (B := w178655 L y) (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ (w310680 h.1)))
    change ((w178655 L y)ᵀ * _ * _).PosDef at this
    convert this using 1
    simp only [w814766]
    linear_combination (norm := noncomm_ring) w220697 h * w178655 L y' * w178655 L y
  obtain ⟨c⟩ := w240553 (w396750 h) (T := w178655 L y' * w178655 L y) (by
    have : (w814766 L y * _)ᵀ = _ := q.1
    rwa [transpose_mul, show (w814766 L y)ᵀ = _ from (w396750 h).1] at this)
  have w603763 : ∀ a ∈ c.s, 0 < a := fun a m => let ⟨_, d, k⟩ := c.w648953 a m; w597312 (w396750 h) q k d
  let f : ℝ → ℝ := fun x => Real.log x / 2
  obtain ⟨Y, hY⟩ := w492796 h (δ := c.F f) (c.v777704 (f := (w447472 L ℝ ∘ₗ mulVecLin (c.F f)).toAddMonoidHom)
    (g := ((LinearMap.mulLeft ℝ (c.F f) - LinearMap.mulRight ℝ (c.F f)) ∘ₗ w447472 L ℝ).toAddMonoidHom) fun a m u k => by
      change ad L ℝ (_ *ᵥ u) = _ * ad L ℝ u - ad L ℝ u * _
      rw [c.w731930 c (φ := (a * ·)) fun _ _ _ k' => by
          rw [((w582246 h'.1).mul (w582246 h.1)).w059037, k, k', w758509, smul_mulVec, mulVec_smul, smul_smul],
        c.v987712 k, w758509, ← mul_sub, ← map_sub, c.ext _ (f a • 1) fun x w => by
          simp [f, Real.log_mul (w603763 a m).ne' (w603763 x w).ne', add_div], map_smul, map_one, mul_smul_comm, mul_one])
  have p : w728383 L y Y := w304938 h (by
    have := c.w731930 c (M := w178655 L y) (φ := Inv.inv) (fun a m u k => by
      rw [← mulVec_mulVec, v594492 h, eq_inv_smul_iff₀ (w603763 a m).ne', ← mulVec_smul, ← k, ← mulVec_mulVec, v594492 h']) f
    rw [c.ext (f ∘ Inv.inv) (-f) fun x _ => by simp [f, neg_div], map_neg, hY] at this
    rw [(w582246 h.1).w819044 (w310680 h.1), w846479, mul_assoc, this, ← mul_assoc, w310680 h.1, one_mul])
  have g : exp (ad L ℝ Y) * exp (ad L ℝ Y) = w178655 L y' * w178655 L y := by
    rw [← hY, c.exp, ← map_mul]
    exact (c.ext _ id fun x w => (Real.exp_add _ _).symm.trans (by rw [add_halves]; exact Real.exp_log (w603763 x w))).trans c.id
  have i := w426225 (ad L ℝ Y)
  have i' := mul_eq_one_comm.1 i
  refine ⟨Y, p, _, ((p.ex h).1.v308409 i).w715738 i' h', ?_, by rw [mulVec_mulVec, i, one_mulVec]⟩
  rw [((p.ex h).1.v308409 i).w178655 i']
  linear_combination (norm := noncomm_ring) i' * exp (ad L ℝ Y) * w178655 L y * exp (ad L ℝ Y) + (p.ex h).2.1 * exp (ad L ℝ Y) +
    w178655 L y * i' - exp (-ad L ℝ Y) * g * w178655 L y * exp (ad L ℝ Y) - exp (-ad L ℝ Y) * w178655 L y' * w310680 h.1 * exp (ad L ℝ Y)
theorem w728383.v728589 (p : w728383 L y Y) (t : w178655 L z = w178655 L y) : w178655 L y * w178655 L (exp (ad L ℝ Y) *ᵥ z) = exp (-ad L ℝ Y) * exp (-ad L ℝ Y) := by
  rw [(p.ex h).1.w178655 (w426225 _), t, (p.ex h).2.1, ← mul_assoc, ← mul_assoc, w310680 h.1, one_mul]
theorem w460387 (p : w728383 L y Y) (p' : w728383 L y Y') (t : w178655 L z = w178655 L y) (k : exp (ad L ℝ Y) *ᵥ y = exp (ad L ℝ Y') *ᵥ z) :
    z = y := by
  obtain ⟨c⟩ := w240553 (w396750 h) (p.sym h)
  have s := (p.v728589 h rfl).symm.trans (k ▸ p'.v728589 h t)
  have : exp (-ad L ℝ Y) = exp (-ad L ℝ Y') := c.ext' fun a _ u w => by_contra fun d => by
    have w' := c.v987712 w (Real.exp ∘ Neg.neg)
    rw [← (w623490 c).2] at w'
    refine (w597312 (w396750 h) (p'.ex h).2.2.1 (a := -Real.exp (-a)) ?_ (sub_ne_zero.2 d)).not_gt (neg_neg_of_pos (Real.exp_pos _))
    rw [mulVec_sub, mulVec_mulVec u (exp (-ad L ℝ Y')) (exp (-ad L ℝ Y')), ← s, ← mulVec_mulVec, w', mulVec_smul, mulVec_smul, w']
    simp only [Function.comp]
    module
  rw [← one_mulVec z, ← mul_eq_one_comm.1 (w426225 (ad L ℝ Y')), ← mulVec_mulVec, ← k, ← this, mulVec_mulVec,
    mul_eq_one_comm.1 (w426225 _), one_mulVec]

end w581521.L
