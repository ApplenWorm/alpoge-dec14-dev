import P.M20961

noncomputable section
namespace w439130.w078010
open NumberField Module w439130.V w439130.w906888 w439130.v274497
open w351061 (ht)

namespace w483049
variable {F : Type} [Field F]

theorem w130984 (hD : v628191) {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) F)
    (τ : Fin n ≃ ι) (i : Fin n) : (v259879 M τ).2 i i ≠ 0 := by
  unfold v259879
  split_ifs with h
  · obtain ⟨Y, B, w881476⟩ := hD F ι n M τ h
    have hF : v409455 M τ _ _ := Classical.epsilon_spec
      (p := fun p : Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F => v409455 M τ p.1 p.2)
      ⟨(Y, B), w881476⟩
    intro h0
    have h1 := hF.2.2.1 i
    rw [h0, zero_mul] at h1
    exact h i.succ h1.symm
  · simp

theorem w570627 (w : AbsoluteValue F ℝ) {X P u v : F} (hX : X ≠ 0) (hP : P ≠ 0) (hu : u ≠ 0)
    (w573381 : v ≠ 0) (D N p q : ℕ) :
    Real.log (w (X ^ D * P ^ N / (u ^ p * v ^ q))) =
      D * Real.log (w X) + N * Real.log (w P) - (p * Real.log (w u) + q * Real.log (w v)) := by
  have hX' := (w.pos hX).ne'
  have hP' := (w.pos hP).ne'
  have hu' := (w.pos hu).ne'
  have hv' := (w.pos w573381).ne'
  rw [map_div₀, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
    Real.log_div (mul_ne_zero (pow_ne_zero _ hX') (pow_ne_zero _ hP'))
      (mul_ne_zero (pow_ne_zero _ hu') (pow_ne_zero _ hv')),
    Real.log_mul (pow_ne_zero _ hX') (pow_ne_zero _ hP'),
    Real.log_mul (pow_ne_zero _ hu') (pow_ne_zero _ hv'),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]

theorem w880236 {ι : Type} (s : Finset ι) (f a b c m : ι → ℝ) (D N p : ℝ)
    (h : ∀ i ∈ s, f i = D * a i + N * b i - c i + p * m i) :
    ∑ i ∈ s, f i = D * ∑ i ∈ s, a i + N * ∑ i ∈ s, b i - ∑ i ∈ s, c i + p * ∑ i ∈ s, m i := by
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]

theorem w609504 [NumberField F] {y : F} {T : Finset (FinitePlace F)}
    (h : Function.mulSupport (fun w : FinitePlace F => w y) ⊆ T) {w : FinitePlace F}
    (hw : w ∉ T) : Real.log (w y) = 0 := by
  have h1 : w y = 1 := by
    by_contra h'
    exact hw (h h')
  rw [h1, Real.log_one]

theorem w088419 {a b c e : ℝ} (he : 0 < e) (h : a + e * b ≤ c) : a / e + b ≤ c / e := by
  rw [div_add' _ _ _ he.ne', div_le_div_iff_of_pos_right he]
  linarith [mul_comm b e]

theorem w372631 {e N G D R X Y : ℝ} (he : e ≠ 0) :
    e * (N * (G / e) - D * (R / e) - X - Y) = N * G - D * R - e * X - e * Y := by
  field_simp

end w483049

open w483049 in
theorem w167294 : w483049 := by
  intro _ hD hG hM hE F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e j hj
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, w552858, -, w774704, -, -, hK, -, -, -⟩ := id hP
  obtain ⟨hu, hinf, hfin, w937357⟩ := id hK
  classical
  have hx : ∀ l, d.x l ≠ 0 := w552858.ne_zero
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have hX : (∏ l, d.x l) ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hx l
  have hb : ∀ f i, (d.w748518 ch f j).2 i i ≠ 0 := fun f i =>
    w130984 hD _ _ i
  have w523364 : ∀ f, (∏ i : Fin (s + r) with j.val ≤ i.val, (d.w748518 ch f j).2 i i) ≠ 0 :=
    fun f => Finset.prod_ne_zero_iff.2 fun i _ => hb f i
  have w269974 : (0 : ℕ) < d.v563462 := Nat.ceil_pos.2 (Real.exp_pos _)
  have w573381 : ∀ a, d.w885375 a ≠ 0 := by
    intro a
    cases a
    · simp [w329416.w885375]
    · simp [w329416.w885375, w269974.ne']
  have w463900 : ∀ (w : AbsoluteValue F ℝ) (f : φ), Real.log (w ((d.v157218 ch e).β (some j) f)) =
      d.D * Real.log (w (∏ l, d.x l)) + ((d.T - 2 * d.w316019 j - 1 : ℕ) : ℝ) *
        ∑ i : Fin (s + r) with j.val ≤ i.val, Real.log (w ((d.w748518 ch f j).2 i i)) -
        ((ch.shape f).v798554 d.D d.W * Real.log (w (d.u (ch.shape f).real)) +
          d.v440608 j * Real.log (w (d.w885375 (ch.shape f).real))) := by
    intro w f
    have h1 := w570627 w hX (w523364 f) (hu (ch.shape f).real).1 (w573381 (ch.shape f).real) d.D
      (d.T - 2 * d.w316019 j - 1) ((ch.shape f).v798554 d.D d.W) (d.v440608 j)
    have h2 : Real.log (w (∏ i : Fin (s + r) with j.val ≤ i.val, (d.w748518 ch f j).2 i i)) =
        ∑ i : Fin (s + r) with j.val ≤ i.val, Real.log (w ((d.w748518 ch f j).2 i i)) := by
      rw [map_prod, Real.log_prod (fun i _ => (w.pos (hb f i)).ne')]
    rw [h2] at h1
    exact h1
  have w095974 : ∀ v, ch.shape (d.w546580 ch v) = d.w568087 v := fun v =>
    (hC.2.1 (d.w568087 v) (hinf v).1 _).1
  have w133215 : ∀ w, ch.shape (d.w074855 ch w) = d.κ₁ w := fun w =>
    (hC.2.1 (d.κ₁ w) (hfin w).1 _).1
  have w933491 : ∀ v : InfinitePlace F,
      Real.log (v ((d.v157218 ch e).β (some j) (d.w546580 ch v))) =
        d.D * Real.log (v (∏ l, d.x l)) + ((d.T - 2 * d.w316019 j - 1 : ℕ) : ℝ) *
          ∑ i : Fin (s + r) with j.val ≤ i.val,
            Real.log (v ((d.w748518 ch (d.w546580 ch v) j).2 i i)) -
          ((d.w568087 v).v798554 d.D d.W * Real.log (v (d.u true)) + d.v440608 j * -d.w220600) := by
    intro v
    have h1 := w463900 v.1 (d.w546580 ch v)
    have h2 : v.1 (d.w885375 true) = ((d.v563462 : ℕ) : ℝ)⁻¹ := by
      simp only [w329416.w885375, ite_true, map_inv₀]
      exact congrArg _ (InfinitePlace.map_natCast v d.v563462)
    rw [w095974 v, (hinf v).2.1, h2, Real.log_inv] at h1
    exact h1
  have w660528 : ∀ w : FinitePlace F,
      Real.log (w ((d.v157218 ch e).β (some j) (d.w074855 ch w))) =
        d.D * Real.log (w (∏ l, d.x l)) + ((d.T - 2 * d.w316019 j - 1 : ℕ) : ℝ) *
          ∑ i : Fin (s + r) with j.val ≤ i.val,
            Real.log (w ((d.w748518 ch (d.w074855 ch w) j).2 i i)) -
          (d.κ₁ w).v798554 d.D d.W * Real.log (w (d.u false)) := by
    intro w
    have h1 := w463900 w.1 (d.w074855 ch w)
    have h2 : w.1 (d.w885375 false) = 1 := by simp [w329416.w885375]
    rw [w133215 w, (hfin w).2.1, h2, Real.log_one, mul_zero, add_zero] at h1
    exact h1
  have w636690 : (Function.mulSupport fun w : FinitePlace F => w (∏ l, d.x l)).Finite :=
    FinitePlace.mulSupport_finite hX
  have hbf : ∀ f i, (Function.mulSupport fun w : FinitePlace F =>
      w ((d.w748518 ch f j).2 i i)).Finite := fun f i => FinitePlace.mulSupport_finite (hb f i)
  let T : Finset (FinitePlace F) := S ∪ w636690.toFinset ∪
    Finset.univ.biUnion fun f => Finset.univ.biUnion fun i => (hbf f i).toFinset
  have w018205 : Function.mulSupport (fun w : FinitePlace F => w (∏ l, d.x l)) ⊆ ↑T := fun w hw =>
    Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_right _ (w636690.mem_toFinset.2 hw)))
  have w789912 : ∀ f i, Function.mulSupport (fun w : FinitePlace F =>
      w ((d.w748518 ch f j).2 i i)) ⊆ ↑T := fun f i w hw =>
    Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨f, Finset.mem_univ _,
      Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, (hbf f i).mem_toFinset.2 hw⟩⟩))
  have hST : S ⊆ T := fun w hw => Finset.mem_union_left _ (Finset.mem_union_left _ hw)
  have w881420 : ∀ w ∉ S, (((d.κ₁ w).v798554 d.D d.W : ℕ) : ℝ) = 0 := by
    intro w hw
    simp [v088177.v798554, (hfin w).2.2.1 hw]
  have hGf : ∀ w ∉ T, ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.w748518 ch (d.w074855 ch w) j).2 i i)) = 0 := fun w hw =>
    Finset.sum_eq_zero fun i _ => w609504 (w789912 _ i) hw
  have w495274 : ∑ᶠ w : FinitePlace F,
      Real.log (w ((d.v157218 ch e).β (some j) (d.w074855 ch w))) =
      ∑ w ∈ T, Real.log (w ((d.v157218 ch e).β (some j) (d.w074855 ch w))) := by
    refine finsum_eq_sum_of_support_subset _ fun w hw => by_contra fun w738511 => hw ?_
    beta_reduce
    rw [w660528 w, w609504 w018205 w738511, hGf w w738511,
      w881420 w fun h => w738511 (hST h)]
    ring
  have w855198 : ∑ᶠ w : FinitePlace F, ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.w748518 ch (d.w074855 ch w) j).2 i i)) =
      ∑ w ∈ T, ∑ i : Fin (s + r) with j.val ≤ i.val,
        Real.log (w ((d.w748518 ch (d.w074855 ch w) j).2 i i)) :=
    finsum_eq_sum_of_support_subset _ fun w hw => by_contra fun w738511 => hw (hGf w w738511)
  have w926895 := w880236 Finset.univ
    (fun v : InfinitePlace F => (v.mult : ℝ) *
      Real.log (v ((d.v157218 ch e).β (some j) (d.w546580 ch v))))
    (fun v => (v.mult : ℝ) * Real.log (v (∏ l, d.x l)))
    (fun v => (v.mult : ℝ) * ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (v ((d.w748518 ch (d.w546580 ch v) j).2 i i)))
    (fun v => (v.mult : ℝ) * ((d.w568087 v).v798554 d.D d.W : ℕ) * Real.log (v (d.u true)))
    (fun v => (v.mult : ℝ)) d.D ((d.T - 2 * d.w316019 j - 1 : ℕ) : ℝ) (d.v440608 j * d.w220600)
    (fun v _ => by rw [w933491 v]; ring)
  have E2 := w880236 T
    (fun w : FinitePlace F => Real.log (w ((d.v157218 ch e).β (some j) (d.w074855 ch w))))
    (fun w => Real.log (w (∏ l, d.x l)))
    (fun w => ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.w748518 ch (d.w074855 ch w) j).2 i i)))
    (fun w => ((d.κ₁ w).v798554 d.D d.W : ℕ) * Real.log (w (d.u false)))
    (fun _ => 0) d.D ((d.T - 2 * d.w316019 j - 1 : ℕ) : ℝ) 0
    (fun w _ => by rw [w660528 w]; ring)
  have w311448 : ∑ w ∈ T, ((d.κ₁ w).v798554 d.D d.W : ℕ) * Real.log (w (d.u false)) =
      ∑ w ∈ S, ((d.κ₁ w).v798554 d.D d.W : ℕ) * Real.log (w (d.u false)) :=
    (Finset.sum_subset hST fun w _ w945463 => by rw [w881420 w w945463, zero_mul]).symm
  have w209888 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (∏ l, d.x l)) +
      ∑ w ∈ T, Real.log (w (∏ l, d.x l)) = 0 := by
    have h1 := congrArg Real.log (NumberField.prod_abs_eq_one hX)
    rw [finprod_eq_prod_of_mulSupport_subset _ w018205, Real.log_one,
      Real.log_mul (Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (v.1.pos hX).ne')
        (Finset.prod_ne_zero_iff.2 fun w _ => (w.1.pos hX).ne'),
      Real.log_prod (fun v _ => pow_ne_zero _ (v.1.pos hX).ne'),
      Real.log_prod (fun w _ => (w.1.pos hX).ne')] at h1
    simpa only [Real.log_pow] using h1
  have w608183 : d.w464261 ch j = -(∑ v : InfinitePlace F, (v.mult : ℝ) *
      ∑ i : Fin (s + r) with j.val ≤ i.val,
        Real.log (v ((d.w748518 ch (d.w546580 ch v) j).2 i i)) +
      ∑ w ∈ T, ∑ i : Fin (s + r) with j.val ≤ i.val,
        Real.log (w ((d.w748518 ch (d.w074855 ch w) j).2 i i))) := by
    rw [w329416.w464261, w855198]
  have w248003 : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have w221876 : 0 ≤ v115335 d S / finrank ℚ F := by
    refine div_nonneg (neg_nonneg.2 (Finset.sum_nonpos fun w _ => ?_)) hd.le
    exact Real.log_nonpos (w.1.nonneg _) (hfin w).2.2.2.1
  have hR1 : v115335 d S / finrank ℚ F ≤ 2 * d.K * d.J := by
    rw [div_le_iff₀ hd]
    have h1 : v115335 d S ≤ 2 * finrank ℚ F * ∑ l, ht (d.x l) :=
      hE F (Fin s ⊕ Fin r) d.K d.D d.W d.x d.J d.u d.w568087 d.κ₁ S hx hK
    have h2 := mul_le_mul_of_nonneg_left w774704 (show (0 : ℝ) ≤ 2 * finrank ℚ F by positivity)
    linarith
  have w169087 := w088419 hd (hG ‹_› hD F s r φ d k θ g 𝓛 c V A S ch hP hC j)
  have w592248 := hM F s r φ d k θ g 𝓛 c V A S ch hP hC j hj (v115335 d S / finrank ℚ F)
    (d.w464261 ch j / finrank ℚ F) w221876 hR1 (by linarith [w169087])
  have w310593 := mul_le_mul_of_nonneg_left w592248 hd.le
  rw [w372631 hd.ne'] at w310593
  have w453659 := congrArg (fun z : ℝ => (d.D : ℝ) * z) w209888
  have w880662 := congrArg (fun z : ℝ => ((d.T - 2 * d.w316019 j - 1 : ℕ) : ℝ) * z) w608183
  simp only [mul_add, mul_zero, mul_neg] at w453659 w880662
  rw [w136331, w495274, w926895, E2, w311448, w248003]
  unfold v115335 at w310593
  linarith

end w439130.w078010
