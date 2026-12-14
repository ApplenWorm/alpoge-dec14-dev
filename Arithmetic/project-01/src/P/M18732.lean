import P.M59189

set_option autoImplicit false
noncomputable section
namespace w810138.w645496.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem v403300 {Q : v460876 g ℝ} (hQ : Q.PosSemidef) (h : J (Fin g) ℝ * Q * (J (Fin g) ℝ * Q) = -1) :
    ∃ τ ∈ w499241 g, w040329 τ = J (Fin g) ℝ * Q := by
  have hp : Q.PosDef := hQ.posDef_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnit_det_of_left_inverse
    (B := -(J (Fin g) ℝ * Q * J (Fin g) ℝ)) (by rw [neg_mul, mul_assoc, h, neg_neg])))
  obtain ⟨c, d, e, b, rfl⟩ : ∃ c d e b, Q = fromBlocks c d e b :=
    ⟨_, _, _, _, (fromBlocks_toBlocks Q).symm⟩
  have hc : c.PosDef := hp.submatrix Sum.inl_injective
  have hs := hp.1.eq
  rw [conjTranspose_eq_transpose_of_trivial, fromBlocks_transpose, fromBlocks_inj] at hs
  rw [show J (Fin g) ℝ * fromBlocks c d e b = fromBlocks (-e) (-b) c d by
    simp [J, fromBlocks_multiply]] at h ⊢
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg, fromBlocks_inj] at h
  obtain ⟨h1, -, h2, -⟩ := h
  have u := (isUnit_iff_isUnit_det _).1 hc.isUnit
  have w456038 := mul_nonsing_inv c u
  have w475049 := nonsing_inv_mul c u
  have s1 : c⁻¹ᵀ = c⁻¹ := by rw [transpose_nonsing_inv, hs.1]
  have s2 : (-(e * c⁻¹))ᵀ = -(e * c⁻¹) := by
    rw [transpose_neg, transpose_mul, s1, hs.2.1]
    linear_combination (norm := noncomm_ring) c⁻¹ * d * w456038 - c⁻¹ * h2 * c⁻¹ - w475049 * (e * c⁻¹)
  refine ⟨of fun i j => ⟨(-(e * c⁻¹)) i j, c⁻¹ i j⟩, ⟨Matrix.ext fun i j => Complex.ext
    (congrFun (congrFun s2 i) j) (congrFun (congrFun s1 i) j), hc.inv⟩, ?_⟩
  change fromBlocks (-(e * c⁻¹) * c⁻¹⁻¹) (-(c⁻¹ + -(e * c⁻¹) * c⁻¹⁻¹ * -(e * c⁻¹))) c⁻¹⁻¹
    (-(c⁻¹⁻¹ * -(e * c⁻¹))) = _
  rw [nonsing_inv_nonsing_inv c u, fromBlocks_inj]
  refine ⟨?_, ?_, rfl, ?_⟩
  · linear_combination (norm := noncomm_ring) (-e) * w475049
  · linear_combination (norm := noncomm_ring) (-e) * w475049 * (e * c⁻¹) - h1 * c⁻¹ - b * w456038
  · linear_combination (norm := noncomm_ring) d * w456038 - h2 * c⁻¹

theorem w701199 {Q : v460876 g ℝ} (h : Q.PosSemidef) (i j) : |Q i j| ≤ Q.trace := by
  have k : ∀ i, Q i i ≤ Q.trace := fun i => Finset.single_le_sum (f := fun i => Q i i)
    (fun i _ => h.diag_nonneg) (Finset.mem_univ i)
  have d := (h.submatrix ![i, j]).det_nonneg
  have s : Q j i = Q i j := h.1.apply i j
  rw [det_fin_two] at d
  change 0 ≤ Q i i * Q j j - Q i j * Q j i at d
  have := mul_le_mul (k i) (k j) h.diag_nonneg h.trace_nonneg
  exact abs_le_of_sq_le_sq (by rw [s] at d; linarith) h.trace_nonneg

theorem w587743 {Q Y : v460876 g ℝ} (hQ : Q.PosDef) (h : (Yᵀ * Q * Y).trace = 0) : Y = 0 := by
  have := (hQ.posSemidef.conjTranspose_mul_mul_same Y).trace_eq_zero_iff.1 h
  rw [mul_assoc] at this
  exact Matrix.ext fun i j => by_contra fun h0 => (hQ.dotProduct_mulVec_pos (x := fun i => Y i j)
    fun h => h0 (congrFun h i)).ne' (congrFun (congrFun this j) j)

theorem w356000 (h1 : v804937) (𝔫 : Lie g) {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    ∃ τ₁ ∈ v460018 𝔫 τ, ∀ τ' ∈ v460018 𝔫 τ, (w814766 τ₁).trace ≤ (w814766 τ').trace := by
  let K : Set (v460876 g ℝ) := {Q | (Qᴴ = Q ∧ ∀ x, 0 ≤ star x ⬝ᵥ Q *ᵥ x) ∧
    J (Fin g) ℝ * Q * (J (Fin g) ℝ * Q) = -1 ∧ J (Fin g) ℝ * Q - w040329 τ ∈ w398963 𝔫 ∧ Q.trace ≤ (w814766 τ).trace}
  have hK : IsCompact K := (isCompact_Icc (a := -(w814766 τ).trace) (b := (w814766 τ).trace)).matrix.of_isClosed_subset
    (((isClosed_eq (by fun_prop) continuous_id).and (by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun x => isClosed_le continuous_const (by fun_prop))).and
      ((isClosed_eq (by fun_prop) continuous_const).and
        (((w398963 𝔫).closed_of_finiteDimensional.preimage (f := fun Q => J (Fin g) ℝ * Q - w040329 τ)
          (by fun_prop)).and (isClosed_le (by fun_prop) continuous_const))))
    fun Q hQ i j => abs_le.1 ((w701199 (posSemidef_iff_dotProduct_mulVec.2 hQ.1) i j).trans hQ.2.2.2)
  have hm : ∀ τ' ∈ v460018 𝔫 τ, (w814766 τ').trace ≤ (w814766 τ).trace → w814766 τ' ∈ K := fun τ' h h' =>
    ⟨posSemidef_iff_dotProduct_mulVec.1 ((h1 g).1 τ' h.1).2.2.1.posSemidef,
      by rw [w604729, ((h1 g).1 τ' h.1).1], by rw [w604729]; exact h.2, h'⟩
  obtain ⟨Q, hQ, w159613⟩ := hK.exists_isMinOn ⟨_, hm τ ⟨hτ, by simp⟩ le_rfl⟩ (f := trace)
    (continuous_id.matrix_trace).continuousOn
  obtain ⟨τ₁, h, e⟩ := v403300 (posSemidef_iff_dotProduct_mulVec.2 hQ.1) hQ.2.1
  refine ⟨τ₁, ⟨h, e ▸ hQ.2.2.1⟩, fun τ' h' => ?_⟩
  rw [show w814766 τ₁ = Q by simp [w814766, e, ← mul_assoc, J_squared]]
  exact (le_total _ _).elim (fun h => w159613 (hm τ' h' h)) hQ.2.2.2.trans

theorem w057009 (h1 : v804937) (w911673 : w939296) (h7 : w438664) (w376869 : w080348) {𝔫 : Lie g} {τ : w300491 g} (h : w496948 𝔫 τ)
    (hm : ∀ τ' ∈ v460018 𝔫 τ, (w814766 τ).trace ≤ (w814766 τ').trace) {Y : v460876 g ℝ} (hY : Y ∈ w398963 𝔫)
    (ha : w040329 τ * Y + Y * w040329 τ = 0) : 0 ≤ (J (Fin g) ℝ * (w040329 τ * Y)).trace := by
  obtain ⟨a1, a2, a3, -, ⟨O, hO, e⟩, -, w560602⟩ := w911673 g τ h.1
  obtain ⟨-, w747348, w583709, w462446⟩ := h7 g τ h.1
  obtain ⟨s, ⟨s1, s2⟩, -⟩ := w747348 Y ha (w778110 h.2.1 hY)
  have z := a1 τ h.1
  rw [a3] at z
  have c0 : Tendsto (fun r : ℝ => (r : ℂ) • s) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have c1 : ∀ᶠ r : ℝ in 𝓝[>] 0, (r : ℂ) • s ∈ w739387 τ :=
    (c0.eventually (hO.mem_nhds (e.subset z.1).1)).mono fun r hr => e.superset ⟨hr, s1.smul _⟩
  have c2 := (((h1 g).2.2.1.comp w560602 fun s hs => (a2 s hs).1) 0 z.1).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨c0, c1⟩)
  rw [Function.comp_apply, z.2] at c2
  have w915672 := ge_of_tendsto (((by fun_prop : Continuous fun A : v460876 g ℝ =>
    (J (Fin g) ℝ * (w040329 τ * Y + A * Y)).trace).tendsto _).comp c2) (b := 0) (by
    filter_upwards [c1, self_mem_nhdsWithin] with r hr w575353
    have d1 := hm _ ((w376869 g 𝔫 τ h _ (a2 _ hr).1).2 (by
      rw [(a2 _ hr).2.1]
      exact Submodule.smul_mem _ _ (((w462446 𝔫 h).1 s).2 ⟨s1, s2 ▸ hY⟩)))
    have d2 := (w583709 _ hr).1
    rw [show w237774 τ ((r : ℂ) • s) = r • Y by
      rw [← s2, w237774, w237774, w596062, w596062, Matrix.mul_smul, Matrix.smul_mul]
      ext; simp; ring] at d2
    simp only [w814766, Function.comp_apply] at d1 ⊢
    generalize w040329 (w840275 τ ((r : ℂ) • s)) = A at d1 d2 ⊢
    have d3 : A = w040329 τ - r • (w040329 τ * Y + A * Y) := by
      rw [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
        eq_neg_of_add_eq_zero_right ha] at d2
      linear_combination (norm := module) d2
    rw [d3, mul_sub, mul_smul_comm, trace_neg, trace_neg, trace_sub, trace_smul, smul_eq_mul] at d1
    exact nonneg_of_mul_nonneg_right (by linarith) w575353)
  rw [mul_add, trace_add] at w915672
  linarith

theorem v379739 (h1 : v804937) (h3 : w556393) (h5 : w311857) (w911673 : w939296) (h7 : w438664) (w376869 : w080348) (w004267 : w973823) : v999912 :=
    fun g 𝔫 τ X t h hX ht H => by
  obtain ⟨τ₁, m1, w066881⟩ := w356000 h1 𝔫 h.1
  obtain ⟨n1, e, -⟩ := (w004267 g 𝔫 τ h).2.1 τ₁ m1
  rw [← e] at w066881
  obtain ⟨w630743, -, w030712, -⟩ := (h1 g).1 τ₁ n1.1
  refine ⟨τ₁, m1, ht, fun A hA hc => ?_⟩
  have w456038 : ∀ Z ∈ w398963 𝔫, (toR (v886128 t) * Z).trace = X * (J (Fin g) ℝ * Z).trace := fun Z w512847 => by
    have := w947194 (Z := toR _) (fun A hA => by rw [← w229953, w378253, H A hA, Rat.cast_zero]) w512847
    rw [w461544, w310661, w851439, w454808, sub_mul, smul_mul_assoc, trace_sub, trace_smul, smul_eq_mul,
      Rat.cast_natCast] at this
    linarith
  have w464246 : ∀ B, w040329 τ₁ * (w040329 τ₁ * B - B * w040329 τ₁) + (w040329 τ₁ * B - B * w040329 τ₁) * w040329 τ₁ = 0 := fun B => by
    linear_combination (norm := noncomm_ring) w630743 * B - B * w630743
  have w475049 : ∀ Y ∈ w398963 𝔫, w040329 τ₁ * Y + Y * w040329 τ₁ = 0 → (J (Fin g) ℝ * Y).trace = 0 := fun Y hY ha => by
    have e : w040329 τ₁ * (w040329 τ₁ * Y - Y * w040329 τ₁) = -(Y + Y) := by
      linear_combination (norm := noncomm_ring) w630743 * (Y + Y) - w040329 τ₁ * ha
    have c1 := w057009 h1 w911673 h7 w376869 n1 w066881 (w365572 n1 hY) (w464246 Y)
    have c2 := w057009 h1 w911673 h7 w376869 n1 w066881 (neg_mem (w365572 n1 hY)) (by
      rw [mul_neg, neg_mul, ← neg_add, w464246, neg_zero])
    simp only [mul_neg, e, trace_neg, mul_add, trace_add] at c1 c2
    linarith
  have w303567 := (h5 g 𝔫 τ₁ n1).2.1 _ (sub_mem_comm_iff.1 (w365572 n1 (w990276 ht)))
    fun Z w512847 => by rw [w395971, w456038 _ (w365572 n1 w512847), w475049 _ (w365572 n1 w512847) (w464246 Z), mul_zero]
  replace hc := congrArg toR hc
  rw [w229953, w229953] at hc
  have hY := w365572 n1 (w990276 hA)
  have ha := w464246 (toR A)
  have w824431 : toR (v886128 t) * (w040329 τ₁ * toR A - toR A * w040329 τ₁) -
      (w040329 τ₁ * toR A - toR A * w040329 τ₁) * toR (v886128 t) = 0 := by
    linear_combination (norm := noncomm_ring) w303567 * toR A - toR A * w303567 - w040329 τ₁ * hc + hc * w040329 τ₁
  rw [← sub_eq_zero]
  generalize w040329 τ₁ * toR A - toR A * w040329 τ₁ = Y at hY ha w824431
  have w353047 := w456038 _ (((h3 g).2.2 𝔫).2.2.1 Y hY _ (w365572 n1 hY))
  have s : Yᵀ * J (Fin g) ℝ + J (Fin g) ℝ * Y = 0 := w778110 n1.2.1 hY
  rw [← w395971, w824431, zero_mul, trace_zero, show J (Fin g) ℝ * (Y * (w040329 τ₁ * Y - Y * w040329 τ₁) -
      (w040329 τ₁ * Y - Y * w040329 τ₁) * Y) = 4 • (Yᵀ * w814766 τ₁ * Y) by
    rw [w814766]
    linear_combination (norm := noncomm_ring) 4 • (s * (w040329 τ₁ * Y)) - J (Fin g) ℝ * ha * Y -
      J (Fin g) ℝ * Y * ha, trace_smul] at w353047
  exact w587743 w030712 (by simpa [hX.ne'] using w353047)

theorem w566161 (h1 : v804937) (w252761 : w556393) (h4 : w129794) (w889681 : w973823) (w151447 : w753698) : w617873 :=
    fun g 𝔫 t τ₁ τ₂ h hw p1 p2 => by
  obtain ⟨𝔷, w617143, w020316⟩ := (h4 g).2.2.2.1 {v886128 t}
  obtain ⟨w630743, -, w367541, -⟩ := (h1 g).1 τ₁ h.1
  obtain ⟨w030712, -, w437510, -⟩ := (h1 g).1 τ₂ hw.1
  have k := w618419 (𝔩 := 𝔫 ⊓ 𝔷) (fun A hA => p1.2 A hA.1 ((w617143 A).1 hA.2 _ rfl)) ((w442435 h4 𝔫 𝔷).ge
    ⟨hw.2, (w020316 _).2 fun B hB => by rw [hB, sub_mul, mul_sub, p1.2 _ p1.1 rfl, p2.2 _ p1.1 rfl]⟩)
  refine (h1 g).2.1 hw.1 h.1 ((w367541.add w437510).isUnit.mul_left_cancel ?_)
  rw [w814766, w814766]
  linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (w630743 - w030712 - k)

theorem w874698 (h1 : v804937) (h4 : w129794) (w754179 : w814132) : v206540 := fun g 𝔫 t τ τ₁ h hm h0 hw p => by
  obtain ⟨𝔷, w617143, w020316⟩ := (h4 g).2.2.2.1 {v886128 t}
  have k := ((h4 g).2.2.2.2 τ₁ hw.1).2
  refine lt_of_le_of_ne (k _ (sub_add_cancel (w040329 τ₁) (w040329 τ) ▸ add_mem (w627527 hm hw.2)
    ((h4 g).2.2.2.2 τ h.1.1).1.2.2)) fun e => h0 (le_bot_iff.1
      ((((w754179 g 𝔫 τ).2 h).1 τ₁ hw).2 ⊥ fun Y hY => ?_))
  have w456038 := (hm.trans e.ge).trans (k 𝔷 ((w020316 _).2 fun B hB => hB ▸ p.2 _ p.1 rfl))
  have w475049 := w618419 (fun A hA => p.2 A hA ((w617143 A).1 (w456038 hA) _ rfl)) hY.1
  have w303567 : w040329 τ₁ * Y + Y * w040329 τ₁ = 0 := hY.2
  have w630743 := ((h1 g).1 τ₁ hw.1).1
  have : Y + Y = 0 := by
    linear_combination (norm := noncomm_ring) w630743 * (Y + Y) - w040329 τ₁ * (w475049 + w303567)
  rw [← two_smul ℝ, smul_eq_zero_iff_right two_ne_zero] at this
  exact this ▸ zero_mem _

end w810138.w645496.T
