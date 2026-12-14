import Mathlib
import P.M96860

set_option autoImplicit false
noncomputable section
namespace w581521.w851932
open Matrix Polynomial

section w841291
variable {n : ℕ} (L : w148367 n)

theorem w433389 (R : Type) [CommRing R] (x : Fin n → R) (j k : Fin n) :
    ad L R x j k = ∑ i, x i * ((L.c i j k : ℤ) : R) := by
  simp [ad, Matrix.sum_apply]

def w606867 (R : Type) [CommRing R] : (Fin n → R) →ₗ[R] Matrix (Fin n) (Fin n) R where
  toFun x := ad L R x
  map_add' x y := by ext j k; simp [w433389, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by ext j k; simp [w433389, mul_assoc, Finset.mul_sum]

theorem w271791 (R : Type) [CommRing R] (x : Fin n → R) : w606867 L R x = ad L R x := rfl

theorem w146447 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : Fin n → R) :
    (ad L R x).map f = ad L S (fun i => f (x i)) := by
  ext j k; simp [w433389, map_sum]

def w603667 {R : Type} [CommRing R] (Q : Matrix (Fin n) (Fin n) R) :
    (Fin n → R) →ₗ[R] Matrix (Fin n) (Fin n) R :=
  (LinearMap.mulLeft R Q).comp (w606867 L R) - (LinearMap.mulRight R Q).comp ((w606867 L R).comp Q.mulVecLin)

theorem w354702 {R : Type} [CommRing R] (Q : Matrix (Fin n) (Fin n) R) (z : Fin n → R) :
    w603667 L Q z = Q * ad L R z - ad L R (Q *ᵥ z) * Q := by
  simp [w603667, w271791]

theorem w576758 {R : Type} [CommRing R] (f : ℚ →+* R) (δ : Matrix (Fin n) (Fin n) ℚ)
    (h : ∀ a, δ * ad L ℚ a = ad L ℚ (δ *ᵥ a) * δ) (z : Fin n → R) :
    δ.map f * ad L R z = ad L R (δ.map f *ᵥ z) * δ.map f := by
  have e : w603667 L (δ.map f) = 0 := by
    refine (Pi.basisFun R (Fin n)).ext fun i => ?_
    have hs : (Pi.basisFun R (Fin n) i) = fun j => f ((Pi.single i (1 : ℚ) : Fin n → ℚ) j) := by
      ext j; by_cases hj : j = i <;> simp [hj]
    rw [hs, w354702, LinearMap.zero_apply, sub_eq_zero]
    have := congrArg (fun M => Matrix.map M f) (h (Pi.single i 1))
    simp only [Matrix.map_mul, w146447] at this
    convert this using 3
    ext k; exact (RingHom.map_mulVec f δ (Pi.single i 1) k).symm
  have := congrArg (fun F => F z) e
  simpa [w354702, sub_eq_zero] using this

theorem w103866 (R : Type) [CommRing R] (a b : Fin n → R) :
    a ⬝ᵥ (w825663 L R *ᵥ b) = (ad L R a * ad L R b).trace := by
  have hC : ∀ x : Fin n → R, ad L R x = ∑ i, x i • (L.c i).map (Int.cast : ℤ → R) := fun x => rfl
  have ht : ∀ i j, ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)).trace =
      (((L.c i * L.c j).trace : ℤ) : R) := by
    intro i j; simp [Matrix.trace, Matrix.mul_apply]
  rw [hC a, hC b, Finset.sum_mul, Matrix.trace_sum]
  simp_rw [Finset.mul_sum, Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, ht]
  simp only [dotProduct, mulVec, w825663, Matrix.of_apply, Finset.mul_sum, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem w429586 {R : Type} [CommRing R] {A B : Matrix (Fin n) (Fin n) R}
    (h : ∀ a b, a ⬝ᵥ (A *ᵥ b) = a ⬝ᵥ (B *ᵥ b)) : A = B := by
  ext i j
  simpa using h (Pi.single i 1) (Pi.single j 1)

end w841291

section w102514
variable {n : ℕ} (L : w148367 n)

theorem w602771 {R : w427199 n ℝ} (hR : ∀ z, R * ad L ℝ z = ad L ℝ (R *ᵥ z) * R) (hu : IsUnit R.det) :
    Rᵀ * w825663 L ℝ * R = w825663 L ℝ := by
  have hc : ∀ z, ad L ℝ (R *ᵥ z) = R * ad L ℝ z * R⁻¹ := fun z => by
    rw [hR z, mul_assoc, Matrix.mul_nonsing_inv _ hu, mul_one]
  refine w429586 fun a b => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    w103866, w103866, hc, hc]
  rw [show R * ad L ℝ a * R⁻¹ * (R * ad L ℝ b * R⁻¹) = R * (ad L ℝ a * ad L ℝ b) * R⁻¹ by
    simp only [mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hu]]
  rw [Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul _ hu, one_mul]

theorem w590021 {R : w427199 n ℝ} (hR : ∀ z, R * ad L ℝ z = ad L ℝ (R *ᵥ z) * R) (hu : IsUnit R.det)
    {J : Fin n → ℝ} (w513829 : J ∈ w715738 L) : R *ᵥ J ∈ w715738 L := by
  obtain ⟨h3, hp⟩ := w513829
  have hK := w602771 L hR hu
  have hs : ∀ k : ℕ, R * ad L ℝ J ^ k = ad L ℝ (R *ᵥ J) ^ k * R := fun k => (SemiconjBy.pow_right (hR J) k)
  have w384496 : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  have hc : ∀ k : ℕ, ad L ℝ (R *ᵥ J) ^ k = R * ad L ℝ J ^ k * R⁻¹ := fun k => by
    rw [hs k, mul_assoc, w384496, mul_one]
  refine ⟨?_, ?_⟩
  · have h1 := hc 1
    rw [pow_one, pow_one] at h1
    rw [hc 3, h3, h1]; simp [Matrix.mul_neg, Matrix.neg_mul]
  · have hT : (R⁻¹)ᴴ * w825663 L ℝ = w825663 L ℝ * R := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      conv_lhs => rw [← hK]
      rw [← mul_assoc, ← mul_assoc, ← Matrix.transpose_mul, w384496, Matrix.transpose_one, one_mul]
    have e : -(w825663 L ℝ * (1 + (2:ℝ) • ad L ℝ (R *ᵥ J) ^ 2)) =
        (R⁻¹)ᴴ * (-(w825663 L ℝ * (1 + (2:ℝ) • ad L ℝ J ^ 2))) * R⁻¹ := by
      rw [hc]
      calc _ = -(w825663 L ℝ * R * (1 + (2:ℝ) • ad L ℝ J ^ 2) * R⁻¹) := by
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
                Matrix.one_mul, mul_assoc, w384496]
        _ = _ := by rw [← hT]; simp only [Matrix.mul_neg, Matrix.neg_mul, mul_assoc]
    rw [e]
    refine hp.conjTranspose_mul_mul_same fun v w h => ?_
    simpa [Matrix.mulVec_mulVec, w384496] using congrArg (R *ᵥ ·) h

theorem w518984 (D : w063846) {x : w295602 D.n ℝ} (hx : x ∈ D.X) {Q : w427199 D.n ℚ}
    (hQ : ∀ a, Q * ad D.L ℚ a = ad D.L ℚ (Q *ᵥ a) * Q) (hd : Q.det ≠ 0)
    (hfx : Q.map (Rat.cast : ℚ → ℝ) *ᵥ x = x) : D.v463352 D Q := by
  have hR : ∀ z, Q.map (Rat.cast : ℚ → ℝ) * ad D.L ℝ z =
      ad D.L ℝ (Q.map (Rat.cast : ℚ → ℝ) *ᵥ z) * Q.map (Rat.cast : ℚ → ℝ) :=
    w576758 D.L (Rat.castHom ℝ) Q hQ
  have hu : IsUnit (Q.map (Rat.cast : ℚ → ℝ)).det := by
    rw [show (Q.map (Rat.cast : ℚ → ℝ)).det = ((Q.det : ℚ) : ℝ) from ((Rat.castHom ℝ).map_det Q).symm]
    exact (Rat.cast_ne_zero.2 hd).isUnit
  refine ⟨?_, rfl, hQ, fun y hy => ?_⟩
  · rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 hd.isUnit), Fintype.card_fin]
  · set R := Q.map (Rat.cast : ℚ → ℝ)
    have cont : Continuous (fun v : w295602 D.n ℝ => R *ᵥ v) := (Matrix.mulVecLin R).continuous_of_finiteDimensional
    have hx' : x ∈ connectedComponentIn (w715738 D.L) D.y₀ := hx
    have hc : IsPreconnected ((fun v => R *ᵥ v) '' connectedComponentIn (w715738 D.L) D.y₀) :=
      isPreconnected_connectedComponentIn.image _ cont.continuousOn
    have hp : (fun v => R *ᵥ v) '' connectedComponentIn (w715738 D.L) D.y₀ ⊆ w715738 D.L := by
      rintro _ ⟨z, hz, rfl⟩; exact w590021 D.L hR hu (connectedComponentIn_subset _ _ hz)
    have h2 := hc.subset_connectedComponentIn ⟨x, hx', hfx⟩ hp
    rw [← connectedComponentIn_eq hx'] at h2
    exact h2 ⟨y, hy, rfl⟩

end w102514

section w692622
variable {n : ℕ}

theorem w617217 (δ : w427199 n ℚ) : δ.map (Rat.cast : ℚ → ℝ) = δ.map (algebraMap ℚ ℝ) := by
  ext i j; simp

theorem w981291 {R : Type} [CommRing R] [Algebra ℚ R] (δ : w427199 n ℚ) (P : ℚ[X]) :
    (aeval δ P).map (algebraMap ℚ R) = aeval (δ.map (algebraMap ℚ R)) P :=
  (aeval_algHom_apply ((Algebra.ofId ℚ R).mapMatrix) δ P).symm

theorem w067412 {K : Type} [CommRing K] [Algebra ℚ K] {M : w427199 n K} {w : Fin n → K} {μ : K}
    (h : M *ᵥ w = μ • w) (P : ℚ[X]) : aeval M P *ᵥ w = aeval μ P • w := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [Matrix.add_mulVec, hp, hq, add_smul]
  | monomial k c =>
    have hk : M ^ k *ᵥ w = μ ^ k • w := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, pow_succ', mul_smul]
    rw [aeval_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Matrix.smul_mulVec, hk, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_assoc]

theorem w922804 {R : Type} [CommRing R] (X Y : w427199 n R) (u u' : Fin n → R) :
    (X *ᵥ u) ⬝ᵥ (Y *ᵥ u') = u ⬝ᵥ ((Xᵀ * Y) *ᵥ u') := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec u Xᵀ, Matrix.vecMul_transpose]

theorem w847037 {B C M : w427199 n ℝ} (h : Bᵀ * M = M * C) (f : ℚ[X]) : (aeval B f)ᵀ * M = M * aeval C f := by
  have hs : ∀ i : ℕ, (Bᵀ) ^ i * M = M * C ^ i := fun i =>
    ((SemiconjBy.pow_right (show SemiconjBy M C Bᵀ from h.symm) i)).eq.symm
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Matrix.transpose_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.transpose_smul, Matrix.transpose_pow, smul_mul_assoc, hs, mul_smul_comm]

theorem w870993 {M Q : w427199 n ℝ} (hM : M.PosDef) (hQ : Qᵀ * M * Q = M) (hu : IsUnit Q.det) (f : ℚ[X])
    (h : aeval Q f * aeval Q f = 0) : aeval Q f = 0 := by
  have h1 : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  have h2 : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul _ hu
  have s1 : Qᵀ * M = M * Q⁻¹ := by
    calc Qᵀ * M = Qᵀ * M * Q * Q⁻¹ := by rw [mul_assoc (Qᵀ * M), h1, mul_one]
      _ = M * Q⁻¹ := by rw [hQ]
  have s2 : (Q⁻¹)ᵀ * M = M * Q := by
    calc (Q⁻¹)ᵀ * M = (Q⁻¹)ᵀ * (Qᵀ * M * Q) := by rw [hQ]
      _ = M * Q := by rw [← mul_assoc, ← mul_assoc, ← Matrix.transpose_mul, h1, Matrix.transpose_one, one_mul]
  have t1 := w847037 s1 f
  have t2 := w847037 s2 f
  have hc : Commute Q Q⁻¹ := h1.trans h2.symm
  have w672386 : Commute (aeval Q f) (aeval Q⁻¹ f) := by
    rw [aeval_eq_sum_range, aeval_eq_sum_range]
    refine Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ?_
    exact ((hc.pow_pow i j).smul_left _).smul_right _
  set A := aeval Q f
  set A' := aeval Q⁻¹ f
  have w573381 : ∀ v, A *ᵥ v = 0 := by
    intro v
    have w088162 : A *ᵥ (A *ᵥ v) = 0 := by rw [Matrix.mulVec_mulVec, h, Matrix.zero_mulVec]
    have w420441 : A' *ᵥ (A *ᵥ v) = 0 := by
      by_contra w713276
      have hpos := hM.dotProduct_mulVec_pos w713276
      rw [star_trivial] at hpos
      have : (A' *ᵥ (A *ᵥ v)) ⬝ᵥ (M *ᵥ (A' *ᵥ (A *ᵥ v))) = 0 := by
        rw [Matrix.mulVec_mulVec (A *ᵥ v) M A', w922804, ← mul_assoc, t2, mul_assoc, w672386.eq, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec, w088162, Matrix.mulVec_zero, Matrix.mulVec_zero, dotProduct_zero]
      exact (lt_irrefl _ (this ▸ hpos))
    by_contra w713276
    have hpos := hM.dotProduct_mulVec_pos w713276
    rw [star_trivial] at hpos
    have : (A *ᵥ v) ⬝ᵥ (M *ᵥ (A *ᵥ v)) = 0 := by
      rw [w922804, t1, ← Matrix.mulVec_mulVec, w420441, Matrix.mulVec_zero, dotProduct_zero]
    exact (lt_irrefl _ (this ▸ hpos))
  ext i j
  simpa using congrFun (w573381 (Pi.single j 1)) i

theorem w516004 (δ : w427199 n ℚ) : IsIntegral ℚ δ := IsIntegral.of_finite ℚ δ

theorem w087992 {δ : w427199 n ℚ} {M : w427199 n ℝ} (hM : M.PosDef)
    (hQ : (δ.map (algebraMap ℚ ℝ))ᵀ * M * δ.map (algebraMap ℚ ℝ) = M) (hd : δ.det ≠ 0) :
    (minpoly ℚ δ).Separable := by
  have hu : IsUnit (δ.map (algebraMap ℚ ℝ)).det := by
    rw [show (δ.map (algebraMap ℚ ℝ)).det = algebraMap ℚ ℝ δ.det from ((algebraMap ℚ ℝ).map_det δ).symm]
    exact ((algebraMap ℚ ℝ).injective.ne_iff.2 hd |>.trans_eq (map_zero _)).isUnit
  have m0 := minpoly.ne_zero (w516004 δ)
  refine (PerfectField.separable_iff_squarefree).2 fun p hp => ?_
  obtain ⟨q, hq⟩ := hp
  have hf : aeval δ (p * q) = 0 := by
    have h0 := w870993 hM hQ hu (p * q) (by
      rw [← map_mul, ← w981291, show p * q * (p * q) = p * p * q * q by ring, ← hq, map_mul, minpoly.aeval,
        zero_mul, Matrix.map_zero _ (map_zero _)])
    rw [← w981291] at h0
    exact Matrix.map_injective (algebraMap ℚ ℝ).injective (h0.trans (Matrix.map_zero _ (map_zero _)).symm)
  have w672845 := minpoly.dvd ℚ δ hf
  rw [hq, show p * p * q = p * (p * q) by ring] at w672845
  have w318146 : p * q ≠ 0 := by rintro h0; exact m0 (by rw [hq, mul_assoc, h0, mul_zero])
  exact isUnit_of_dvd_one ((mul_dvd_mul_iff_right w318146).1 (by rwa [one_mul]))

end w692622

section w593138
variable {n : ℕ}

theorem w960342 {M : w427199 n ℝ} (hM : M.PosDef) {v : Fin n → ℂ} (w573381 : v ≠ 0) :
    0 < (star v ⬝ᵥ (M.map (algebraMap ℝ ℂ) *ᵥ v)).re := by
  set a : Fin n → ℝ := fun i => (v i).re with ha
  set c : Fin n → ℝ := fun i => (v i).im with hc
  have e : (star v ⬝ᵥ (M.map (algebraMap ℝ ℂ) *ᵥ v)).re = a ⬝ᵥ (M *ᵥ a) + c ⬝ᵥ (M *ᵥ c) := by
    simp only [dotProduct, mulVec, ← Finset.sum_add_distrib, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Complex.mul_re, Complex.mul_im, Complex.re_sum, Complex.im_sum, Finset.mul_sum, ha, hc,
      ← Finset.sum_add_distrib]
  rw [e]
  have w173738 := hM.posSemidef.dotProduct_mulVec_nonneg a
  have w597550 := hM.posSemidef.dotProduct_mulVec_nonneg c
  rw [star_trivial] at w173738 w597550
  by_cases h0 : a = 0
  · have c0 : c ≠ 0 := by
      rintro h1; apply w573381; funext i
      exact Complex.ext (congrFun h0 i) (congrFun h1 i)
    have := hM.dotProduct_mulVec_pos c0
    rw [star_trivial] at this
    linarith
  · have := hM.dotProduct_mulVec_pos h0
    rw [star_trivial] at this
    linarith

theorem w948208 {δ : w427199 n ℚ} {M : w427199 n ℝ} (hM : M.PosDef)
    (hQ : (δ.map (algebraMap ℚ ℝ))ᵀ * M * δ.map (algebraMap ℚ ℝ) = M) : ∀ b ∈ w022064 δ, ‖b‖ = 1 := by
  intro b hb
  set w571899 := δ.map (algebraMap ℚ ℂ) with w207675
  have hb' := (mem_rootSet.1 hb).2
  have hch : eval b (w571899.charpoly) = 0 := by
    rw [w207675, Matrix.charpoly_map, eval_map_algebraMap]
    obtain ⟨g, hg⟩ := Matrix.minpoly_dvd_charpoly δ
    rw [hg, map_mul, hb', zero_mul]
  rw [Matrix.eval_charpoly] at hch
  obtain ⟨v, w961853, w573381⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hch
  have w000881 : w571899 *ᵥ v = b • v := by
    rw [Matrix.sub_mulVec, sub_eq_zero] at w573381
    rw [← w573381]; ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  set w229605 := M.map (algebraMap ℝ ℂ) with w406952
  have w894379 : w571899ᴴ * w229605 * w571899 = w229605 := by
    have e1 : w571899ᴴ = ((δ.map (algebraMap ℚ ℝ))ᵀ).map (algebraMap ℝ ℂ) := by
      ext i j; simp [w207675, Matrix.conjTranspose_apply]
    have e2 : w571899 = (δ.map (algebraMap ℚ ℝ)).map (algebraMap ℝ ℂ) := by ext i j; simp [w207675]
    rw [e1, e2, w406952, ← Matrix.map_mul, ← Matrix.map_mul, hQ]
  have hs := w960342 hM w961853
  have key : star (w571899 *ᵥ v) ⬝ᵥ (w229605 *ᵥ (w571899 *ᵥ v)) = star v ⬝ᵥ (w229605 *ᵥ v) := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, w894379]
  rw [w000881, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul] at key
  have s0 : star v ⬝ᵥ (w229605 *ᵥ v) ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hs; exact lt_irrefl _ hs
  have h1 : star b * b = 1 := mul_right_cancel₀ s0 (key.trans (one_mul _).symm)
  have h2 : (Complex.normSq b : ℂ) = 1 := by rw [Complex.normSq_eq_conj_mul_self]; exact h1
  have h3 : Complex.normSq b = 1 := by exact_mod_cast h2
  rw [Complex.normSq_eq_norm_sq] at h3
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg b) two_ne_zero).1 h3

theorem w956193 {δ : w427199 n ℚ} {P : ℚ[X]} (h : ∀ b ∈ w022064 δ, aeval b P ≠ 0) : (aeval δ P).det ≠ 0 := by
  have m0 := minpoly.ne_zero (w516004 δ)
  have hc : IsCoprime P (minpoly ℚ δ) := (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ P _).2 fun a => by
    by_cases ha : aeval a (minpoly ℚ δ) = 0
    · exact Or.inl (h a (mem_rootSet.2 ⟨m0, ha⟩))
    · exact Or.inr ha
  obtain ⟨u, w, e⟩ := hc
  have e2 := congrArg (aeval δ) e
  rw [map_add, map_mul, map_mul, minpoly.aeval, mul_zero, add_zero, map_one] at e2
  intro h0
  have w694113 := congrArg Matrix.det e2
  rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at w694113
  exact zero_ne_one w694113

theorem w432568 {δ : w427199 n ℚ} {P : ℚ[X]} (hP : w068089 (w022064 δ) P) {R : Type} [Field R] [Algebra ℚ R]
    {w : Fin n → R} (hw : δ.map (algebraMap ℚ R) *ᵥ w = w) : aeval (δ.map (algebraMap ℚ R)) P *ᵥ w = w := by
  by_cases w579066 : w = 0
  · simp [w579066]
  have hw1 : δ.map (algebraMap ℚ R) *ᵥ w = (1 : R) • w := by rw [hw, one_smul]
  have m0 := minpoly.ne_zero (w516004 δ)
  have e1 := w067412 hw1 (minpoly ℚ δ)
  rw [← w981291, minpoly.aeval, Matrix.map_zero _ (map_zero _), Matrix.zero_mulVec] at e1
  have h1 : aeval (1 : R) (minpoly ℚ δ) = 0 := by
    by_contra w713276; exact w579066 ((smul_eq_zero.1 e1.symm).resolve_left w713276)
  have w813849 : aeval (1 : ℚ) (minpoly ℚ δ) = 0 := by
    have := aeval_algebraMap_apply (B := R) (1 : ℚ) (minpoly ℚ δ)
    rw [map_one, h1] at this
    exact (algebraMap ℚ R).injective (by rw [← this, map_zero])
  have hr : (1 : ℂ) ∈ w022064 δ :=
    mem_rootSet.2 ⟨m0, by rw [← map_one (algebraMap ℚ ℂ), aeval_algebraMap_apply, w813849, map_zero]⟩
  have hP1 := hP 1 hr
  have w206190 : aeval (1 : ℂ) P = 1 := by
    have := hP1.2 1 hr (by rwa [one_mul])
    rw [one_mul] at this
    exact (mul_eq_left₀ hP1.1).1 this.symm
  have hq : aeval (1 : ℚ) P = 1 := by
    apply (algebraMap ℚ ℂ).injective
    rw [← aeval_algebraMap_apply, map_one, w206190]
  rw [w067412 hw1 P, ← map_one (algebraMap ℚ R), aeval_algebraMap_apply, hq, map_one, one_smul]

end w593138

section w362103
variable {n : ℕ} (L : w148367 n)

theorem w716919 {δ : w427199 n ℚ} (hδ : ∀ a, δ * ad L ℚ a = ad L ℚ (δ *ᵥ a) * δ)
    (hs : (minpoly ℚ δ).Separable) {P : ℚ[X]} (hP : w068089 (w022064 δ) P) :
    ∀ a, aeval δ P * ad L ℚ a = ad L ℚ (aeval δ P *ᵥ a) * aeval δ P := by
  set w571899 := δ.map (algebraMap ℚ ℂ) with w207675
  set w993658 := aeval w571899 P with w898316
  have m0 := minpoly.ne_zero (w516004 δ)
  have w943137 : ∀ z, w571899 * ad L ℂ z = ad L ℂ (w571899 *ᵥ z) * w571899 := w576758 L (algebraMap ℚ ℂ) δ hδ
  have w007336 : ∀ (c : ℂ) (u : Fin n → ℂ), ad L ℂ (c • u) = c • ad L ℂ u := fun c u => (w606867 L ℂ).map_smul c u
  have w196419 : ad L ℂ 0 = 0 := (w606867 L ℂ).map_zero
  have w432456 : ∀ (μ : ℂ) (w : Fin n → ℂ), w ≠ 0 → w571899 *ᵥ w = μ • w → μ ∈ w022064 δ := by
    intro μ w w579066 hw
    have e1 := w067412 hw (minpoly ℚ δ)
    rw [w207675, ← w981291, minpoly.aeval, Matrix.map_zero _ (map_zero _), Matrix.zero_mulVec] at e1
    exact mem_rootSet.2 ⟨m0, by by_contra w713276; exact w579066 ((smul_eq_zero.1 e1.symm).resolve_left w713276)⟩
  have w751357 : ∀ (μ ν : ℂ) (u v : Fin n → ℂ), w571899 *ᵥ u = μ • u → w571899 *ᵥ v = ν • v →
      w571899 *ᵥ (ad L ℂ u *ᵥ v) = (μ * ν) • (ad L ℂ u *ᵥ v) := by
    intro μ ν u v hu w573381
    rw [Matrix.mulVec_mulVec, w943137, ← Matrix.mulVec_mulVec, w573381, hu, w007336, Matrix.mulVec_smul, Matrix.smul_mulVec,
      smul_smul, mul_comm]
  have w000881 : ∀ (μ ν : ℂ) (u v : Fin n → ℂ), w571899 *ᵥ u = μ • u → w571899 *ᵥ v = ν • v →
      w993658 *ᵥ (ad L ℂ u *ᵥ v) = ad L ℂ (w993658 *ᵥ u) *ᵥ (w993658 *ᵥ v) := by
    intro μ ν u v hu w573381
    rw [w898316, w067412 hu, w067412 w573381, w007336, Matrix.mulVec_smul, Matrix.smul_mulVec, smul_smul]
    by_cases h0 : ad L ℂ u *ᵥ v = 0
    · rw [h0, Matrix.mulVec_zero, smul_zero]
    have u0 : u ≠ 0 := by rintro rfl; rw [w196419, Matrix.zero_mulVec] at h0; exact h0 rfl
    have v0 : v ≠ 0 := by rintro rfl; rw [Matrix.mulVec_zero] at h0; exact h0 rfl
    have hb := w751357 μ ν u v hu w573381
    rw [w067412 hb, (hP μ (w432456 μ u u0 hu)).2 ν (w432456 ν v v0 w573381) (w432456 _ _ h0 hb), mul_comm]
  have hsq : Squarefree ((minpoly ℚ δ).map (algebraMap ℚ ℂ)) :=
    ((separable_map (algebraMap ℚ ℂ)).2 hs).squarefree
  have hz : aeval (Matrix.toLinAlgEquiv' w571899) ((minpoly ℚ δ).map (algebraMap ℚ ℂ)) = 0 := by
    have e : aeval (Matrix.toLinAlgEquiv' w571899) ((minpoly ℚ δ).map (algebraMap ℚ ℂ)) =
        Matrix.toLinAlgEquiv' (aeval w571899 ((minpoly ℚ δ).map (algebraMap ℚ ℂ))) :=
      aeval_algHom_apply (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin n)).toAlgHom w571899
        ((minpoly ℚ δ).map (algebraMap ℚ ℂ))
    rw [e, aeval_map_algebraMap, w207675, ← w981291, minpoly.aeval, Matrix.map_zero _ (map_zero _), map_zero]
  have htop := (Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsq hz).iSup_eigenspace_eq_top
  have w157992 : ∀ (μ : ℂ) (u : Fin n → ℂ), u ∈ Module.End.eigenspace (Matrix.toLinAlgEquiv' w571899) μ → w571899 *ᵥ u = μ • u := by
    intro μ u hu; rw [Module.End.mem_eigenspace_iff] at hu; simpa using hu
  have h1 : ∀ (μ : ℂ) (u : Fin n → ℂ), w571899 *ᵥ u = μ • u → w603667 L w993658 u = 0 := by
    intro μ u hu
    have hk : LinearMap.ker (Matrix.toLin' (w603667 L w993658 u)) = ⊤ := by
      rw [eq_top_iff, ← htop, iSup_le_iff]
      intro ν v w573381
      rw [LinearMap.mem_ker, Matrix.toLin'_apply, w354702, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, w000881 μ ν u v hu (w157992 ν v w573381), sub_self]
    exact Matrix.toLin'.injective (by rw [LinearMap.ker_eq_top.1 hk, map_zero])
  have hF : w603667 L w993658 = 0 := by
    refine LinearMap.ker_eq_top.1 (eq_top_iff.2 ?_)
    rw [← htop, iSup_le_iff]
    intro μ u hu
    exact LinearMap.mem_ker.2 (h1 μ u (w157992 μ u hu))
  intro a
  have e := congrArg (fun F => F (fun i => algebraMap ℚ ℂ (a i))) hF
  simp only [w354702, LinearMap.zero_apply, sub_eq_zero] at e
  have hQ : w993658 = (aeval δ P).map (algebraMap ℚ ℂ) := (w981291 δ P).symm
  rw [hQ, ← w146447,
    show ((aeval δ P).map (algebraMap ℚ ℂ)) *ᵥ (fun i => algebraMap ℚ ℂ (a i)) =
      fun i => algebraMap ℚ ℂ ((aeval δ P *ᵥ a) i) from
      funext fun k => (RingHom.map_mulVec (algebraMap ℚ ℂ) (aeval δ P) a k).symm,
    ← w146447, ← Matrix.map_mul, ← Matrix.map_mul] at e
  exact Matrix.map_injective (algebraMap ℚ ℂ).injective e

end w362103

theorem w510490 : w851079 := by
  intro D x hx δ hδ hd hfx
  have hfx' : δ.map (algebraMap ℚ ℝ) *ᵥ x = x := by rw [← w617217]; exact hfx
  have hu : IsUnit (δ.map (algebraMap ℚ ℝ)).det := by
    rw [show (δ.map (algebraMap ℚ ℝ)).det = algebraMap ℚ ℝ δ.det from ((algebraMap ℚ ℝ).map_det δ).symm]
    exact ((algebraMap ℚ ℝ).injective.ne_iff.2 hd |>.trans_eq (map_zero _)).isUnit
  have hR := w576758 D.L (algebraMap ℚ ℝ) δ hδ
  have hxp : x ∈ w715738 D.L := connectedComponentIn_subset _ _ hx
  have hM := hxp.2
  have hK := w602771 D.L hR hu
  have hcx : δ.map (algebraMap ℚ ℝ) * ad D.L ℝ x = ad D.L ℝ x * δ.map (algebraMap ℚ ℝ) := by rw [hR x, hfx']
  have h2 : δ.map (algebraMap ℚ ℝ) * (1 + (2:ℝ) • ad D.L ℝ x ^ 2) =
      (1 + (2:ℝ) • ad D.L ℝ x ^ 2) * δ.map (algebraMap ℚ ℝ) := by
    have := (SemiconjBy.pow_right (show SemiconjBy (δ.map (algebraMap ℚ ℝ)) (ad D.L ℝ x) (ad D.L ℝ x) from hcx) 2).eq
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, this]
  have w126389 : (δ.map (algebraMap ℚ ℝ))ᵀ * (-(w825663 D.L ℝ * (1 + (2:ℝ) • ad D.L ℝ x ^ 2))) * δ.map (algebraMap ℚ ℝ) =
      -(w825663 D.L ℝ * (1 + (2:ℝ) • ad D.L ℝ x ^ 2)) := by
    calc _ = -((δ.map (algebraMap ℚ ℝ))ᵀ * w825663 D.L ℝ * (δ.map (algebraMap ℚ ℝ) * (1 + (2:ℝ) • ad D.L ℝ x ^ 2))) := by
          rw [h2]; simp only [Matrix.mul_neg, Matrix.neg_mul, mul_assoc]
      _ = _ := by rw [← mul_assoc, hK]
  have hsep := w087992 hM w126389 hd
  refine ⟨w518984 D hx hδ hd hfx, hsep, w948208 hM w126389, fun P hP =>
    ⟨w518984 D hx (w716919 D.L hδ hsep hP) (w956193 fun b hb => (hP b hb).1) ?_, fun a ha => ?_⟩⟩
  · rw [w617217, w981291]; exact w432568 hP hfx'
  · have := w432568 hP (R := ℚ) (w := a) (by simpa using ha)
    simpa using this

end w581521.w851932
