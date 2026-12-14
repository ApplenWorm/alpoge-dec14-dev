import P.M07053
import P.M56236
import P.M02029
import P.M13032

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.LT.A.v288669
open Matrix w581521.L Module Real
open w581521.W (w093127 w039537 w137743)
open NormedSpace (exp)
variable {n m : ℕ} {L : w148367 n} {y : w295602 n ℝ} {r : w295602 n ℝ →ₗ[ℝ] w427199 m ℝ} {j E P Q T : w427199 m ℝ} {a f : w427199 m ℚ}

theorem w623435 {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (δ : 𝔸) {φ : ℝ → 𝔸}
    (h : ∀ t, HasDerivAt φ (δ * φ t) t) : exp (-δ) * φ 1 = φ 0 := by
  have d : ∀ t : ℝ, HasDerivAt (fun t : ℝ => exp (t • -δ) * φ t) 0 t := fun t =>
    ((hasDerivAt_exp_smul_const (-δ) t).fun_mul (h t)).congr_deriv (by noncomm_ring)
  simpa using is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) 1 0
section
open scoped Matrix.Norms.Operator
theorem w055457 (h : j * (j * E) = -E) : exp (-((π / 2) • j)) * (j * E) = E := by
  have := w623435 ((π / 2) • j) (φ := fun t => cos (π / 2 * t) • E + sin (π / 2 * t) • (j * E)) fun t =>
    ((((hasDerivAt_id' t).const_mul (π / 2)).cos.smul_const E).fun_add
      (((hasDerivAt_id' t).const_mul (π / 2)).sin.smul_const (j * E))).congr_deriv (by
      simp only [mul_add, smul_mul_assoc, mul_smul_comm, h]; module)
  simp only [mul_one, mul_zero, cos_pi_div_two, sin_pi_div_two, cos_zero, sin_zero, zero_smul, one_smul, zero_add, add_zero] at this
  exact this
theorem w239114 (h : y ∈ w715738 L) (e : ∀ x, j * r x - r x * j = (2 : ℝ) • r (ad L ℝ y *ᵥ x)) (x : w295602 n ℝ) :
    exp (-((π / 2) • j)) * r (w178655 L y *ᵥ x) * exp ((π / 2) • j) = r x := by
  have c : ad L ℝ y *ᵥ ad L ℝ y *ᵥ ad L ℝ y *ᵥ x = -(ad L ℝ y *ᵥ x) := w936305.1 (w383314 h x)
  have := w064944 ((π / 2) • j) (φ := fun t => r x + r (ad L ℝ y *ᵥ ad L ℝ y *ᵥ x) - cos (π * t) • r (ad L ℝ y *ᵥ ad L ℝ y *ᵥ x) +
    sin (π * t) • r (ad L ℝ y *ᵥ x)) fun t => (((((hasDerivAt_id' t).const_mul π).cos.smul_const _).const_sub _).fun_add
      (((hasDerivAt_id' t).const_mul π).sin.smul_const _)).congr_deriv (by
      have e2 := e (ad L ℝ y *ᵥ ad L ℝ y *ᵥ x)
      rw [c, map_neg] at e2
      simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm]
      linear_combination (norm := module) -((π / 2) • e x) - (π / 2 * (1 - cos (π * t))) • e2 -
        (π / 2 * sin (π * t)) • e (ad L ℝ y *ᵥ x))
  simp only [mul_one, mul_zero, cos_pi, sin_pi, cos_zero, sin_zero, zero_smul, one_smul, add_zero, add_sub_cancel_right, neg_smul,
    sub_neg_eq_add] at this
  rw [w178655, add_mulVec, one_mulVec, two_smul, add_mulVec, sq, ← mulVec_mulVec, map_add, map_add, ← add_assoc]
  exact this
end

theorem w292371 (w : w260135.w006683) (h : y ∈ w715738 L) (w344810 : Function.Injective r) (w744003 : ∀ x z, r (ad L ℝ x *ᵥ z) = r x * r z - r z * r x)
    {v₀ : w295602 m ℂ} (w592866 : ∀ v, ∃ A ∈ Algebra.adjoin ℂ (Set.range fun x => w418758.w499812 (r x)), A *ᵥ v₀ = v)
    (sp : ∀ A ∈ Algebra.adjoin ℂ (Set.range fun x => w418758.w499812 (r x)), A *ᵥ v₀ = 0 → A = 0) :
    ∃ H : w427199 m ℝ, H.PosDef ∧ ∀ x, (r x)ᵀ * H = -(H * r (w178655 L y *ᵥ x)) :=
  w418758.w791193 w (K.w760178 L) (w178655 L y).mulVecLin (K.w496529 L) r w605519 (v594492 h) (w582246 h.1).w059037 w198395 (fun x z u =>
      (w519622 x z u).trans (by rw [w605519 x, mulVec_neg, dotProduct_neg, neg_neg, w198395]; rfl)) (fun x z =>
    show x ⬝ᵥ w825663 L ℝ *ᵥ w178655 L y *ᵥ z = (w178655 L y *ᵥ x) ⬝ᵥ w825663 L ℝ *ᵥ z by
      rw [mulVec_mulVec, ← w220697 h, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]) (fun x d => by
      have := (w396750 h).dotProduct_mulVec_pos d
      rwa [star_trivial, w581521.L.w814766, neg_mulVec, dotProduct_neg, neg_pos, ← mulVec_mulVec] at this)
    (fun u e => w128633 h (ext_iff_mulVec.2 fun x => (K.w820623 (K.w490907 h fun z => by
      rw [K.w090977, K.w405808, neg_eq_zero]; exact e x z)).trans (zero_mulVec x).symm)) w344810 w744003 w592866 sp
section
variable {𝒜 : Type} [Ring 𝒜] [Algebra ℝ 𝒜] {k : ℕ} (b : Basis (Fin k) ℝ 𝒜) (s : w295602 n ℝ →ₗ[ℝ] 𝒜)
theorem v888293 (M : w427199 k ℝ) (v : w295602 k ℝ) : w418758.w499812 M *ᵥ v337716 v = v337716 (M *ᵥ v) := (w801708 M v).symm
theorem v357555 (l : Fin k) : v337716 (b.repr (b l)) = Pi.single l 1 := funext fun i => by
  by_cases e : l = i <;> simp [v337716, e, eq_comm]
theorem w517646 {M N : Matrix (Fin m) (Fin k) ℝ} (e : ∀ B, M *ᵥ b.repr B = N *ᵥ b.repr B) : M = N :=
  ext_iff_mulVec.2 fun v => (b.equivFun.surjective v).elim fun B g => g ▸ e B
theorem w621589 (g : Algebra.adjoin ℝ (Set.range s) = ⊤) (v : w295602 k ℂ) :
    ∃ A ∈ Algebra.adjoin ℂ (Set.range fun x => w418758.w499812 (Algebra.leftMulMatrix b (s x))), A *ᵥ v337716 (b.repr 1) = v :=
  ⟨∑ l, v l • w418758.w499812 (Algebra.leftMulMatrix b (b l)), sum_mem fun l _ => Subalgebra.smul_mem _ (by
    exact Algebra.adjoin_le (S := ((Algebra.adjoin ℂ (Set.range fun x => w418758.w499812 (Algebra.leftMulMatrix b (s x)))).restrictScalars ℝ).comap
      (w418758.w499812.comp (Algebra.leftMulMatrix b))) (by rintro _ ⟨x, rfl⟩; exact Algebra.subset_adjoin (R := ℂ) ⟨x, rfl⟩)
      (g.ge (Algebra.mem_top (x := b l)))) _, by
    simp only [sum_mulVec, smul_mulVec, v888293, Algebra.leftMulMatrix_mulVec_repr, mul_one, v357555]
    exact (pi_eq_sum_univ' v).symm⟩
theorem w320835 : ∀ A ∈ Algebra.adjoin ℂ (Set.range fun x => w418758.w499812 (Algebra.leftMulMatrix b (s x))), A *ᵥ v337716 (b.repr 1) = 0 → A = 0 :=
  fun A g z => ext_of_mulVec_single fun l => by
  obtain ⟨M, u⟩ : ∃ M : w427199 k ℝ, ∀ B, M *ᵥ b.repr B = b.repr (B * b l) :=
    ⟨_, LinearMap.toMatrix_mulVec_repr b b (LinearMap.mulRight ℝ (b l))⟩
  have c : Commute (w418758.w499812 M) A := Algebra.commute_of_mem_adjoin_of_forall_mem_commute g (by
    rintro _ ⟨x, rfl⟩
    exact Commute.map (w517646 b fun B => by simp only [← mulVec_mulVec, u, Algebra.leftMulMatrix_mulVec_repr, mul_assoc]) w418758.w499812)
  rw [← v357555 b, ← one_mul (b l), ← u, ← v888293, mulVec_mulVec, ← c.eq, ← mulVec_mulVec, z, mulVec_zero, zero_mulVec]
theorem push (ι : 𝒜 →ₐ[ℝ] w427199 m ℝ) {H : w427199 k ℝ} (H1 : H.PosDef) : ∃ G : w427199 m ℝ, G.PosDef ∧ ∀ A B,
    (Algebra.leftMulMatrix b A)ᵀ * H = -(H * Algebra.leftMulMatrix b B) → ι B * G = -(G * (ι A)ᵀ) := by
  obtain ⟨p, hp⟩ : ∃ p : Fin m → Matrix (Fin m) (Fin k) ℝ, ∀ i (B : 𝒜), p i *ᵥ b.repr B = ι B *ᵥ Pi.single i 1 :=
    ⟨fun i => of fun u l => ι (b l) u i, fun i B => funext fun u => by
      conv_rhs => rw [← b.sum_repr B, mulVec_single_one, map_sum]
      simp [mulVec, dotProduct, Matrix.sum_apply, mul_comm]⟩
  have pl : ∀ i A, ι A * p i = p i * Algebra.leftMulMatrix b A := fun i A => w517646 b fun B => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hp, Algebra.leftMulMatrix_mulVec_repr, hp, mulVec_mulVec, map_mul]
  have s0 := fun i => H1.inv.posSemidef.mul_mul_conjTranspose_same (p i)
  have u := (isUnit_iff_isUnit_det H).1 H1.isUnit
  refine ⟨∑ i, p i * H⁻¹ * (p i)ᴴ, .of_dotProduct_mulVec_pos (posSemidef_sum _ fun i _ => s0 i).1 fun v v0 => ?_, fun A B e => ?_⟩
  · obtain ⟨i, d⟩ := Function.ne_iff.1 v0
    rw [sum_mulVec, dotProduct_sum]
    refine Finset.sum_pos' (fun i _ => (s0 i).dotProduct_mulVec_nonneg v) ⟨i, Finset.mem_univ i, ?_⟩
    have := H1.inv.dotProduct_mulVec_pos (x := (p i)ᴴ *ᵥ v) fun z => d (by
      have := dotProduct_mulVec v (p i) (b.repr 1)
      rwa [hp, map_one, one_mulVec, dotProduct_single, mul_one, ← mulVec_transpose, show (p i)ᵀ *ᵥ v = 0 from z, zero_dotProduct] at this)
    rwa [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec] at this
  · have : Algebra.leftMulMatrix b B * H⁻¹ = -(H⁻¹ * (Algebra.leftMulMatrix b A)ᵀ) := by
      linear_combination (norm := noncomm_ring) H⁻¹ * e * H⁻¹ - nonsing_inv_mul H u * Algebra.leftMulMatrix b B * H⁻¹ -
        H⁻¹ * (Algebra.leftMulMatrix b A)ᵀ * mul_nonsing_inv H u
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_assoc, ← Matrix.mul_assoc, pl, Matrix.mul_assoc (p i), this,
      Matrix.mul_assoc _ (p i)ᵀ, ← transpose_mul, pl, transpose_mul, Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
end
theorem v620471 (w : w260135.w006683) (h : y ∈ w715738 L) (w344810 : Function.Injective r) (w744003 : ∀ x z, r (ad L ℝ x *ᵥ z) = r x * r z - r z * r x) :
    ∃ G : w427199 m ℝ, G.PosDef ∧ ∀ x, r (w178655 L y *ᵥ x) * G = -(G * (r x)ᵀ) := by
  let 𝒜 := Algebra.adjoin ℝ (Set.range r)
  let b := finBasis ℝ 𝒜
  let s : w295602 n ℝ →ₗ[ℝ] 𝒜 := r.codRestrict 𝒜.toSubmodule fun x => Algebra.subset_adjoin ⟨x, rfl⟩
  have w582664 : ∀ x z, s (ad L ℝ x *ᵥ z) = s x * s z - s z * s x := fun x z => Subtype.ext (w744003 x z)
  obtain ⟨H, H1, H2⟩ := w292371 (r := (Algebra.leftMulMatrix b).toLinearMap ∘ₗ s) w h
    (fun x z e => w344810 (congrArg Subtype.val (Algebra.leftMulMatrix_injective b e))) (fun x z => by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, w582664, map_sub, map_mul]) (w621589 b s (top_unique
      ((Algebra.adjoin_adjoin_coe_preimage (s := Set.range r)).ge.trans (Algebra.adjoin_mono fun A ⟨x, e⟩ => ⟨x, Subtype.ext e⟩))))
    (w320835 b s)
  exact (push b 𝒜.val H1).imp fun G g => ⟨g.1, fun x => g.2 (s x) (s _) (H2 x)⟩

theorem w432297 (φ : ℝ →ₗ[ℚ] ℚ) (f : w427199 m ℚ) (P : w427199 m ℝ) : (w093127 f * P).map φ = f * P.map φ ∧ (P * w093127 f).map φ = P.map φ * f :=
  ⟨Matrix.ext fun u v => by simp [w093127, mul_apply, ← Rat.smul_def], Matrix.ext fun u v => by
    simp only [w093127, mul_apply, map_apply, map_sum, mul_comm (P _ _), ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm (f _ _)]⟩
theorem w225086 (e : ∀ φ : ℝ →ₗ[ℚ] ℚ, P.map φ = Q.map φ) : P = Q := Matrix.ext fun u v => sub_eq_zero.1
  ((forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => (map_sub φ _ _).trans (sub_eq_zero.2 (congrFun₂ (e φ) u v)))
theorem w397363 (i : Irreducible (minpoly ℚ a)) {c : w427199 m ℚ} (k : c ∈ Algebra.adjoin ℚ {a}) (d : f ≠ 0) (e : f * c = 0) : c = 0 := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at k
  obtain ⟨g, rfl⟩ := k
  refine minpoly.dvd_iff.1 (by_contra fun z => d ?_)
  obtain ⟨u, v, k⟩ := i.coprime_iff_not_dvd.2 z
  have := congrArg (fun q => f * Polynomial.aeval a q) k
  simp only [mul_comm v, map_add, map_mul, minpoly.aeval, mul_zero, zero_add, map_one, mul_one, ← mul_assoc] at this
  rw [← this, show f * Polynomial.aeval a g = 0 from e, zero_mul]
theorem w788272 (c : w609625 Q T) (e : T * P = P * T) (μ : ℝ) : c.E μ * P = P * c.E μ :=
  c.w731930 c (φ := id) (fun t _ v k => by rw [mulVec_mulVec, e, ← mulVec_mulVec, k, mulVec_smul]; rfl) _

theorem w768355 (h : y ∈ w715738 L) {A G : w427199 m ℝ} (ar : ∀ x, A * r x = r x * A) (k : ∀ P, P * A = A * P → (∀ x, P * r x = r x * P) →
    (∀ x, r x * P = 0) → P = 0) (w087246 : Q.PosDef) (i : G * Q = 1) (w105579 : ∀ x, (r x)ᵀ * Q = -(Q * r (w178655 L y *ᵥ x))) (v : w295602 m ℝ)
    (e : ∀ x, r x *ᵥ v = 0) : v = 0 := by
  have w358612 : Qᵀ = Q := w087246.1
  have o : Q * ∑ l, -(r (w178655 L y *ᵥ Pi.single l 1) * r (Pi.single l 1)) = ∑ l, (r (Pi.single l 1))ᵀ * Q * r (Pi.single l 1) := by
    simp only [Finset.mul_sum, w105579, mul_neg, neg_mul, mul_assoc]
  obtain ⟨c⟩ := w240553 w087246 (T := ∑ l, -(r (w178655 L y *ᵥ Pi.single l 1) * r (Pi.single l 1))) (by
    rw [← w358612, ← transpose_mul, w358612, o]
    simp only [transpose_sum, transpose_mul, transpose_transpose, w358612, mul_assoc])
  have z : ∀ x, r x * c.E 0 = 0 := fun x => ext_iff_mulVec.2 fun u => by
    have t := congrArg (fun s => (c.E 0 *ᵥ u) ⬝ᵥ Q *ᵥ s) (c.w335017 0 u)
    rw [← mulVec_mulVec, zero_mulVec]
    generalize c.E 0 *ᵥ u = u at *
    simp only [zero_smul, mulVec_zero, dotProduct_zero] at t
    rw [mulVec_mulVec, o, sum_mulVec, dotProduct_sum] at t
    simp only [← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose] at t
    rw [pi_eq_sum_univ' x, map_sum, sum_mulVec]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [map_smul, smul_mulVec, show r (Pi.single l 1) *ᵥ u = 0 from by_contra fun d => (w087246.dotProduct_mulVec_pos d).ne' ((Finset.sum_eq_zero_iff_of_nonneg fun l _ =>
      w087246.posSemidef.dotProduct_mulVec_nonneg _).1 t l (Finset.mem_univ l)), smul_zero]
  rw [← c.w859079 (a := 0) (v := v) (by simp [sum_mulVec, neg_mulVec, ← mulVec_mulVec, e]), k _ (w788272 c (by
    exact (Commute.sum_right _ _ _ fun l _ => (Commute.mul_right (ar _) (ar _)).neg_right).symm.eq) 0) (fun x => ?_) z,
    zero_mulVec]
  have t := congrArg transpose (z (w178655 L y *ᵥ x))
  have t' := w105579 (w178655 L y *ᵥ x)
  have t'' : (c.E 0)ᵀ * Q = Q * c.E 0 := c.sym _
  rw [v594492 h] at t'
  rw [transpose_mul, transpose_zero] at t
  linear_combination (norm := noncomm_ring) G * (c.E 0)ᵀ * t' - G * t * Q - G * t'' * r x - i * c.E 0 * r x - z x
theorem v537254 (w : w260135.w006683) (h : y ∈ w715738 L) (w344810 : Function.Injective r) (w744003 : ∀ x z, r (ad L ℝ x *ᵥ z) = r x * r z - r z * r x)
    {A S : w427199 m ℝ} {ω : w427199 n ℝ} (ar : ∀ x, A * r x = r x * A) (w641236 : ∀ x, r (ω *ᵥ x) = A * A * r x) (w442321 : ω * w178655 L y = w178655 L y * ω)
    (ae : A * E = E * A) (w221971 : E * E = E) (k : ∀ P, P * A = A * P → (∀ x, P * r x = r x * P) → P * E = E * P ∧
      (E * P = 0 → P = 0) ∧ ((∀ x, r x * P = 0) → P = 0)) (a0 : ∀ v, A *ᵥ v = 0 → v = 0) (s1 : Sᵀ = S)
    (s2 : ∀ x, (r x)ᵀ * S = -(S * r (w178655 L y *ᵥ x))) (w624511 : Aᵀ * S = -(S * A)) (w886459 : ∀ v, E *ᵥ v = v → v ≠ 0 → 0 < v ⬝ᵥ S *ᵥ v) :
    S.PosDef := by
  have sg : ∀ Q T : w427199 m ℝ, Q.PosDef → Tᵀ * Q = Q * T → T * A = A * T → (∀ x, T * r x = r x * T) →
      (∀ (μ : ℝ) v, E *ᵥ v = v → v ≠ 0 → T *ᵥ v = μ • v → 0 < μ) → (Q * T).PosDef := fun Q T q t1 t2 w823203 w748634 => by
    obtain ⟨c⟩ := w240553 q t1
    have := c.pos id fun μ e => by
      obtain ⟨u, u0, g⟩ := c.w648953 μ e
      obtain ⟨w456038, w475049, -⟩ := k _ (w788272 c t2 μ) fun x => w788272 c (w823203 x) μ
      obtain ⟨v, d⟩ := not_forall.1 fun z => u0 (by rw [← c.w859079 g, w475049 (ext_iff_mulVec.2 z), zero_mulVec])
      refine w748634 μ _ (by rw [mulVec_mulVec, ← mul_assoc, w221971]) (zero_mulVec v ▸ d) ?_
      rw [← w456038, ← mulVec_mulVec]; exact c.w335017 μ _
    rwa [c.id] at this
  obtain ⟨G, g1, g2⟩ := v620471 w h w344810 w744003
  obtain ⟨Q, w087246, i, i'⟩ : ∃ Q : w427199 m ℝ, Q.PosDef ∧ G * Q = 1 ∧ Q * G = 1 := ⟨G⁻¹, g1.inv,
    mul_nonsing_inv G ((isUnit_iff_isUnit_det G).1 g1.isUnit), nonsing_inv_mul G ((isUnit_iff_isUnit_det G).1 g1.isUnit)⟩
  have w105579 : ∀ x, (r x)ᵀ * Q = -(Q * r (w178655 L y *ᵥ x)) := fun x => by
    linear_combination (norm := noncomm_ring) Q * g2 x * Q - i' * (r x)ᵀ * Q - Q * r (w178655 L y *ᵥ x) * i
  have inv := w768355 h ar (fun P u v => (k P u v).2.2) w087246 i w105579
  have a2 : A * A * G = G * (Aᵀ * Aᵀ) := sub_eq_zero.1 (ext_iff_mulVec.2 fun v => (inv _ fun x => by
    have t := g2 (ω *ᵥ w178655 L y *ᵥ x)
    have t' := g2 (w178655 L y *ᵥ x)
    rw [mulVec_mulVec _ _ ω, ← w442321, ← mulVec_mulVec, v594492 h, w641236, w641236, transpose_mul, transpose_mul] at t
    rw [v594492 h] at t'
    rw [mulVec_mulVec, show r x * (A * A * G - G * (Aᵀ * Aᵀ)) = 0 by
      linear_combination (norm := noncomm_ring) t - t' * (Aᵀ * Aᵀ) - ar x * A * G - A * ar x * G, zero_mulVec]).trans (zero_mulVec v).symm)
  have a3 : Aᵀ * Aᵀ * Q = Q * (A * A) := by
    linear_combination (norm := noncomm_ring) -(Q * a2 * Q) - i' * Aᵀ * Aᵀ * Q + Q * A * A * i
  have p1 := (sg Q (-(A * A)) w087246 (by rw [transpose_neg, transpose_mul, neg_mul, a3, mul_neg]) (by noncomm_ring) (fun x => by
    linear_combination (norm := noncomm_ring) -(A * ar x) - ar x * A) fun μ v e d g => by
      have := w886459 (A *ᵥ v) (by rw [mulVec_mulVec, ← ae, ← mulVec_mulVec, e]) (mt (a0 v) d)
      rw [← vecMul_transpose A v, ← dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mulVec_mulVec, w624511, neg_mul, mul_assoc,
        ← mul_neg, ← mulVec_mulVec, g, mulVec_smul, dotProduct_smul, smul_eq_mul] at this
      exact (mul_pos_iff_of_pos_right (w886459 v e d)).1 this).add_posSemidef (w087246.posSemidef.conjTranspose_mul_mul_same A)
  rw [conjTranspose_eq_transpose_of_trivial] at p1
  have p2 : ∀ x, (r x)ᵀ * (Q * -(A * A) + Aᵀ * Q * A) = -((Q * -(A * A) + Aᵀ * Q * A) * r (w178655 L y *ᵥ x)) := fun x => by
    have t := congrArg transpose (ar x)
    have t' := ar (w178655 L y *ᵥ x)
    rw [transpose_mul, transpose_mul] at t
    linear_combination (norm := noncomm_ring) -(w105579 x * A * A) + t * Q * A + Aᵀ * w105579 x * A - Q * A * t' - Q * t' * A + Aᵀ * Q * t'
  have w042049 : Aᵀ * (Q * -(A * A) + Aᵀ * Q * A) = -((Q * -(A * A) + Aᵀ * Q * A) * A) := by
    linear_combination (norm := noncomm_ring) a3 * A
  generalize Q * -(A * A) + Aᵀ * Q * A = R at *
  obtain ⟨T, rfl⟩ : ∃ T, S = R * T := ⟨R⁻¹ * S, (mul_nonsing_inv_cancel_left R S ((isUnit_iff_isUnit_det R).1 p1.isUnit)).symm⟩
  have w182631 : Rᵀ = R := p1.1
  refine sg R T p1 (by rw [← s1, transpose_mul, w182631]) (p1.isUnit.mul_left_cancel (by
    linear_combination (norm := noncomm_ring) w624511 - w042049 * T)) (fun x => p1.isUnit.mul_left_cancel (by
    rw [← v594492 h x]; linear_combination (norm := noncomm_ring) s2 (w178655 L y *ᵥ x) - p2 (w178655 L y *ᵥ x) * T)) fun μ v e d g => ?_
  have := w886459 v e d
  rw [← mulVec_mulVec, g, mulVec_smul, dotProduct_smul, smul_eq_mul] at this
  exact (mul_pos_iff_of_pos_right (p1.dotProduct_mulVec_pos d)).1 this

theorem v585129 (w : w260135.w006683) : w569026.w184742 := by
  rintro D m ρ ψ a y z t e ⟨cut, ⟨pr, a0⟩, w051283, -, -, sub⟩
  have h := w915505 cut.w996675.2.2.2
  obtain ⟨c1, -, w915672, w905775, w383179, w550517, ω, w548892, w421463, -⟩ := pr.cm
  obtain ⟨-, -, -, w674330, -, w399631, w514551⟩ := pr.inv 0
  have ty := (cut.inv 0).2.2.2
  obtain ⟨t1, t2⟩ := pr.two 0 y cut.w996675.2.2.2 ty
  obtain ⟨⟨k, w873201⟩, e0⟩ : (∃ k, ρ k ≠ 0) ∧ e 0 ≠ 0 := by
    obtain ⟨H, φ, c, y', t', -, -, s⟩ := sub 0
    obtain ⟨H', φ', c', e', s1, s2, -, w624511⟩ := s 0
    have := mt (w624511.w319400.2.2.2 (v337716 H'.y₀)) fun z => s1.hom.1.1 (w369817 z)
    exact ⟨not_forall.1 fun z => this (by simp [w926680.w373212, w926680.w871141, z]), fun z => this (by rw [← s2, z]; simp [w926680.w871141])⟩
  let F := (Rat.castHom ℝ).mapMatrix (m := Fin m)
  have w863139 : ∀ M : w427199 m ℚ, F Mᵀ = (F M)ᵀ := fun _ => rfl
  obtain ⟨r, hr⟩ : ∃ r : w295602 D.n ℝ →ₗ[ℝ] w427199 m ℝ, ∀ x, r x = ∑ k, x k • w093127 (ρ k) :=
    ⟨Fintype.linearCombination ℝ fun k => w093127 (ρ k), fun _ => rfl⟩
  have r1 : ∀ k, r (Pi.single k 1) = F (ρ k) := fun k => by simp [hr, Pi.single_apply]; rfl
  have ex : ∀ f g : w295602 D.n ℝ →ₗ[ℝ] w427199 m ℝ, (∀ k, f (Pi.single k 1) = g (Pi.single k 1)) → ∀ x, f x = g x := fun f g e =>
    LinearMap.congr_fun ((Pi.basisFun ℝ _).ext fun k => by rw [Pi.basisFun_apply, e])
  have w476353 : ∀ (φ : ℝ →ₗ[ℚ] ℚ) x, (r x).map φ = ∑ k, (φ ∘ x) k • ρ k := fun φ x => Matrix.ext fun u v => by
    simp only [hr, w093127, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, mul_comm (x _), ← Rat.smul_def, map_smul,
      Function.comp, mul_comm (ρ _ _ _)]
  have w744003 : ∀ x z, r (ad D.L ℝ x *ᵥ z) = r x * r z - r z * r x := fun x z => by
    rw [hr, hr, hr]
    refine w357368 _ (fun i j => ?_) x z
    change F _ * F _ - F _ * F _ = _
    rw [← map_mul, ← map_mul, ← map_sub, (pr.lie i j).1]
    ext; simp [F, w093127, Matrix.sum_apply]
  have w344810 : Function.Injective r := (injective_iff_map_eq_zero r).2 fun x z => funext fun i => (forall_dual_apply_eq_zero_iff ℚ _).1
    fun φ => congrFun (((cut.w996675.1.2 (LinearMap.ker (Fintype.linearCombination ℚ ρ)) fun u v (g : ∑ k, v k • ρ k = 0) =>
      (w357368 ρ (fun i j => (pr.lie i j).1) u v).trans (by simp [g])).resolve_right fun g => w873201 (by
        simpa using g.ge (Submodule.mem_top (x := Pi.single k 1)))).le (x := φ ∘ x) ((w476353 φ x).symm.trans (by simp [z]))) i
  have ar : ∀ x, F a * r x = r x * F a := ex (LinearMap.mulLeft ℝ _ ∘ₗ r) (LinearMap.mulRight ℝ _ ∘ₗ r) fun k =>
    show F a * r _ = r _ * F a by rw [r1, ← map_mul, ← map_mul, (pr.lie k k).2.2]
  have w315274 : ∀ x, (r x)ᵀ * F ψ = -(F ψ * r x) := ex (LinearMap.mulRight ℝ _ ∘ₗ (transposeLinearEquiv _ _ ℝ ℝ).toLinearMap ∘ₗ r)
    (-(LinearMap.mulLeft ℝ _ ∘ₗ r)) fun k => show (r _)ᵀ * F ψ = -(F ψ * r _) by
      rw [r1, ← w863139, ← map_mul, ← map_mul, ← map_neg, eq_neg_of_add_eq_zero_left (pr.lie k k).2.1]
  have w262425 : (F a)ᵀ * F ψ = -(F ψ * F a) := by rw [← w863139, ← map_mul, ← map_mul, ← map_neg, eq_neg_of_add_eq_zero_left w915672]
  have w759385 : (F ψ)ᵀ = -F ψ := by rw [← w863139, c1, map_neg]
  have ae : F a * F (e 0) = F (e 0) * F a := by rw [← map_mul, ← map_mul, w399631]
  have key : ∀ P, P * F a = F a * P → (∀ x, P * r x = r x * P) → P * F (e 0) = F (e 0) * P ∧ (F (e 0) * P = 0 → P = 0) ∧
      ((∀ x, r x * P = 0) → P = 0) := fun P p1 p2 => by
    have s := fun φ : ℝ →ₗ[ℚ] ℚ => w051283 (P.map φ) ((w432297 φ a P).2.symm.trans ((congrArg (·.map φ) p1).trans (w432297 φ a P).1)) fun i =>
      (w432297 φ _ P).2.symm.trans ((congrArg (·.map φ) (r1 i ▸ p2 _ : P * F (ρ i) = F (ρ i) * P)).trans (w432297 φ _ P).1)
    have u : ∀ f, f ≠ 0 → F f * P = 0 → P = 0 := fun f d g => w225086 fun φ => (w397363 w905775 (s φ) d ((w432297 φ f P).1.symm.trans
      ((congrArg (·.map φ) g).trans (Matrix.map_zero _ φ.map_zero)))).trans (Matrix.map_zero _ φ.map_zero).symm
    exact ⟨w225086 fun φ => (w432297 φ _ P).2.trans ((Algebra.commute_of_mem_adjoin_singleton_of_commute (s φ) w399631.symm).symm.eq.trans
      (w432297 φ _ P).1.symm), u _ e0, fun g => u _ w873201 (r1 k ▸ g _)⟩
  have zc : ∀ M, M * F a = F a * M → M * z = z * M := fun M => Algebra.commute_of_mem_adjoin_singleton_of_commute w550517
  have ye : r y * F (e 0) = F (e 0) * r y := w225086 fun φ => (w432297 φ _ _).2.trans (Eq.trans (by
    rw [w476353]; exact (w514551 _).1 ((w717446 φ _ y).symm.trans (congrArg _ ty))) (w432297 φ _ _).1.symm)
  rw [w569026.v010796, ← hr] 
  rw [← hr] at t1 t2
  change _ * F _ = -F _ at t1
  change ∀ v, F _ *ᵥ v = v → v ≠ 0 → 0 < v ⬝ᵥ (F ψ * _) *ᵥ v at t2
  change zᵀ * F ψ + F ψ * z = 0 at w383179
  change (F ψ * _).PosDef
  have w630743 : ∀ M, M * r y = r y * M → M * F a = F a * M → M * ((2 : ℝ) • r y + z) = ((2 : ℝ) • r y + z) * M := fun M u v => by
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, u, zc M v]
  have w367541 := w239114 (r := r) (j := (2 : ℝ) • r y + z) h fun x => by
    rw [w744003, add_mul, mul_add, zc _ (ar x).symm, smul_mul_assoc, mul_smul_comm, smul_sub]; abel
  have w030712 : F ψ * -((π / 2) • ((2 : ℝ) • r y + z)) = ((π / 2) • ((2 : ℝ) • r y + z))ᵀ * F ψ := by
    rw [transpose_smul, transpose_add, transpose_smul, smul_mul_assoc, add_mul, smul_mul_assoc, w315274, eq_neg_of_add_eq_zero_left w383179,
      mul_neg, mul_smul_comm, mul_add, mul_smul_comm]; module
  have w022695 := w630743 _ ye.symm ae.symm
  have ja := w630743 _ (ar y) rfl
  generalize (2 : ℝ) • r y + z = j at *
  have x1 := w055457 (j := j) (E := F (e 0)) (by rw [← mul_assoc, ← sq, t1])
  have w838305 := w812465 w030712
  have w862646 := w812465 (φ := F a) (M := (π / 2) • j) (N := (π / 2) • j) (by rw [mul_smul_comm, smul_mul_assoc, ja])
  have w023185 := w755093 ((π / 2) • j)
  rw [exp_transpose] at w838305
  generalize exp ((π / 2) • j) = C, exp (-((π / 2) • j)) = C' at *
  have w330657 : ∀ x, C * r x = r (w178655 D.L y *ᵥ x) * C := fun x => by rw [← w367541 x, ← mul_assoc, ← mul_assoc, w023185, one_mul]
  have w291764 : C * F (e 0) = j * F (e 0) := by linear_combination (norm := noncomm_ring) w023185 * j * F (e 0) - C * x1
  obtain ⟨w456038, w475049, -⟩ := key (C * C + 1) (by linear_combination (norm := noncomm_ring) -(C * w862646) - w862646 * C) fun x => by
    rw [add_mul, mul_add, mul_assoc, w330657, ← mul_assoc, w330657, v594492 h, mul_assoc, mul_one, one_mul]
  have w252284 := w475049 (w456038.symm.trans (by linear_combination (norm := noncomm_ring) C * w291764 - C * w022695 + w291764 * j + j * w022695 + t1))
  refine v537254 w h w344810 w744003 (ω := w343542 ω) ar (ex (r ∘ₗ (w343542 ω).mulVecLin) (LinearMap.mulLeft ℝ _ ∘ₗ r) fun k =>
    show r (w343542 ω *ᵥ _) = F a * F a * r _ from ?_) ?_ ae (by rw [← map_mul, w674330]) key (fun v g => ?_) ?_ (fun x => ?_) ?_ fun v g d => ?_
  · rw [r1, ← map_mul, ← map_mul, ← w421463, mulVec_single_one, hr]
    ext; simp [F, w093127, w343542, Matrix.sum_apply]
  · have : Commute (w343542 ω) (ad D.L ℝ y) := LinearMap.congr_fun ((Pi.basisFun ℝ _).ext (f₁ := LinearMap.mulLeft ℝ (w343542 ω) ∘ₗ w447472 D.L ℝ)
      (f₂ := LinearMap.mulRight ℝ (w343542 ω) ∘ₗ w447472 D.L ℝ) fun k => show w343542 ω * ad D.L ℝ _ = ad D.L ℝ _ * w343542 ω by
        rw [show Pi.basisFun ℝ _ k = w729349 (Pi.single k 1) from funext fun i => by by_cases g : i = k <;> simp [w729349, g], w691207, ← w932100,
          ← w932100, w548892]) y
    exact (Commute.one_right _).add_right ((this.pow_right 2).smul_right 2)
  · refine eq_zero_of_mulVec_eq_zero (fun g => a0 ?_) g
    obtain ⟨u, u0, g⟩ := exists_vecMul_eq_zero_iff.2 (Rat.cast_eq_zero.1 (((Rat.castHom ℝ).map_det a).trans g))
    obtain ⟨i, d⟩ := Function.ne_iff.1 u0
    exact w397363 w905775 (Algebra.self_mem_adjoin_singleton ℚ a) (f := of fun _ => u) (fun z => d (congrFun₂ z i i))
      (Matrix.ext fun _ => congrFun g)
  · rw [transpose_mul, w759385]
    linear_combination (norm := noncomm_ring) w838305 - F ψ * w252284 * C' + F ψ * C * w023185
  · rw [mul_assoc, w330657, v594492 h, ← mul_assoc, w315274, neg_mul, mul_assoc]
  · rw [← mul_assoc, w262425, neg_mul, mul_assoc, w862646, mul_assoc]
  · have := t2 v g d
    rwa [← mulVec_mulVec, ← congrArg (j *ᵥ ·) g, mulVec_mulVec v j, ← w291764, ← mulVec_mulVec, g, mulVec_mulVec] at this

end w581521.LT.A.v288669
