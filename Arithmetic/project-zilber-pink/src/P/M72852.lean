import P.M89331
import P.M45529
import P.M78420

set_option autoImplicit false
noncomputable section
namespace w399838.w463310.w999878
open Matrix Complex w581521 w581521.v783488.w851393 w581521.v783488.w505966 v999912
open scoped ComplexOrder MatrixOrder
variable {D : w063846} {y y₁ : w295602 D.n ℝ} {u v : w295602 D.n ℂ} {s t : ℂ}

theorem w451517 (u v : w295602 D.n ℂ) : v027078 D u v = u ⬝ᵥ w825663 D.L ℂ *ᵥ v := toBilin'_apply' _ _ _
theorem w076561 (u v : w295602 D.n ℂ) : v027078 D u v = v027078 D v u := by rw [w451517, w451517, L.w198395]
theorem w450000 (h : ∀ u, v027078 D u v = 0) : v = 0 := eq_zero_of_mulVec_eq_zero (L.w084195 D.mem) (funext fun i => by
  simpa [w451517] using h (Pi.single i 1))
theorem w537118 (a x : w295602 D.n ℂ) : star (ad D.L ℂ a *ᵥ x) = ad D.L ℂ (star a) *ᵥ star x := funext fun i => by
  simp [ad, mulVec, dotProduct, Matrix.sum_apply]
theorem v081207 (y : w295602 D.n ℝ) : star (v337716 y) = v337716 y := funext fun _ => conj_ofReal _
theorem v940888 (u v : w295602 D.n ℂ) : (v027078 D (star u) (star v)).re = (v027078 D u v).re := by
  rw [← conj_re (v027078 D u v)]; simp [w451517, w825663, mulVec, dotProduct]
theorem w302158 (h : D.w046811 y *ᵥ u = s • u) : D.w046811 y *ᵥ star u = star s • star u := by
  rw [← star_smul, ← h, w063846.w046811, w537118, v081207]
theorem w775305 (h : D.w046811 y *ᵥ u = s • u) (k : D.w046811 y *ᵥ v = t • v) (n : s + t ≠ 0) : v027078 D u v = 0 := by
  have := w494863 (D := D) (v337716 y) u v
  rw [show ad D.L ℂ _ *ᵥ u = _ from h, show ad D.L ℂ _ *ᵥ v = _ from k, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at this
  exact (mul_eq_zero.1 (by linear_combination this)).resolve_left n
theorem w871141 (y : w295602 D.n ℝ) : (D.w569409 y).map ofReal = -(w825663 D.L ℂ * (1 + (D.w046811 y * D.w046811 y + D.w046811 y * D.w046811 y))) := by
  rw [w063846.w569409, two_smul, L.w325980, w063846.w046811, w307075, sq]
  show ofRealHom.mapMatrix _ = _
  simp only [map_neg, map_mul, map_add, map_one]
  rfl
theorem w353001 (y : w295602 D.n ℝ) (u v : w295602 D.n ℂ) : u ⬝ᵥ (D.w569409 y).map ofReal *ᵥ v =
    -v027078 D u (v + (D.w046811 y *ᵥ D.w046811 y *ᵥ v + D.w046811 y *ᵥ D.w046811 y *ᵥ v)) := by
  simp only [w871141, w451517, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, add_mulVec, one_mulVec]
theorem v585129 (h : y ∈ D.X) (e : D.w046811 y *ᵥ v = s • v) (i : s * s = -1) : v565840 D y v = (v027078 D (star v) v).re ∧ 0 ≤ (v027078 D (star v) v).re := by
  have a : v565840 D y v = (v027078 D (star v) v).re := by
    rw [v565840, w353001, e, mulVec_smul, e, smul_smul, i]; simp
  exact ⟨a, a ▸ (le_def.1 ((L.w444814 (w959996 h).2).posSemidef.dotProduct_mulVec_nonneg v)).1⟩
variable (hc : Lie.w725101) (ce : Lie.w264051)
include hc ce
theorem v761929 (h₁ : y₁ ∈ D.X) (h : y ∈ D.X) (e : D.w046811 y₁ *ᵥ v = I • v) :
    D.w046811 y *ᵥ D.e2 (D.co y₁ y) *ᵥ v = I • D.e2 (D.co y₁ y) *ᵥ v := by
  obtain ⟨r1, r⟩ := rel hc ce h₁ h
  have s := shift r1
  have z : ad D.L ℂ _ *ᵥ ad D.L ℂ _ *ᵥ ad D.L ℂ _ *ᵥ v = 0 :=
    w850106 (E := (D.w046811 y₁).mulVecLin) (W := (ad D.L ℂ (D.co y₁ y)).mulVecLin) w096610 (w778835 (w959996 h₁)) s v
  have e : ad D.L ℂ (v337716 y₁) *ᵥ v = I • v := e
  refine w456038 (E := (D.w046811 y).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) I_mul_I (w778835 (w959996 h)) (shift r) ?_
  rw [mulVecLin_apply, mulVecLin_apply, L.w550753, L.w512220, L.w758509, sub_mulVec, add_mulVec, smul_mulVec]
  refine congrArg (HSub.hSub (D.w046811 y *ᵥ _)) ?_
  simp only [w063846.e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_add, mulVec_smul, s, e, z]
  module
theorem w448986 (h : y ∈ D.X) (h₁ : y₁ ∈ D.X) (e : w295602 D.n ℂ) : v565840 D y₁ (D.pm y₁ *ᵥ D.e2 (-D.co y₁ y) *ᵥ e) ≤ v565840 D y (D.pm y *ᵥ e) := by
  obtain ⟨β, hβ, -, x⟩ := v477196 hc ce h₁ h
  have r := (rel hc ce h₁ h).1
  have w247127 := w736555 (w959996 h₁) (D.e2 (-D.co y₁ y) *ᵥ e)
  have w747348 := w302158 w247127
  have u1 := w736555 (w959996 h) e
  have w237090 : star (-I) = I := by simp
  have w493946 : star I = -I := by simp
  rw [w237090] at w747348
  have w971503 := v761929 hc ce h₁ h w747348
  have n : v027078 D (D.e2 (D.co y₁ y) *ᵥ star (D.pm y₁ *ᵥ D.e2 (-D.co y₁ y) *ᵥ e)) (D.pm y *ᵥ e) =
      v027078 D (star (D.pm y₁ *ᵥ D.e2 (-D.co y₁ y) *ᵥ e)) (D.pm y₁ *ᵥ D.e2 (-D.co y₁ y) *ᵥ e) := by
    rw [w201046 y, w617225 w971503, w201046 y₁, w617225 w747348]
    generalize star (D.pm y₁ *ᵥ _) = b
    simp only [w063846.e2, L.w846479, pow_two, add_mulVec, one_mulVec, smul_mulVec, neg_mul_neg, neg_mulVec, ← mulVec_mulVec, map_add, map_smul,
      map_neg, w494863, neg_neg, LinearMap.add_apply, LinearMap.smul_apply]
  have a : ad D.L ℂ (v337716 β) = (2 : ℂ)⁻¹ • (ad D.L ℂ (D.co y₁ y) + ad D.L ℂ (star (D.co y₁ y))) := by
    rw [← L.w512220, ← L.w758509, x, Lie.w596062, star_add, star_smul, v081207, v081207, w493946]
    exact congrArg _ (by module)
  rw [(v585129 h₁ w247127 w096610).1, (v585129 h u1 w096610).1]
  generalize D.pm y₁ *ᵥ _ = w, D.pm y *ᵥ e = u at *
  generalize D.co y₁ y = ξ at *
  obtain ⟨k, hk⟩ : ∃ k, ad D.L ℂ ξ *ᵥ star w = k := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, (2 : ℂ)⁻¹ • ad D.L ℂ ξ *ᵥ k = c := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, (2 : ℂ)⁻¹ • ad D.L ℂ (star ξ) *ᵥ k = d := ⟨_, rfl⟩
  have w456038 : D.w046811 y₁ *ᵥ k = (0 : ℂ) • k := by
    rw [← hk, w063846.w046811, shift r, show ad D.L ℂ _ *ᵥ star w = _ from w747348, mulVec_smul]; module
  have c1 : D.w046811 y₁ *ᵥ c = -I • c := by
    rw [← hc, mulVec_smul, w063846.w046811, shift r, show ad D.L ℂ _ *ᵥ k = _ from w456038, mulVec_smul]; module
  have d1 : D.w046811 y₁ *ᵥ d = I • d := by
    rw [← hd, mulVec_smul, w063846.w046811, shift (w302158 r), show ad D.L ℂ _ *ᵥ k = _ from w456038, mulVec_smul, w237090]; module
  have B : D.e2 ξ *ᵥ star w = star w + k + c := by
    rw [w063846.e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, hk, hc]
  have w075445 : ad D.L ℂ (v337716 β) *ᵥ k = c + d := by rw [a, smul_mulVec, add_mulVec, smul_add, hc, hd]
  have p1 := (le_def.1 ((L.w444814 hβ.2).posSemidef.dotProduct_mulVec_nonneg k)).1
  have w475049 : ∀ z, v027078 D (star k) (D.w046811 y₁ *ᵥ z) = 0 := fun z => by
    rw [w063846.w046811, w494863, show ad D.L ℂ _ *ᵥ star k = _ from w302158 w456038]; simp
  rw [show (Lie.w814766 D.L y₁ * (1 - ad D.L ℝ β ^ 2) : w427199 D.n ℝ).map ofReal = (D.w569409 y₁).map ofReal * (1 - ad D.L ℂ (v337716 β) * ad D.L ℂ (v337716 β)) by
    rw [w307075, sq]
    show ofRealHom.mapMatrix _ = _
    simp only [map_sub, map_mul, map_one]
    rfl, ← mulVec_mulVec, w353001, map_add, map_add, w475049, sub_mulVec, one_mulVec, ← mulVec_mulVec, map_sub, w494863, w075445, ← v081207 β, ← w537118, w075445] at p1
  have w643057 := w302158 w971503
  rw [w493946] at w643057
  have p2 := (v585129 h (v := u - star (D.e2 ξ *ᵥ star w)) (by rw [mulVec_sub, u1, w643057, smul_sub]) w096610).2
  have w042049 := (v585129 h₁ d1 I_mul_I).2
  have q := v940888 u (D.e2 ξ *ᵥ star w)
  rw [w076561 u, n] at q
  rw [star_sub, star_star, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, n, sub_re, sub_re, sub_re, q,
    w076561 (D.e2 ξ *ᵥ star w), B] at p2
  have w674330 : I + I ≠ 0 := by simp [← two_mul]
  have w399631 : -I + -I ≠ 0 := by simp [← two_mul]
  simp only [star_add, star_star, map_add, LinearMap.add_apply, w076561 w (star w), w775305 w247127 w456038 (by simp), w775305 w247127 c1 w399631, w775305 (w302158 w456038) w747348 (by simp),
    w775305 (w302158 w456038) c1 (by simp), w775305 (w302158 c1) w747348 (w237090.symm ▸ w674330), w775305 (w302158 c1) w456038 (by simp), w775305 (w302158 c1) d1 (w237090.symm ▸ w674330),
    w775305 (w302158 d1) c1 (w493946.symm ▸ w399631), add_re, sub_re, neg_re, zero_re] at p1 p2
  linarith
theorem w902978 : w925875 := fun D y h y₁ h₁ e => by
  have := v585129 h (w736555 (w959996 h) e) w096610
  linarith [w448986 hc ce h h₁ e, this.1, this.2]

omit hc ce in
theorem w317680 {n : ℕ} {Q W Z : w427199 n ℂ} (q : Q.PosDef) (e : Zᴴ * Q * Z = Q * W) (t : W.trace = 0) : Z = 0 := by
  obtain ⟨B, b, rfl⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 q.isStrictlyPositive
  obtain ⟨B', w747348⟩ := b.exists_right_inv
  have w583709 := mul_eq_one_comm.1 w747348
  have w462446 : B'ᴴ * Bᴴ = 1 := by rw [← conjTranspose_mul, w747348, conjTranspose_one]
  rw [star_eq_conjTranspose] at e
  have : B * Z * B' = 0 := trace_conjTranspose_mul_self_eq_zero_iff.1 (by
    rw [conjTranspose_mul, conjTranspose_mul, show B'ᴴ * (Zᴴ * Bᴴ) * (B * Z * B') = B * W * B' by
      linear_combination (norm := noncomm_ring) B'ᴴ * e * B' + w462446 * B * W * B', trace_mul_comm, ← mul_assoc, w583709, one_mul, t])
  linear_combination (norm := noncomm_ring) B' * this * B - w583709 * Z * B' * B - Z * w583709
theorem mid (f670928 : w240050.w612598) (w720830 : w240050.w348088) : w670544 := fun D => by
  obtain ⟨E, i, -⟩ := f670928 D
  obtain ⟨e1, e2, -⟩ := w720830 D E i
  have w694113 : ∀ A : w427199 D.n ℂ, (∀ y ∈ D.X, A *ᵥ v337716 y = 0) → A * E.map ofReal = 0 := fun A h => Matrix.ext_of_mulVec_single fun j => by
    rw [← mulVec_mulVec, zero_mulVec, show (Pi.single j 1 : w295602 D.n ℂ) = v337716 (Pi.single j 1) from funext fun k => by
      simp [v337716, Pi.single_apply, apply_ite ofReal], ← L.w801708]
    exact (Submodule.span_le (p := LinearMap.ker ((A.mulVecLin.restrictScalars ℝ).comp (w228811 _)))).2 h (i.2 _).1
  have w033666 : (E.map ofReal)ᴴ = (E.map ofReal)ᵀ := Matrix.ext fun _ _ => conj_ofReal _
  have w221971 : E.map ofReal * E.map ofReal = E.map ofReal := (map_mul ofRealHom.mapMatrix E E).symm.trans (congrArg _ e1)
  have w683407 : E.map ofReal * D.w046811 D.y₀ = D.w046811 D.y₀ := (e2 _).1.trans (by rw [← L.w801708, i.1 _ w347119]; rfl)
  generalize E.map ofReal = E at *
  have cm : ∀ x, E * ad D.L ℂ x = ad D.L ℂ x * E := fun x => (e2 x).1.trans (e2 x).2.symm
  have w175595 : E * D.w046811 D.y₀ = D.w046811 D.y₀ * E := cm _
  refine ⟨1 - E, _, by linear_combination (norm := noncomm_ring) w221971, fun x => by rw [sub_mul, mul_sub, cm, one_mul, mul_one],
    by rw [sub_mul, w683407, one_mul, sub_self], nonsing_inv_mul _ (Ne.isUnit fun d => ?_)⟩
  obtain ⟨x, x0, z⟩ := exists_mulVec_eq_zero_iff.2 d
  have pp : ∀ v, D.pm D.y₀ *ᵥ v + D.v132842 D.y₀ *ᵥ v = -(D.w046811 D.y₀ *ᵥ D.w046811 D.y₀ *ᵥ v) := fun v => by rw [w243478, w843047]; module
  have t : ∀ u, (D.pm D.y₀ * ad D.L ℂ u * D.pm D.y₀ * ad D.L ℂ x).trace + v027078 D u ((1 - E) *ᵥ x) +
      2⁻¹ * v027078 D u (D.w046811 D.y₀ *ᵥ D.w046811 D.y₀ *ᵥ x) = 0 := fun u => by
    have := congrArg (v027078 D u) z
    rw [sub_mulVec, add_mulVec, smul_mulVec, add_mulVec, pp, map_sub, map_add, map_smul, map_neg, map_zero, w451517, mulVec_mulVec,
      mul_nonsing_inv_cancel_left _ _ (L.w084195 D.mem).isUnit] at this
    rw [← this, smul_neg, sub_neg_eq_add]
    congr 2
    simp only [ad, Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, dotProduct, mulVec, of_apply,
      Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, trace_sum, trace_smul, smul_eq_mul]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  have cp : ∀ A, D.w046811 D.y₀ * A = A * D.w046811 D.y₀ → D.pm D.y₀ * A = A * D.pm D.y₀ := fun A (h : Commute _ _) =>
    (((h.smul_left I).sub_left (h.pow_left 2)).smul_left _ : Commute _ _)
  have jp : D.w046811 D.y₀ * D.pm D.y₀ = -I • D.pm D.y₀ := L.w307637 fun u v => by rw [← mulVec_mulVec, w736555 D.mem, smul_mulVec]
  have pj := (cp _ rfl).trans jp
  have w271445 : D.w046811 D.y₀ *ᵥ x = 0 := w450000 fun u => by
    have := t (ad D.L ℂ (v337716 D.y₀) *ᵥ u)
    rw [L.w343292, ← w063846.w046811, mul_sub, sub_mul, ← mul_assoc, pj, mul_assoc _ (_ * _), mul_assoc _ (D.w046811 _), jp, mul_smul_comm, mul_smul_comm,
      smul_mul_assoc, smul_mul_assoc, mul_assoc (D.pm _), sub_self, zero_mul, trace_zero, w063846.w046811, w076561 (_ *ᵥ u), w076561 (_ *ᵥ u), w494863, w494863,
      w778835 D.mem, mulVec_mulVec, ← w063846.w046811, mul_sub, ← w175595, w683407, w076561 (-_)] at this
    simpa using this
  have w032096 : ∀ x, D.w046811 D.y₀ *ᵥ x = 0 → D.w046811 D.y₀ * ad D.L ℂ x = ad D.L ℂ x * D.w046811 D.y₀ := fun x h =>
    sub_eq_zero.1 ((L.w343292 _ x).symm.trans ((congrArg _ h).trans L.w611040))
  have a1 := w032096 x w271445
  have a2 := w032096 (star x) (by rw [w063846.w046811, ← v081207, ← w537118, ← w063846.w046811, w271445, star_zero])
  have h0 : ∀ a, (ad D.L ℂ a)ᴴ * w825663 D.L ℂ = -(w825663 D.L ℂ * ad D.L ℂ (star a)) := fun a =>
    (congrArg (· * _) (by ext p q; simp [ad, Matrix.sum_apply])).trans (L.w003932 _)
  have h1 : (D.w046811 D.y₀)ᴴ * w825663 D.L ℂ = -(w825663 D.L ℂ * D.w046811 D.y₀) := by rw [w063846.w046811, h0, v081207]
  have h2 : (D.pm D.y₀ + (1 - E))ᴴ * w825663 D.L ℂ = w825663 D.L ℂ * (D.pm D.y₀ + (1 - E)) := by
    have : Eᵀ * w825663 D.L ℂ = w825663 D.L ℂ * E := L.w307637 fun u v => by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec, L.w891079, L.w891079, ← (e2 u).2, ← (e2 v).1, mul_assoc]
    simp only [w063846.pm, sq, conjTranspose_add, conjTranspose_sub, conjTranspose_smul, conjTranspose_mul, conjTranspose_one, w033666, add_mul, sub_mul,
      mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc, h1, this, mul_neg, ← mul_assoc _ (w825663 D.L ℂ), neg_mul, neg_neg]
    simp
  have f670928 : E * D.pm D.y₀ = D.pm D.y₀ := by simp only [w063846.pm, sq, mul_smul_comm, mul_sub, ← mul_assoc, w683407]
  have w855738 := (cp E w175595.symm).trans f670928
  have id := L.w628068 (D := D) D.mem
  have tr := t (star x)
  rw [w271445, mulVec_zero, map_zero, mul_zero, add_zero, w451517, L.w891079, sub_mulVec, one_mulVec, L.w550753, ← (e2 x).2, ← trace_add] at tr
  have p1 := cp _ a1
  have p2 := cp _ a2
  have h3 := h0 x
  have w087246 := cm x
  have w105579 := cm (star x)
  have z0 : ad D.L ℂ x * (D.pm D.y₀ + (1 - E)) = 0 := by
    refine w317680 (L.w444814 (M := D.w569409 D.y₀) D.mem.2) ?_ ((trace_neg _).trans (neg_eq_zero.2 tr))
    have w692714 := cp _ rfl
    rw [w871141, conjTranspose_mul]
    generalize ad D.L ℂ x = A, ad D.L ℂ (star x) = A', D.w046811 D.y₀ = J, D.pm D.y₀ = P, w825663 D.L ℂ = K at *
    have c1 : Commute (P + (1 - E)) (A' * (1 + (J * J + J * J)) * A) := by
      have : ∀ X, P * X = X * P → E * X = X * E → Commute (P + (1 - E)) X := fun X (a : Commute _ _) (b : Commute _ _) =>
        a.add_left ((Commute.one_left X).sub_left b)
      have j := (this J w692714 w175595).mul_right (this J w692714 w175595)
      exact ((this _ p2 w105579).mul_right ((Commute.one_right _).add_right (j.add_right j))).mul_right (this _ p1 w087246)
    have c2 : Commute A' (1 + (J * J + J * J)) :=
      have j := (Commute.symm a2).mul_right (Commute.symm a2)
      (Commute.one_right _).add_right (j.add_right j)
    have w915672 : (P + (1 - E)) * (P + (1 - E)) = P + (1 - E) := by linear_combination (norm := noncomm_ring) id + w221971 - f670928 - w855738
    have w905775 : P * A' * P * A + A' * (A - A * E) = A' * A * (P + (1 - E)) := by
      linear_combination (norm := noncomm_ring) p2 * P * A + A' * id * A + A' * p1
    rw [w905775]
    generalize P + (1 - E) = N, 1 + (J * J + J * J) = T at *
    linear_combination (norm := noncomm_ring) -(Nᴴ * h3 * T * A * N) + h2 * A' * T * A * N + K * c1.eq * N + K * A' * T * A * w915672 +
      K * c2.eq * A * N
  have w617143 : ad D.L ℂ x * D.pm D.y₀ = 0 := by
    linear_combination (norm := noncomm_ring) z0 * D.pm D.y₀ - ad D.L ℂ x * id + ad D.L ℂ x * f670928
  have w020316 : ∀ v, ad D.L ℂ x *ᵥ D.v132842 D.y₀ *ᵥ v = 0 := fun v => w450000 fun u => by
    rw [w494863, w076561, ← w201046, mulVec_mulVec, p1, w617143, zero_mulVec, map_zero, neg_zero]
  refine x0 (L.w128633 D.mem ?_)
  have w209388 := w694113 (ad D.L ℂ x) fun y h => by
    obtain ⟨β, b, rfl, -⟩ := v477196 hc ce w347119 h
    have k : ad D.L ℂ x *ᵥ v337716 β = 0 := by
      have := congrArg (ad D.L ℂ x *ᵥ ·) (pp (v337716 β))
      simp only [mulVec_add, w020316, mulVec_mulVec _ _ (D.pm _), w617143, zero_mulVec, add_zero, w063846.w046811, w362187, w189615.1 b.1] at this
      rwa [w902882, map_neg, neg_neg, eq_comm] at this
    have c : ad D.L ℂ x * ad D.L ℂ (v337716 β) = ad D.L ℂ (v337716 β) * ad D.L ℂ x :=
      sub_eq_zero.1 ((L.w343292 x _).symm.trans ((congrArg _ k).trans L.w611040))
    have n := congrArg ofRealHom.mapMatrix (nonsing_inv_mul _ (v791575 b).isUnit)
    rw [Lie.w389865, L.w801708, mulVec_mulVec]
    show (_ * ofRealHom.mapMatrix _) *ᵥ _ = _
    simp only [map_mul, map_sub, map_add, map_one, ← w307075] at n ⊢
    have n' := mul_eq_one_comm.1 n
    generalize ofRealHom.mapMatrix (1 - ad D.L ℝ β)⁻¹ = N at *
    rw [show ad D.L ℂ x * (N * (1 + ad D.L ℂ (v337716 β))) = N * (1 + ad D.L ℂ (v337716 β)) * ad D.L ℂ x by
      linear_combination (norm := noncomm_ring) -(n * ad D.L ℂ x * N * (1 + ad D.L ℂ (v337716 β))) + N * c * N * (1 + ad D.L ℂ (v337716 β)) +
        N * ad D.L ℂ x * n' * (1 + ad D.L ℂ (v337716 β)) + N * c, ← mulVec_mulVec, L.w605519, show ad D.L ℂ _ *ᵥ x = _ from w271445, neg_zero, mulVec_zero]
  linear_combination (norm := noncomm_ring) z0 - w617143 + w209388

end w399838.w463310.w999878
