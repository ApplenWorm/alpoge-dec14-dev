import P.M37478

set_option autoImplicit false
noncomputable section
namespace w581521.L
open Matrix Complex Finset
variable {n : ℕ} {L : w148367 n} {J₀ : Fin n → ℝ}

section
variable {R : Type} [CommRing R]

theorem w307637 {κ : Type} [Fintype κ] [DecidableEq κ] {A B : Matrix κ κ R} (h : ∀ u v, u ⬝ᵥ A *ᵥ v = u ⬝ᵥ B *ᵥ v) : A = B := by
  ext i j
  simpa using h (Pi.single i 1) (Pi.single j 1)

theorem w357368 {κ : Type} [Fintype κ] [DecidableEq κ] (M : Fin n → Matrix κ κ R)
    (h : ∀ i j, M i * M j - M j * M i = ∑ k, (L.c i k j : R) • M k) (x y : Fin n → R) :
    ∑ k, (ad L R x *ᵥ y) k • M k = (∑ i, x i • M i) * (∑ j, y j • M j) - (∑ j, y j • M j) * ∑ i, x i • M i := by
  have e : (∑ i, x i • M i) * (∑ j, y j • M j) - (∑ j, y j • M j) * ∑ i, x i • M i =
      ∑ i, ∑ j, (x i * y j) • (M i * M j - M j * M i) := by
    simp only [sum_mul_sum, smul_sub, sum_sub_distrib, smul_mul_smul_comm]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm (y j)]
  rw [e]
  simp only [h, smul_sum, smul_smul, mulVec, dotProduct, ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul,
    sum_mul, sum_smul]
  refine ((sum_comm.trans (sum_congr rfl fun _ _ => sum_comm)).trans sum_comm).trans ?_
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by rw [mul_right_comm]

variable (L R) in
def w447472 : (Fin n → R) →ₗ[R] Matrix (Fin n) (Fin n) R := Fintype.linearCombination R fun i => (L.c i).map (Int.cast : ℤ → R)
theorem w945512 (x : Fin n → R) : ad L R x = w447472 L R x := rfl

theorem w343292 (x y : Fin n → R) : ad L R (ad L R x *ᵥ y) = ad L R x * ad L R y - ad L R y * ad L R x :=
  w357368 _ (fun i j => by
    have := congrArg (Int.castRingHom R).mapMatrix (L.jac i j)
    rw [map_sub, map_mul, map_mul, map_sum] at this
    exact this.trans (sum_congr rfl fun k _ => (map_zsmul _ _ _).trans (Int.cast_smul_eq_zsmul R _ _).symm)) x y

theorem w605519 (x y : Fin n → R) : ad L R x *ᵥ y = -(ad L R y *ᵥ x) := funext fun k => by
  simp only [mulVec, dotProduct, ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, sum_mul, Pi.neg_apply,
    ← sum_neg_distrib]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [L.alt i j k]; push_cast; ring

theorem w891079 (x y : Fin n → R) : x ⬝ᵥ w825663 L R *ᵥ y = (ad L R x * ad L R y).trace := by
  have e : ∀ i j, w825663 L R i j = ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)).trace := fun i j => by
    simp [w825663, trace, mul_apply]
  rw [ad, ad, sum_mul_sum]
  simp only [smul_mul_smul_comm, trace_sum, trace_smul]
  simp only [mulVec, dotProduct, mul_sum, e, smul_eq_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem w804354 : (w825663 L R)ᵀ = w825663 L R := Matrix.ext fun i j => congrArg Int.cast (trace_mul_comm _ _)

theorem w650301 (x : Fin n → R) : (ad L R x)ᵀ * w825663 L R + w825663 L R * ad L R x = 0 := w307637 fun u v => by
  rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, w891079, w891079,
    w343292, w343292, zero_mulVec, dotProduct_zero, sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc, trace_mul_comm (ad L R x),
    mul_assoc, mul_assoc]
  ring

variable (R) in
abbrev w656176 (γ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) R := γ.1.map (Int.cast : ℤ → R)
theorem w283727 (γ δ : GL (Fin n) ℤ) : w656176 R (γ * δ) = w656176 R γ * w656176 R δ := Matrix.map_mul (f := Int.castRingHom R)
theorem w533388 : w656176 R (1 : GL (Fin n) ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem w619373 (γ : GL (Fin n) ℤ) : w656176 R γ * w656176 R γ⁻¹ = 1 ∧ w656176 R γ⁻¹ * w656176 R γ = 1 :=
  ⟨by rw [← w283727, mul_inv_cancel, w533388], by rw [← w283727, inv_mul_cancel, w533388]⟩

theorem w787498 {γ : GL (Fin n) ℤ} (h : w323984 L J₀ γ) (x : Fin n → R) :
    w656176 R γ * ad L R x = ad L R (w656176 R γ *ᵥ x) * w656176 R γ := by
  have mp : ∀ y : Fin n → ℤ, (ad L ℤ y).map (Int.cast : ℤ → R) = ad L R fun i => y i := fun y => by
    ext p q
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_id]
  have e : ∀ i, w656176 R γ * w447472 L R (Pi.single i 1) = w447472 L R (w656176 R γ *ᵥ Pi.single i 1) * w656176 R γ := fun i => by
    have := congrArg (Int.castRingHom R).mapMatrix (h.1 (Pi.single i 1))
    rw [map_mul, map_mul] at this
    refine (congrArg _ ((congrArg _ (funext fun k => ?_)).trans (mp _).symm)).trans
      (this.trans (congrArg (· * w656176 R γ) ((mp _).trans (congrArg _ (funext fun k => ?_)))))
    · simp [Pi.single_apply]
    · simp
  rw [w945512, w945512, pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]

theorem w490301 {γ : GL (Fin n) ℤ} (h : w323984 L J₀ γ) (x : Fin n → R) :
    ad L R (w656176 R γ *ᵥ x) = w656176 R γ * ad L R x * w656176 R γ⁻¹ := by rw [w787498 h, mul_assoc, (w619373 γ).1, mul_one]

theorem w924887 {γ : GL (Fin n) ℤ} (h : w323984 L J₀ γ) : (w656176 R γ)ᵀ * w825663 L R * w656176 R γ = w825663 L R := w307637 fun u v => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, w891079, w891079, w490301 h u, mul_assoc,
    w490301 h v, ← mul_assoc (w656176 R γ⁻¹), ← mul_assoc (w656176 R γ⁻¹), (w619373 γ).2, one_mul, ← mul_assoc, trace_mul_comm,
    ← mul_assoc, ← mul_assoc, (w619373 γ).2, one_mul]
end

variable {R : Type} [Field R] [CharZero R]

theorem w084195 (h : J₀ ∈ w715738 L) : (w825663 L R).det ≠ 0 := by
  have e : ∀ (S : Type) [CommRing S], (w825663 L S).det = ((w825663 L ℤ).det : ℤ) := fun S _ => (Int.cast_det (w825663 L ℤ)).symm
  have := h.2.det_pos.ne'
  rw [det_neg, det_mul, e] at this
  rw [e]
  exact Int.cast_ne_zero.2 (Int.cast_ne_zero.1 (left_ne_zero_of_mul (right_ne_zero_of_mul this)))

theorem w128633 (h : J₀ ∈ w715738 L) {x : Fin n → R} (e : ad L R x = 0) : x = 0 :=
  eq_zero_of_mulVec_eq_zero (w084195 h) (funext fun i => by
    have := w891079 (L := L) (Pi.single i 1) x
    rwa [e, mul_zero, trace_zero, single_dotProduct, one_mul] at this)

theorem w304938 (h : J₀ ∈ w715738 L) : Function.Injective (ad L R) := (injective_iff_map_eq_zero (w447472 L R)).2 fun _ => w128633 h
theorem w492796 (h : J₀ ∈ w715738 L) {δ : Matrix (Fin n) (Fin n) R} (d : ∀ x, ad L R (δ *ᵥ x) = δ * ad L R x - ad L R x * δ) :
    ∃ y, δ = ad L R y := by
  have u := (w084195 (R := R) h).isUnit
  let φ : (Fin n → R) →ₗ[R] R := traceLinearMap _ R R ∘ₗ LinearMap.mulRight R δ ∘ₗ w447472 L R
  obtain ⟨y, e⟩ : ∃ y, ∀ x, x ⬝ᵥ w825663 L R *ᵥ y = (ad L R x * δ).trace := ⟨(w825663 L R)⁻¹ *ᵥ fun i => φ (Pi.single i 1), fun x => by
    rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
    exact ((congrArg φ (pi_eq_sum_univ' x)).trans (by simp only [map_sum, map_smul]; rfl)).symm⟩
  refine ⟨y, ((isUnit_iff_isUnit_det _).2 u).mul_left_cancel (w307637 fun a b => ?_)⟩
  have := e (ad L R b *ᵥ a)
  rw [w891079, w343292] at this
  rw [← mulVec_mulVec, ← mulVec_mulVec, w891079, w891079, d, w343292]
  simp only [mul_sub, sub_mul, trace_sub, ← mul_assoc, trace_mul_cycle (ad L R a) _ (ad L R b)] at this ⊢
  exact this.symm

section
variable {R : Type} [CommRing R]
theorem w512220 (x y : Fin n → R) : ad L R (x + y) = ad L R x + ad L R y := (w447472 L R).map_add x y
theorem w550753 (x y : Fin n → R) : ad L R (x - y) = ad L R x - ad L R y := (w447472 L R).map_sub x y
theorem w846479 (x : Fin n → R) : ad L R (-x) = -ad L R x := (w447472 L R).map_neg x
theorem w758509 (c : R) (x : Fin n → R) : ad L R (c • x) = c • ad L R x := (w447472 L R).map_smul c x
theorem w611040 : ad L R 0 = 0 := (w447472 L R).map_zero
theorem w963047 {ι : Type} (s : Finset ι) (x : ι → Fin n → R) : ad L R (∑ i ∈ s, x i) = ∑ i ∈ s, ad L R (x i) := map_sum (w447472 L R) x s
theorem v511422 (x y z : Fin n → R) :
    ad L R x *ᵥ ad L R y *ᵥ z = ad L R (ad L R x *ᵥ y) *ᵥ z + ad L R y *ᵥ ad L R x *ᵥ z := by
  rw [w343292, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_add_cancel]
theorem w198395 (x y : Fin n → R) : x ⬝ᵥ w825663 L R *ᵥ y = y ⬝ᵥ w825663 L R *ᵥ x := by rw [w891079, w891079, trace_mul_comm]
theorem w003932 (x : Fin n → R) : (ad L R x)ᵀ * w825663 L R = -(w825663 L R * ad L R x) := eq_neg_of_add_eq_zero_left (w650301 x)
theorem w519622 (x u v : Fin n → R) : (ad L R x *ᵥ u) ⬝ᵥ w825663 L R *ᵥ v = -(u ⬝ᵥ w825663 L R *ᵥ ad L R x *ᵥ v) := by
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, w003932, neg_mulVec, dotProduct_neg, mulVec_mulVec]
variable (L) in
def w954675 (g : Matrix (Fin n) (Fin n) R) : Prop := ∀ x, g * ad L R x = ad L R (g *ᵥ x) * g
variable {g g' : Matrix (Fin n) (Fin n) R}
theorem w954675.w059037 (h : w954675 L g) (x y : Fin n → R) : g *ᵥ ad L R x *ᵥ y = ad L R (g *ᵥ x) *ᵥ g *ᵥ y := by
  rw [mulVec_mulVec, h, mulVec_mulVec]
theorem w954675.mul (h : w954675 L g) (h' : w954675 L g') : w954675 L (g * g') := fun x => by
  rw [mul_assoc, h', ← mul_assoc, h, mulVec_mulVec, mul_assoc]
theorem w954675.w819044 (h : w954675 L g) (e : g * g' = 1) (x : Fin n → R) : ad L R (g *ᵥ x) = g * ad L R x * g' := by
  rw [h, mul_assoc, e, mul_one]
theorem w954675.v308409 (h : w954675 L g) (e : g * g' = 1) : w954675 L g' := fun x => by
  have := h.w819044 e (g' *ᵥ x)
  rw [mulVec_mulVec, e, one_mulVec] at this
  rw [this, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e, one_mul]
theorem w954675.w825663 (h : w954675 L g) (e : g * g' = 1) : gᵀ * w825663 L R * g = w825663 L R := w307637 fun u v => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, w891079, w891079, h.w819044 e v, ← mul_assoc,
    ← mul_assoc, ← h, trace_mul_comm, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e, one_mul]
end
theorem w567354 (x : Fin n → R) : ad L R x *ᵥ x = 0 := by
  have := w605519 (L := L) x x
  rw [eq_neg_iff_add_eq_zero, ← two_smul R] at this
  exact (smul_eq_zero.1 this).resolve_left two_ne_zero
theorem w115076 {y : Fin n → R} (h : ad L R y ^ 3 = -ad L R y) (x : Fin n → R) :
    ad L R y ^ 2 * ad L R x * ad L R y = ad L R y * ad L R x * ad L R y ^ 2 := by
  have a := congrArg (fun M => ad L R (M *ᵥ x)) h
  simp only [pow_three, ← mulVec_mulVec, neg_mulVec, w846479, w343292] at a
  refine smul_right_injective _ (three_ne_zero : (3 : R) ≠ 0) ?_
  simp only [show (3 : R) = 1 + 1 + 1 by norm_num, add_smul, one_smul]
  linear_combination (norm := noncomm_ring) h * ad L R x - ad L R x * h - a
theorem w842954 {y : Fin n → R} (h : ad L R y ^ 3 = -ad L R y) (x : Fin n → R) :
    ad L R y ^ 2 * ad L R x * ad L R y ^ 2 = -(ad L R y * ad L R x * ad L R y) := by
  linear_combination (norm := noncomm_ring) h * ad L R x * ad L R y - ad L R y * w115076 h x
variable (L) in
def w178655 (y : Fin n → R) : Matrix (Fin n) (Fin n) R := 1 + (2 : R) • ad L R y ^ 2
section
variable {y : Fin n → R} (h : ad L R y ^ 3 = -ad L R y)
theorem w805931 : w178655 L y *ᵥ y = y := by
  rw [w178655, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, w567354, mulVec_zero, smul_zero, add_zero, one_mulVec]
theorem w954675.w178655 {g g' : Matrix (Fin n) (Fin n) R} (a : w954675 L g) (e : g * g' = 1) : w178655 L (g *ᵥ y) = g * w178655 L y * g' := by
  have := mul_eq_one_comm.1 e
  simp only [w581521.L.w178655, a.w819044 e, two_smul]
  linear_combination (norm := noncomm_ring) 2 * (g * ad L R y * this * ad L R y * g') - e
include h
theorem w310680 : w178655 L y * w178655 L y = 1 := by
  simp only [w178655, two_smul]
  linear_combination (norm := noncomm_ring) 4 * (ad L R y * h)
theorem w606677 : w178655 L y * ad L R y = -ad L R y := by
  simp only [w178655, two_smul]
  linear_combination (norm := noncomm_ring) 2 * h
theorem w950197 : ad L R y * w178655 L y = -ad L R y := by
  simp only [w178655, two_smul]
  linear_combination (norm := noncomm_ring) 2 * h
theorem w582246 : w954675 L (w178655 L y) := fun x => by
  have : ad L R (w178655 L y *ᵥ x) = w178655 L y * ad L R x * w178655 L y := by
    simp only [w178655, add_mulVec, one_mulVec, two_smul, pow_two, ← mulVec_mulVec, w512220, w343292]
    linear_combination (norm := noncomm_ring) -4 * w842954 h x
  rw [this, mul_assoc, w310680 h, mul_one]
end
theorem w108612 (x : Fin n → ℝ) : ad L ℂ (v337716 x) = (ad L ℝ x).map ofReal := by
  ext p q; simp [ad, v337716, Matrix.sum_apply]
theorem w801708 {m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) : v337716 (A *ᵥ x) = A.map ofReal *ᵥ v337716 x := by
  ext i; simp [v337716, mulVec, dotProduct]
theorem w325980 : w825663 L ℂ = (w825663 L ℝ).map ofReal := by ext i j; simp [w825663]
theorem w178239 {y : Fin n → ℝ} (h : y ∈ w715738 L) : ad L ℂ (v337716 y) ^ 3 = -ad L ℂ (v337716 y) := by
  have := congrArg ofRealHom.mapMatrix h.1
  rw [map_pow, map_neg] at this
  rw [w108612]; exact this
theorem w954675.w715738 {g g' : Matrix (Fin n) (Fin n) ℝ} (a : w954675 L g) (e : g * g' = 1) {y : Fin n → ℝ} (h : y ∈ w715738 L) : g *ᵥ y ∈ w715738 L := by
  have e' := mul_eq_one_comm.1 e
  refine ⟨?_, ?_⟩
  · rw [a.w819044 e]
    linear_combination (norm := noncomm_ring) g * h.1 * g' + g * ad L ℝ y * e' * ad L ℝ y * g' * g * ad L ℝ y * g' +
      g * ad L ℝ y * ad L ℝ y * e' * ad L ℝ y * g'
  · have := h.2.conjTranspose_mul_mul_same (B := g') (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ e'))
    change (g'ᵀ * -(w581521.w825663 L ℝ * w581521.L.w178655 L y) * g').PosDef at this
    change (-(w581521.w825663 L ℝ * w581521.L.w178655 L (g *ᵥ y))).PosDef
    convert this using 1
    rw [a.w178655 e]
    linear_combination (norm := noncomm_ring) (a.v308409 e).w825663 e' * g * w581521.L.w178655 L y * g' - g'ᵀ * w581521.w825663 L ℝ * e' * w581521.L.w178655 L y * g'

end w581521.L
