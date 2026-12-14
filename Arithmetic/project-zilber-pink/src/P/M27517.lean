import P.M38515
import P.M02029

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w175273.S
open Matrix w581521 w581521.L
variable {n : ℕ} {D : w194980 n} {L : w148367 n} {R R' : Type} [Field R] [CharZero R] [Field R'] [CharZero R'] {a b c : Type}

def w246276 (R : Type) [Field R] (A : Matrix a b ℚ) : Matrix a b R := A.map (Rat.cast : ℚ → R)
theorem w675402 [Fintype b] (A : Matrix a b ℚ) (B : Matrix b c ℚ) : w246276 R (A * B) = w246276 R A * w246276 R B :=
  Matrix.map_mul (f := Rat.castHom R)
theorem w568596 [DecidableEq a] : w246276 R (1 : Matrix a a ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem w108989 (A : Matrix a b ℚ) : w246276 ℚ A = A := rfl
theorem w457702 (x : w295602 n ℚ) : v508012 ℚ x = x := rfl
theorem w310194 (f : R →+* R') (A : Matrix a b ℚ) : (w246276 R A).map f = w246276 R' A := Matrix.ext fun _ _ => map_ratCast f _
theorem w532245 (f : R →+* R') (x : w295602 n ℚ) : f ∘ v508012 R x = v508012 R' x := funext fun _ => map_ratCast f _
theorem w358567 (A : Matrix a (Fin n) ℚ) (x : w295602 n ℚ) : w246276 R A *ᵥ v508012 R x = fun i => ((A *ᵥ x) i : R) :=
  funext fun i => ((Rat.castHom R).map_mulVec A x i).symm
theorem w600122 (f : R →+* R') (x : w295602 n R) : (ad L R x).map f = ad L R' (f ∘ x) := by ext; simp [ad, Matrix.sum_apply]
theorem w787352 : w246276 R (w825663 L ℚ) = w825663 L R := by ext; simp [w246276, w825663]
theorem w577332 {M N : Matrix a b R} (h : ∀ φ : R →ₗ[ℚ] ℚ, M.map φ = N.map φ) : M = N := Matrix.ext fun i j =>
  sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => by
    rw [map_sub, sub_eq_zero]; exact congrFun (congrFun (h φ) i) j)
theorem w967535 {x : a → R} (h : ∀ φ : R →ₗ[ℚ] ℚ, φ ∘ x = 0) : x = 0 := funext fun i =>
  (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => congrFun (h φ) i
section
variable (φ : R →ₗ[ℚ] ℚ)
theorem w783970 [Fintype b] (A : Matrix a b ℚ) (y : b → R) : φ ∘ (w246276 R A *ᵥ y) = A *ᵥ (φ ∘ y) :=
  funext fun i => by simp [w246276, mulVec, dotProduct, ← Rat.smul_def]
theorem w222755 [Fintype b] (A : Matrix a b ℚ) (M : Matrix b c R) : (w246276 R A * M).map φ = A * M.map φ := by
  ext; simp [w246276, mul_apply, ← Rat.smul_def]
theorem w565251 [Fintype b] (M : Matrix a b R) (A : Matrix b c ℚ) : (M * w246276 R A).map φ = M.map φ * A := by
  ext; simp [w246276, mul_apply, mul_comm (M _ _), ← Rat.smul_def, mul_comm (φ _)]
theorem w194913 (x : w295602 n R) : (ad L R x).map φ = ad L ℚ (φ ∘ x) := by
  ext; simp [ad, Matrix.sum_apply, mul_comm (x _), ← zsmul_eq_mul, mul_comm (φ _)]
theorem w000817 (t : R) (A : Matrix a b ℚ) : (t • w246276 R A).map φ = φ t • A := by
  ext; simp [w246276, mul_comm t, ← Rat.smul_def, mul_comm (φ _)]
theorem w759810 (x : w295602 n R) (u : w295602 n ℚ) : φ (x ⬝ᵥ v508012 R u) = (φ ∘ x) ⬝ᵥ u := by
  simp [dotProduct, v508012, mul_comm (x _), ← Rat.smul_def, mul_comm (φ _)]
end

section
variable (D R)
def W : w427199 n R := ad D.L R (v508012 R D.w)
def v132881 : w427199 n R := (2 : R)⁻¹ • ((W D R - 1) * (W D R - 2))
def w047994 : w427199 n R := W D R * (2 - W D R)
def w260135 : w427199 n R := (2 : R)⁻¹ • (W D R * (W D R - 1))
def G (k : ℕ) : Submodule R (w295602 n R) where
  carrier := w779923 D.L D.w R k
  add_mem' := fun h h' => (mulVec_add _ _ _).trans ((congrArg₂ (· + ·) h h').trans (smul_add _ _ _).symm)
  zero_mem' := (mulVec_zero _).trans (smul_zero _).symm
  smul_mem' := fun t _ h => (mulVec_smul _ _ _).trans ((congrArg (t • ·) h).trans (smul_comm _ _ _))
def w731930 (x : w295602 n R) : R := x ⬝ᵥ v508012 R ((D.w ⬝ᵥ w825663 D.L ℚ *ᵥ D.w)⁻¹ • w825663 D.L ℚ *ᵥ D.w)
end
theorem w306240 {k : ℕ} {x : w295602 n R} : x ∈ G D R k ↔ W D R *ᵥ x = (k : R) • x := Iff.rfl
section
variable (f : R →+* R')
theorem w157042 : f.mapMatrix (W D R) = W D R' := (w600122 f _).trans (by rw [w532245, W])
theorem w687205 (M : w427199 n R) : f.mapMatrix ((2 : R)⁻¹ • M) = (2 : R')⁻¹ • f.mapMatrix M := by ext; simp [map_ofNat]
theorem w352864 : (v132881 D R).map f = v132881 D R' :=
  show f.mapMatrix _ = _ by simp only [v132881, w687205, map_mul, map_sub, map_one, map_ofNat, w157042]
theorem w467348 : (w047994 D R).map f = w047994 D R' := show f.mapMatrix _ = _ by simp only [w047994, map_mul, map_sub, map_ofNat, w157042]
theorem w550759 : (w260135 D R).map f = w260135 D R' :=
  show f.mapMatrix _ = _ by simp only [w260135, w687205, map_mul, map_sub, map_one, w157042]
theorem w498036 {k : ℕ} {x : w295602 n R} (h : x ∈ G D R k) : f ∘ x ∈ G D R' k := funext fun i => by
  have := congrArg f (congrFun (w306240.1 h) i)
  rw [f.map_mulVec] at this
  exact (congrArg (fun M : w427199 n R' => (M *ᵥ f ∘ x) i) (w157042 f)).symm.trans (this.trans (by simp))
theorem w282420 (x : w295602 n R) : f (w731930 D R x) = w731930 D R' (f ∘ x) := by rw [w731930, f.map_dotProduct, w532245, w731930]
end
theorem w362457 : w246276 R (v132881 D ℚ) = v132881 D R := w352864 (Rat.castHom R)
theorem w250084 : w246276 R (w047994 D ℚ) = w047994 D R := w467348 (Rat.castHom R)
theorem w304791 : w246276 R (w260135 D ℚ) = w260135 D R := w550759 (Rat.castHom R)
theorem v957260 : W D R * (W D R - 1) * (W D R - 2) = 0 := by
  simpa only [map_mul, map_sub, map_one, map_ofNat, map_zero, w157042] using
    congrArg (Rat.castHom R).mapMatrix (show W D ℚ * (W D ℚ - 1) * (W D ℚ - 2) = 0 from D.deg)
theorem w589887 (x : w295602 n R) : (2 : w427199 n R) *ᵥ x = (2 : R) • x := by rw [← one_add_one_eq_two, add_mulVec, one_mulVec, two_smul]
theorem w045242 : v132881 D R + w047994 D R + w260135 D R = 1 := by
  refine smul_right_injective _ (two_ne_zero : (2 : R) ≠ 0) ?_
  simp only [v132881, w047994, w260135, smul_add, smul_inv_smul₀ (two_ne_zero : (2 : R) ≠ 0)]
  simp only [two_smul]
  noncomm_ring
theorem v989340 (x : w295602 n R) : v132881 D R *ᵥ x + w047994 D R *ᵥ x + w260135 D R *ᵥ x = x := by rw [← add_mulVec, ← add_mulVec, w045242, one_mulVec]
theorem v674970 (x : w295602 n R) : v132881 D R *ᵥ x ∈ G D R 0 := by
  rw [w306240, mulVec_mulVec, v132881, mul_smul_comm, ← mul_assoc, v957260]; simp
theorem v881710 (x : w295602 n R) : w047994 D R *ᵥ x ∈ G D R 1 := by
  rw [w306240, mulVec_mulVec, show W D R * w047994 D R = w047994 D R by
    rw [w047994]; linear_combination (norm := noncomm_ring) -v957260 (D := D) (R := R), Nat.cast_one, one_smul]
theorem w066881 (x : w295602 n R) : w260135 D R *ᵥ x ∈ G D R 2 := by
  rw [w306240, mulVec_mulVec, w260135, mul_smul_comm, show W D R * (W D R * (W D R - 1)) = 2 * (W D R * (W D R - 1)) by
    linear_combination (norm := noncomm_ring) v957260 (D := D) (R := R), ← mul_smul_comm, ← mulVec_mulVec, w589887, Nat.cast_ofNat]
variable {x y z : w295602 n R} {j k : ℕ}
theorem w482290 (h : x ∈ G D R k) : v132881 D R *ᵥ x = (2⁻¹ * ((k - 1) * (k - 2)) : R) • x ∧ w047994 D R *ᵥ x = (k * (2 - k) : R) • x ∧
    w260135 D R *ᵥ x = (2⁻¹ * (k * (k - 1)) : R) • x := by
  simp only [v132881, w047994, w260135, smul_mulVec, ← mulVec_mulVec, sub_mulVec, w589887, one_mulVec, mulVec_sub, mulVec_smul, w306240.1 h]
  refine ⟨?_, ?_, ?_⟩ <;> module
theorem w899749 (h : x ∈ G D R 0) : v132881 D R *ᵥ x = x ∧ w047994 D R *ᵥ x = 0 ∧ w260135 D R *ᵥ x = 0 := by simpa using w482290 h
theorem w452417 (h : x ∈ G D R 1) : v132881 D R *ᵥ x = 0 ∧ w047994 D R *ᵥ x = x ∧ w260135 D R *ᵥ x = 0 := by
  have := w482290 h; norm_num at this; exact this
theorem w730162 (h : x ∈ G D R 2) : v132881 D R *ᵥ x = 0 ∧ w047994 D R *ᵥ x = 0 ∧ w260135 D R *ᵥ x = x := by
  have := w482290 h; norm_num at this; exact this
theorem w361513 (h : x ∈ G D R j) (h' : y ∈ G D R k) : ad D.L R x *ᵥ y ∈ G D R (j + k) := by
  rw [w306240] at *
  rw [W, v511422, ← W, h, h', w758509, smul_mulVec, mulVec_smul, Nat.cast_add, add_smul]
theorem v579514 (h : x ∈ G D R (k + 3)) : x = 0 := by
  have := congrArg (· *ᵥ x) (v957260 (D := D) (R := R))
  simp only [← mulVec_mulVec, sub_mulVec, w589887, one_mulVec, mulVec_sub, mulVec_smul, w306240.1 h, zero_mulVec] at this
  have e : (((k + 3) * (k + 2) * (k + 1) : ℕ) : R) • x = 0 := by rw [← this]; push_cast; module
  exact (smul_eq_zero.1 e).resolve_left (Nat.cast_ne_zero.2 (by positivity))
theorem w928704 (h : x ∈ G D R 1) (h' : y ∈ G D R 2) : ad D.L R x *ᵥ y = 0 := have := w361513 h h'; v579514 (k := 0) this
theorem w156768 (h : x ∈ G D R 2) (h' : y ∈ G D R 1) : ad D.L R x *ᵥ y = 0 := have := w361513 h h'; v579514 (k := 0) this
theorem w612142 (h : x ∈ G D R 2) (h' : y ∈ G D R 2) : ad D.L R x *ᵥ y = 0 := have := w361513 h h'; v579514 (k := 1) this
theorem w579066 : v508012 R D.w ∈ G D R 0 := by rw [w306240, W, w567354]; simp
theorem w212288 (h : x ∈ G D R k) : ad D.L R x *ᵥ v508012 R D.w = -((k : R) • x) := by rw [w605519, ← W, w306240.1 h]
theorem v584265 (h0 : x ∈ G D R 0) (h1 : y ∈ G D R 1) (h2 : z ∈ G D R 2) :
    v132881 D R *ᵥ (x + y + z) = x ∧ w047994 D R *ᵥ (x + y + z) = y ∧ w260135 D R *ᵥ (x + y + z) = z := by
  simp [mulVec_add, w899749 h0, w452417 h1, w730162 h2]
theorem w162415 (x y : w295602 n R) : v132881 D R *ᵥ ad D.L R x *ᵥ y = ad D.L R (v132881 D R *ᵥ x) *ᵥ v132881 D R *ᵥ y ∧
    w047994 D R *ᵥ ad D.L R x *ᵥ y = ad D.L R (v132881 D R *ᵥ x) *ᵥ w047994 D R *ᵥ y + ad D.L R (w047994 D R *ᵥ x) *ᵥ v132881 D R *ᵥ y ∧
    w260135 D R *ᵥ ad D.L R x *ᵥ y = ad D.L R (v132881 D R *ᵥ x) *ᵥ w260135 D R *ᵥ y + ad D.L R (w047994 D R *ᵥ x) *ᵥ w047994 D R *ᵥ y +
      ad D.L R (w260135 D R *ᵥ x) *ᵥ v132881 D R *ᵥ y := by
  have := v584265 (w361513 (v674970 (D := D) x) (v674970 y)) (add_mem (w361513 (v674970 x) (v881710 y)) (w361513 (v881710 x) (v674970 y)))
    (add_mem (add_mem (w361513 (v674970 x) (w066881 y)) (w361513 (v881710 x) (v881710 y))) (w361513 (w066881 x) (v674970 y)))
  refine (?_ : _ = ad D.L R x *ᵥ y) ▸ this
  conv_rhs => rw [← v989340 (D := D) x, ← v989340 (D := D) y]
  simp only [w512220, add_mulVec, mulVec_add (ad _ _ _), w928704 (v881710 x) (w066881 y), w156768 (w066881 x) (v881710 y), w612142 (w066881 x) (w066881 y)]
  abel
theorem w231635 [Fintype b] [DecidableEq b] {M N : Matrix a b R} (h : ∀ v, M *ᵥ v = N *ᵥ v) : M = N :=
  Matrix.ext fun i j => by simpa using congrFun (h (Pi.single j 1)) i
theorem w607316 : v132881 D R * v132881 D R = v132881 D R := w231635 fun v => by rw [← mulVec_mulVec, (w899749 (v674970 v)).1]
theorem w599813 (x : w295602 n R) : v132881 D R * ad D.L R x = ad D.L R (v132881 D R *ᵥ x) * v132881 D R :=
  w231635 fun v => by rw [← mulVec_mulVec, (w162415 x v).1, mulVec_mulVec]
theorem w504828 (x : w295602 n R) : v132881 D R * ad D.L R x * v132881 D R = v132881 D R * ad D.L R x := by rw [w599813, mul_assoc, w607316]
theorem w535527 : w825663 D.L R * W D R = 0 := by
  have e : (W D R)ᵀ * w825663 D.L R = -(w825663 D.L R * W D R) := w003932 _
  have d := v957260 (D := D) (R := R)
  have d' := congrArg transpose d
  simp only [transpose_mul, transpose_sub, transpose_one, transpose_ofNat, transpose_zero] at d'
  generalize (W D R)ᵀ = V at *
  generalize W D R = U, w825663 D.L R = K at *
  have h : K * U * (U + 1) * (U + 2) = 0 := by
    linear_combination (norm := noncomm_ring) (V - 2) * (V - 1) * e - (V - 2) * e * U + e * (U + 1) * U - d' * K
  refine smul_right_injective _ (by norm_num : (12 : R) ≠ 0) ?_
  have q : ∀ M : w427199 n R, (12 : R) • M = 12 * M := fun M => by
    rw [← Nat.cast_ofNat (R := R), Nat.cast_smul_eq_nsmul, nsmul_eq_mul, Nat.cast_ofNat]
  simp only [q]
  linear_combination (norm := noncomm_ring) (h - K * d) * (3 - U) + 6 * (K * d)
theorem w368693 (x y : w295602 n R) : (ad D.L R x *ᵥ y) ⬝ᵥ w825663 D.L R *ᵥ v508012 R D.w = 0 := by
  rw [w519622, w605519, ← W, mulVec_neg, mulVec_mulVec, w535527]; simp
theorem w284523 (x : w295602 n R) : w731930 D R x = (v508012 R D.w ⬝ᵥ w825663 D.L R *ᵥ v508012 R D.w)⁻¹ * (x ⬝ᵥ w825663 D.L R *ᵥ v508012 R D.w) := by
  rw [← w787352, w358567]; simp [w731930, v508012, dotProduct, Finset.mul_sum, mul_left_comm]
theorem w148651 (x y : w295602 n R) : w731930 D R (ad D.L R x *ᵥ y) = 0 := by rw [w284523, w368693, mul_zero]
theorem w334558 (h : x ∈ G D R (k + 1)) : w731930 D R x = 0 := by
  have := w148651 (D := D) (v508012 R D.w) x
  rw [← W, w306240.1 h, w731930, smul_dotProduct, smul_eq_zero] at this
  exact this.resolve_left (Nat.cast_ne_zero.2 k.succ_ne_zero)
def w247045 (D : w194980 n) : Prop := D.w = 0 ∨ w731930 D ℚ D.w = 1
theorem w851052 {J : w295602 n ℝ} (h : v229830 D J) : w247045 D := by
  by_contra! c
  rw [w247045, not_or] at c
  have e : v508012 ℝ D.w ⬝ᵥ w825663 D.L ℝ *ᵥ v508012 ℝ D.w = 0 := by
    by_contra e
    exact c.2 ((Rat.castHom ℝ).injective (((w282420 _ _).trans (w284523 _)).trans ((inv_mul_cancel₀ e).trans (map_one _).symm)))
  have := (h.2.1 _ w579066).2 (fun z => c.1 (funext fun i => Rat.cast_eq_zero.1 (congrFun z i))) e
  rw [← mulVec_mulVec, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, w212288 h.1] at this
  simp [e] at this
theorem v887234 (h : D.w = 0) (x : w295602 n R) : x ∈ G D R 0 := by
  rw [w306240, W, h, show v508012 R (0 : w295602 n ℚ) = 0 from funext fun _ => Rat.cast_zero, w611040]; simp
theorem w065835 (h : w247045 D) (x : w295602 n R) : (x - w731930 D R x • v508012 R D.w) ⬝ᵥ w825663 D.L R *ᵥ v508012 R D.w = 0 := by
  obtain h | h := h
  · rw [h, show v508012 R (0 : w295602 n ℚ) = 0 from funext fun _ => Rat.cast_zero]; simp
  · have e := ((w282420 (Rat.castHom R) _).trans (w284523 _)).symm.trans ((congrArg _ h).trans (map_one _))
    rw [sub_dotProduct, smul_dotProduct, w284523, smul_eq_mul]
    change _ * (v508012 R D.w ⬝ᵥ _) = 1 at e
    linear_combination -(x ⬝ᵥ w825663 D.L R *ᵥ v508012 R D.w) * e
theorem w619416 (h : w247045 D) (x : w295602 n R) : ad D.L R x * w260135 D R = (2 * w731930 D R x) • w260135 D R := w577332 fun φ => by
  rw [← w304791, w565251, w000817, w194913, two_mul, map_add, w731930, w759810, ← two_mul]
  generalize φ ∘ x = u
  refine w231635 fun v => ?_
  have := D.w481399 _ (sub_mem (v674970 (D := D) u) ((G D ℚ 0).smul_mem _ w579066)) (w065835 h (v132881 D ℚ *ᵥ u)) _ (w066881 v)
  rw [w550753, w758509, sub_mulVec, smul_mulVec, ← W, w306240.1 (w066881 v), sub_eq_zero] at this
  change _ = ((2 * w731930 D ℚ u) • _) *ᵥ v
  conv_lhs => rw [← v989340 (D := D) u]
  conv_rhs => rw [← v989340 (D := D) u]
  rw [← mulVec_mulVec, w512220, w512220, add_mulVec, add_mulVec, this, w928704 (v881710 u) (w066881 v), w612142 (w066881 u) (w066881 v),
    w731930, w731930, add_dotProduct, add_dotProduct, ← w731930, ← w731930, ← w731930, w334558 (v881710 u), w334558 (w066881 u), smul_mulVec]
  module
theorem w454538 (h : w247045 D) (x : w295602 n R) (m : y ∈ G D R 2) : ad D.L R x *ᵥ y = (2 * w731930 D R x) • y := by
  rw [← (w730162 m).2.2, mulVec_mulVec, w619416 h, smul_mulVec]
end w175273.S
