import P.M96394

set_option autoImplicit false
noncomputable section
namespace w810138.w645496.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem w229953 (A B : v460876 g ℚ) : toR (A * B) = toR A * toR B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem w461544 (A B : v460876 g ℚ) : toR (A - B) = toR A - toR B := by ext; simp [toR]
theorem w083930 (A B : v460876 g ℚ) : toR (A + B) = toR A + toR B := by ext; simp [toR]
theorem w310661 (c : ℚ) (A : v460876 g ℚ) : toR (c • A) = (c : ℝ) • toR A := by ext; simp [toR]
theorem w378253 (A : v460876 g ℚ) : (toR A).trace = (A.trace : ℚ) := by simp [toR, trace]
theorem w454808 : toR (J (Fin g) ℚ) = J (Fin g) ℝ := Matrix.map_J _ (Rat.castHom ℝ)
theorem w231131 (A B : v460876 g ℤ) : v886128 (A * B) = v886128 A * v886128 B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem w660840 (A B : v460876 g ℤ) : v886128 (A - B) = v886128 A - v886128 B := by ext; simp [v886128]
theorem w415556 (A B : v460876 g ℤ) : v886128 (A + B) = v886128 A + v886128 B := by ext; simp [v886128]
theorem w475960 (c : ℤ) (A : v460876 g ℤ) : v886128 (c • A) = (c : ℚ) • v886128 A :=
  Matrix.ext fun i j => Int.cast_mul c (A i j)
theorem w340817 (A : v460876 g ℤ) : (v886128 A).trace = (A.trace : ℤ) := by simp [v886128, trace]
theorem w851439 : v886128 (J (Fin g) ℤ) = J (Fin g) ℚ := Matrix.map_J _ (Int.castRingHom ℚ)
theorem w545080 : v886128 (1 : v460876 g ℤ) = 1 := Matrix.map_one _ (by simp) (by simp)
theorem w423111 {A B : v460876 g ℤ} (h : v886128 A = v886128 B) : A = B := Matrix.ext fun i j => by
  simpa [v886128] using congrFun (congrFun h i) j
theorem w351777 (A : v460876 g ℤ) : toR (v886128 A) = w163463 A := by ext; simp [toR, v886128, w163463]

theorem v563462 (A : v460876 g ℚ) : ∃ (m : ℤ) (B : v460876 g ℤ), (m : ℚ) ≠ 0 ∧ v886128 B = (m : ℚ) • A := by
  obtain ⟨m, hm⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun p : w613553 g × w613553 g => A p.1 p.2
  choose c hc using hm
  exact ⟨m, of fun i j => c (i, j), Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero m.2),
    Matrix.ext fun i j => by simpa [v886128] using hc (i, j)⟩

variable {𝔩 w431854 : Lie g} {τ : w300491 g} {Y Z : v460876 g ℝ}

theorem w934931 {P : Submodule ℝ (v460876 g ℝ)} (h : ∀ A ∈ 𝔩, toR A ∈ P) : w398963 𝔩 ≤ P :=
  Submodule.span_le.2 (by rintro _ ⟨A, hA, rfl⟩; exact h A hA)
theorem w990276 {A} (h : A ∈ 𝔩) : toR A ∈ w398963 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩
theorem w627527 (h : 𝔩 ≤ w431854) : w398963 𝔩 ≤ w398963 w431854 := w934931 fun _ hA => w990276 (h hA)
theorem w365572 (h : w496948 𝔩 τ) (hY : Y ∈ w398963 𝔩) : w040329 τ * Y - Y * w040329 τ ∈ w398963 𝔩 :=
  w934931 (P := (w398963 𝔩).comap (LinearMap.mulLeft ℝ (w040329 τ) - LinearMap.mulRight ℝ (w040329 τ))) h.2.2 hY
theorem w618419 (h : ∀ A ∈ 𝔩, Z * toR A = toR A * Z) (hY : Y ∈ w398963 𝔩) : Z * Y = Y * Z :=
  w934931 (P := LinearMap.eqLocus (LinearMap.mulLeft ℝ Z) (LinearMap.mulRight ℝ Z)) h hY
theorem w947194 (h : ∀ A ∈ 𝔩, (Z * toR A).trace = 0) (hY : Y ∈ w398963 𝔩) : (Z * Y).trace = 0 :=
  w934931 (P := LinearMap.ker (traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulLeft ℝ Z)) h hY
theorem w778110 (h : w522554 𝔩) (hY : Y ∈ w398963 𝔩) : w238469 Y :=
  w934931 (P := LinearMap.ker (LinearMap.mulRight ℝ (J (Fin g) ℝ) ∘ₗ
    (transposeLinearEquiv _ _ ℝ ℝ).toLinearMap + LinearMap.mulLeft ℝ (J (Fin g) ℝ))) (fun A hA => by
      have := congrArg toR (h A hA)
      rw [w083930, w229953, w229953, w454808] at this
      exact this.trans (Matrix.map_zero _ (by simp))) hY
theorem w442435 (h4 : w129794) (𝔩 w431854 : Lie g) : w398963 (𝔩 ⊓ w431854) = w398963 𝔩 ⊓ w398963 w431854 := by
  have := (h4 g).1 {𝔩, w431854}
  rwa [sInf_pair, iInf_pair] at this
theorem w395971 {R : Type} [CommRing R] (a b c : v460876 g R) :
    ((a * b - b * a) * c).trace = (a * (b * c - c * b)).trace := by
  rw [sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc b, trace_mul_comm b, mul_assoc, mul_assoc]
theorem w604729 (τ : w300491 g) : J (Fin g) ℝ * w814766 τ = w040329 τ := by simp [w814766, ← mul_assoc, J_squared]

end w810138.w645496.T
