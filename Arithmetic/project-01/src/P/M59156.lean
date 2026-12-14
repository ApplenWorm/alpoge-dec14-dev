import Mathlib
import P.M17692
import P.M80857
set_option autoImplicit false

noncomputable section
namespace w810138
open Matrix
variable {g : ℕ}

private theorem w713715 (c : w467740 g) : c.1 * (c⁻¹).1 = 1 := by
  exact congrArg Subtype.val (mul_inv_cancel c)

private theorem w441958 (c : w467740 g) : (c⁻¹).1 * c.1 = 1 := by
  exact congrArg Subtype.val (inv_mul_cancel c)

private theorem w229953 (x y : v460876 g ℚ) : toR (x * y) = toR x * toR y :=
  Matrix.map_mul (f := Rat.castHom ℝ)

private theorem w231131 (x y : v460876 g ℤ) : v886128 (x * y) = v886128 x * v886128 y :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

private theorem w662918 (x y : v460876 g ℤ) : toR (v886128 (x * y)) = toR (v886128 x) * toR (v886128 y) := by
  rw [w231131, w229953]

private theorem w034915 (z : v460876 g ℚ) : ∃ (D : ℕ) (w : v460876 g ℤ), 0 < D ∧ v886128 w = (D : ℚ) • z := by
  set D := ∏ i, ∏ j, (z i j).den
  have hD : 0 < D := Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (z i j).den_pos
  have h : ∀ i j, ∃ m : ℤ, (m : ℚ) = D * z i j := by
    intro i j
    obtain ⟨k, hk⟩ : (z i j).den ∣ D :=
      (Finset.dvd_prod_of_mem (fun j => (z i j).den) (Finset.mem_univ j)).trans
        (Finset.dvd_prod_of_mem (fun i => ∏ j, (z i j).den) (Finset.mem_univ i))
    refine ⟨k * (z i j).num, ?_⟩
    rw [hk]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  choose w hw using h
  exact ⟨D, Matrix.of w, hD, by ext i j; simp [v886128, hw]⟩

private theorem w511482 {P : v460876 g ℝ} (hP : P.PosDef) (c : ℝ) :
    {w : v460876 g ℤ | (toR (v886128 w) * (P⁻¹ * (toR (v886128 w))ᵀ * P)).trace ≤ c}.Finite := by
  have hH := hP.isHermitian
  set U : v460876 g ℝ := ↑hH.eigenvectorUnitary with hU
  set s : w613553 g → ℝ := fun i => Real.sqrt (hH.eigenvalues i) with hs
  have hd : ∀ i, 0 < hH.eigenvalues i := hP.eigenvalues_pos
  have hs0 : ∀ i, 0 < s i := fun i => Real.sqrt_pos.2 (hd i)
  have hss : ∀ i, s i * s i = hH.eigenvalues i := fun i => Real.mul_self_sqrt (hd i).le
  have w492985 : Uᵀ * U = 1 := by
    have := Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have hUU' : U * Uᵀ = 1 := by
    have := Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have hPs : P = U * diagonal hH.eigenvalues * Uᵀ := by
    have := hH.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at this
    simpa using this
  set R : v460876 g ℝ := diagonal s * Uᵀ with hR
  set w899274 : v460876 g ℝ := U * diagonal (fun i => (s i)⁻¹) with w384496
  have w217857 : R * w899274 = 1 := by
    rw [hR, w384496, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, w492985, Matrix.one_mul, diagonal_mul_diagonal]
    rw [← diagonal_one]; congr 1; funext i; exact mul_inv_cancel₀ (hs0 i).ne'
  have w753599 : w899274 * R = 1 := by
    rw [hR, w384496, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal]
    have : (fun i => (s i)⁻¹ * s i) = fun _ => (1 : ℝ) := by
      funext i; exact inv_mul_cancel₀ (hs0 i).ne'
    rw [this, diagonal_one, Matrix.one_mul, hUU']
  have w719621 : Rᵀ * R = P := by
    rw [hR, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (diagonal s), diagonal_mul_diagonal, hPs, Matrix.mul_assoc]
    congr 3; funext i; exact hss i
  have w439222 : P⁻¹ = w899274 * w899274ᵀ := by
    apply inv_eq_right_inv
    rw [← w719621, Matrix.mul_assoc, ← Matrix.mul_assoc R, w217857, Matrix.one_mul, ← transpose_mul,
      w753599, transpose_one]
  clear_value R w899274
  have hQ : ∀ W : v460876 g ℝ, (W * (P⁻¹ * Wᵀ * P)).trace =
      ((R * W * w899274) * (R * W * w899274)ᵀ).trace := by
    intro W
    rw [w439222, ← w719621, transpose_mul, transpose_mul]
    have e1 : W * (w899274 * w899274ᵀ * Wᵀ * (Rᵀ * R)) = (W * (w899274 * w899274ᵀ * Wᵀ * Rᵀ)) * R := by
      simp only [Matrix.mul_assoc]
    have e2 : R * W * w899274 * (w899274ᵀ * (Wᵀ * Rᵀ)) = R * (W * (w899274 * w899274ᵀ * Wᵀ * Rᵀ)) := by
      simp only [Matrix.mul_assoc]
    rw [e1, e2, trace_mul_comm]
  have hsq : ∀ X : v460876 g ℝ, ∀ a b, |X a b| ≤ 1 + (X * Xᵀ).trace := by
    intro X a b
    have w592256 : (X * Xᵀ).trace = ∑ i, ∑ j, X i j * X i j := by
      simp [trace, mul_apply]
    have hle : X a b * X a b ≤ ∑ i, ∑ j, X i j * X i j := by
      have h1 : X a b * X a b ≤ ∑ j, X a j * X a j :=
        Finset.single_le_sum (f := fun j => X a j * X a j) (fun j _ => mul_self_nonneg _)
          (Finset.mem_univ b)
      have h2 : ∑ j, X a j * X a j ≤ ∑ i, ∑ j, X i j * X i j :=
        Finset.single_le_sum (f := fun i => ∑ j, X i j * X i j)
          (fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _) (Finset.mem_univ a)
      linarith
    rw [w592256]
    nlinarith [sq_abs (X a b), sq_nonneg (|X a b| - 1)]
  set w236842 : w613553 g → w613553 g → ℝ := fun i j => (1 + c) * ∑ a, ∑ b, |w899274 i a| * |R b j| with w700477
  refine (Set.finite_Icc (fun i j => -⌈w236842 i j⌉) (fun i j => ⌈w236842 i j⌉) :
    (Set.Icc _ _ : Set (w613553 g → w613553 g → ℤ)).Finite).subset ?_
  intro w hw
  set W := toR (v886128 w) with hW
  set X := R * W * w899274 with hX
  have w894875 : W = w899274 * X * R := by
    rw [hX, ← Matrix.mul_assoc, ← Matrix.mul_assoc, w753599, Matrix.one_mul, Matrix.mul_assoc,
      w753599, Matrix.mul_one]
  have w327966 : (X * Xᵀ).trace ≤ c := by rw [hX, ← hQ]; exact hw
  have w023342 : ∀ i j, |(w i j : ℝ)| ≤ w236842 i j := by
    intro i j
    have w008884 : (w i j : ℝ) = W i j := by rw [hW]; exact (Rat.cast_intCast _).symm
    rw [w008884, w894875]
    simp only [mul_apply]
    calc |∑ b, (∑ a, w899274 i a * X a b) * R b j|
        ≤ ∑ b, |(∑ a, w899274 i a * X a b) * R b j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b, (∑ a, |w899274 i a| * (1 + c)) * |R b j| := by
          gcongr with b _
          rw [abs_mul]
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
          rw [abs_mul]
          gcongr
          exact (hsq X a b).trans (by linarith)
      _ = w236842 i j := by
          rw [w700477]
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · have h := (abs_le.1 (w023342 i j)).1
    have : -(⌈w236842 i j⌉ : ℝ) ≤ w i j := le_trans (neg_le_neg (Int.le_ceil _)) h
    exact_mod_cast this
  · have h := (abs_le.1 (w023342 i j)).2
    exact Int.cast_le.1 (h.trans (Int.le_ceil _))

private theorem w461256 (β : w467740 g) (h : w217070 4 β.1 1 ∨ w217070 4 β.1 (-1)) (p q : w613553 g × w613553 g) :
    (4 : ℤ) ∣ ((Matrix.of fun p q : w613553 g × w613553 g => β.1 p.1 q.1 * (β⁻¹ : w467740 g).1 q.2 p.2) - 1) p q := by
  have w245098 : ∀ A B : v460876 g ℤ, w217070 4 A B →
      A.map (Int.castRingHom (ZMod 4)) = B.map (Int.castRingHom (ZMod 4)) := by
    intro A B hAB
    ext i j
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd ((A - B) i j) 4).2 (by exact_mod_cast hAB i j)
    simpa [sub_eq_zero] using this
  obtain ⟨s, hs, hss⟩ : ∃ s : ZMod 4, β.1.map (Int.castRingHom (ZMod 4)) = s • 1 ∧ s * s = 1 := by
    rcases h with h | h
    · exact ⟨1, by simpa using w245098 _ _ h, by decide⟩
    · refine ⟨-1, ?_, by decide⟩
      rw [w245098 _ _ h]
      ext i j
      by_cases hij : i = j <;> simp [hij]
  have hinv : (β⁻¹ : w467740 g).1.map (Int.castRingHom (ZMod 4)) = s • 1 := by
    have h1 := congrArg (Matrix.map · (Int.castRingHom (ZMod 4))) (w441958 β)
    simp only [Matrix.map_mul, hs, Matrix.mul_smul, Matrix.mul_one, Matrix.map_one,
      map_zero, map_one] at h1
    calc (β⁻¹ : w467740 g).1.map (Int.castRingHom (ZMod 4))
        = (s * s) • (β⁻¹ : w467740 g).1.map (Int.castRingHom (ZMod 4)) := by rw [hss, one_smul]
      _ = s • 1 := by rw [mul_smul, h1]
  have he : ∀ (A : v460876 g ℤ), A.map (Int.castRingHom (ZMod 4)) = s • 1 → ∀ i j,
      (A i j : ZMod 4) = s * (1 : v460876 g (ZMod 4)) i j := by
    intro A hA i j
    simpa using congrFun (congrFun hA i) j
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).1
  obtain ⟨p1, p2⟩ := p
  obtain ⟨w087246, w105579⟩ := q
  simp only [Matrix.sub_apply, Matrix.of_apply, Int.cast_sub, Int.cast_mul, he _ hs, he _ hinv,
    Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : p1 = w087246 <;> by_cases h2 : p2 = w105579
  · simp [h1, h2, hss]
  · simp [h1, h2, Ne.symm h2]
  · simp [h1, h2]
  · simp [h1, h2, Ne.symm h2]

private theorem w267249 (β : w467740 g) (m : v460876 g ℤ) :
    (Matrix.of fun p q : w613553 g × w613553 g => β.1 p.1 q.1 * (β⁻¹ : w467740 g).1 q.2 p.2) *ᵥ
      (fun p => m p.1 p.2) = fun p => (β.1 * m * (β⁻¹).1) p.1 p.2 := by
  funext p
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type, Matrix.mul_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

private theorem w045905 (β : w467740 g) (w : v460876 g ℤ) (n : ℕ) :
    (Matrix.of fun p q : w613553 g × w613553 g => β.1 p.1 q.1 * (β⁻¹ : w467740 g).1 q.2 p.2) ^ n *ᵥ
      (fun p => w p.1 p.2) = fun p => ((β ^ n).1 * w * ((β ^ n)⁻¹).1) p.1 p.2 := by
  induction n with
  | zero => funext p; simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, w267249, pow_succ', _root_.mul_inv_rev]
    simp only [Submonoid.coe_mul, Matrix.mul_assoc]

private theorem w784481 (hL2 : v972529) (β : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    w814766 (v089970 β.1 τ) = (toR (v886128 (β⁻¹).1))ᵀ * w814766 τ * toR (v886128 (β⁻¹).1) := by
  have hα := ((hL2 g).2.1 β).1
  have hcx := (((hL2 g).2.2.2 _ hα).2 τ hτ).2.1
  have w017248 : toR (v886128 β.1) * toR (v886128 (β⁻¹).1) = 1 := by
    rw [← w662918, w713715]; simp [toR, v886128]
  have hinv : (toR (v886128 β.1))⁻¹ = toR (v886128 (β⁻¹).1) := Matrix.inv_eq_right_inv w017248
  have w217862 : (toR (v886128 β.1))ᵀ * J (Fin g) ℝ * toR (v886128 β.1) = J (Fin g) ℝ := by
    have h' := congrArg (fun m => toR (v886128 m)) (SymplecticGroup.mem_iff'.1 β.2)
    have w513829 : toR (v886128 (J (Fin g) ℤ)) = J (Fin g) ℝ := by
      exact (congrArg (Matrix.map · (Rat.cast : ℚ → ℝ)) (Matrix.map_J (Fin g) (Int.castRingHom ℚ))).trans
        (Matrix.map_J (Fin g) (Rat.castHom ℝ))
    have hT : toR (v886128 β.1ᵀ) = (toR (v886128 β.1))ᵀ := by simp [toR, v886128, Matrix.transpose_map]
    simpa only [w662918, w513829, hT] using h'
  have w513829 : J (Fin g) ℝ * toR (v886128 β.1) = (toR (v886128 (β⁻¹).1))ᵀ * J (Fin g) ℝ := by
    calc J (Fin g) ℝ * toR (v886128 β.1)
        = (toR (v886128 β.1) * toR (v886128 (β⁻¹).1))ᵀ * J (Fin g) ℝ * toR (v886128 β.1) := by
          rw [w017248, Matrix.transpose_one, Matrix.one_mul]
      _ = (toR (v886128 (β⁻¹).1))ᵀ * ((toR (v886128 β.1))ᵀ * J (Fin g) ℝ * toR (v886128 β.1)) := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (toR (v886128 (β⁻¹).1))ᵀ * J (Fin g) ℝ := by rw [w217862]
  rw [w814766, w814766, (hL2 g).1, hcx, hinv]
  calc -(J (Fin g) ℝ * (toR (v886128 β.1) * w040329 τ * toR (v886128 (β⁻¹).1)))
      = -(J (Fin g) ℝ * toR (v886128 β.1) * w040329 τ * toR (v886128 (β⁻¹).1)) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [w513829]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

private theorem w542674 {𝔩 : Lie g} {β : w467740 g} (h : w773707 (v886128 β.1) 𝔩 𝔩) {W : v460876 g ℝ}
    (hW : ∀ A ∈ 𝔩, W * toR A = toR A * W) (A : v460876 g ℚ) (hA : A ∈ 𝔩) :
    toR (v886128 β.1) * W * toR (v886128 (β⁻¹).1) * toR A = toR A * (toR (v886128 β.1) * W * toR (v886128 (β⁻¹).1)) := by
  have w146387 : v886128 β.1 * v886128 (β⁻¹).1 = 1 := by rw [← w231131, w713715]; simp [v886128]
  have hA' : v886128 (β⁻¹).1 * A * v886128 β.1 ∈ 𝔩 := by
    apply (h _).2
    rw [Matrix.inv_eq_right_inv w146387]
    rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, w146387, Matrix.one_mul, Matrix.mul_assoc, w146387, Matrix.mul_one]
  have hc := hW _ hA'
  simp only [w229953] at hc
  have hR1 : toR (v886128 β.1) * toR (v886128 (β⁻¹).1) = 1 := by rw [← w229953, w146387]; simp [toR]
  calc toR (v886128 β.1) * W * toR (v886128 (β⁻¹).1) * toR A
      = toR (v886128 β.1) * (W * (toR (v886128 (β⁻¹).1) * toR A * toR (v886128 β.1))) * toR (v886128 (β⁻¹).1) := by
        simp only [Matrix.mul_assoc, hR1, Matrix.mul_one]
    _ = toR (v886128 β.1) * (toR (v886128 (β⁻¹).1) * toR A * toR (v886128 β.1) * W) * toR (v886128 (β⁻¹).1) := by
        rw [hc]
    _ = toR A * (toR (v886128 β.1) * W * toR (v886128 (β⁻¹).1)) := by
        simp only [← Matrix.mul_assoc, hR1, Matrix.one_mul]

private theorem v459694 (w831488 : v804937) (hL2 : v972529) (w496678 : w983214) {𝔩 : Lie g} {τ : w300491 g} {β : w467740 g}
    (hN : w496948 𝔩 τ) (w665466 : v089970 β.1 τ ∈ v460018 𝔩 τ) {W : v460876 g ℝ}
    (hW : ∀ A ∈ 𝔩, toR (v886128 β.1) * W * toR (v886128 (β⁻¹).1) * toR A =
      toR A * (toR (v886128 β.1) * W * toR (v886128 (β⁻¹).1))) :
    (toR (v886128 β.1) * W * toR (v886128 (β⁻¹).1) * ((w814766 τ)⁻¹ *
      (toR (v886128 β.1) * W * toR (v886128 (β⁻¹).1))ᵀ * w814766 τ)).trace = (W * ((w814766 τ)⁻¹ * Wᵀ * w814766 τ)).trace := by
  have w376869 := (w496678 g 𝔩 τ _ hN hW).2 _ w665466
  rw [w784481 hL2 β hN.1] at w376869
  set B := toR (v886128 β.1) with hB
  set w962288 := toR (v886128 (β⁻¹).1) with hBi
  set P := w814766 τ with hP
  have hR1 : B * w962288 = 1 := by rw [hB, hBi, ← w662918, w713715]; simp [toR, v886128]
  have w043364 : w962288 * B = 1 := by rw [hB, hBi, ← w662918, w441958]; simp [toR, v886128]
  have w944431 : Bᵀ * w962288ᵀ = 1 := by rw [← Matrix.transpose_mul, w043364, Matrix.transpose_one]
  have w557112 : IsUnit P.det := by rw [((w831488 g).1 τ hN.1).2.2.2.1]; exact isUnit_one
  have w717890 : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P w557112
  have hinv : (w962288ᵀ * P * w962288)⁻¹ = B * P⁻¹ * Bᵀ := by
    apply Matrix.inv_eq_left_inv
    calc B * P⁻¹ * Bᵀ * (w962288ᵀ * P * w962288) = B * (P⁻¹ * (Bᵀ * w962288ᵀ) * P) * w962288 := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [w944431, Matrix.mul_one, w717890, Matrix.mul_one, hR1]
  rw [hinv] at w376869
  rw [← w376869]
  have w660723 : ∀ M : v460876 g ℝ, w962288 * (B * M) = M := fun M => by
    rw [← Matrix.mul_assoc, w043364, Matrix.one_mul]
  have w870312 : ∀ M : v460876 g ℝ, Bᵀ * (w962288ᵀ * M) = M := fun M => by
    rw [← Matrix.mul_assoc, w944431, Matrix.one_mul]
  have key : B * W * w962288 * (B * P⁻¹ * Bᵀ * (B * W * w962288)ᵀ * (w962288ᵀ * P * w962288)) =
      B * (W * (P⁻¹ * Wᵀ * P)) * w962288 := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc, w660723, w870312]
  rw [key, Matrix.trace_mul_comm, ← Matrix.mul_assoc, w043364, Matrix.one_mul]

theorem w231670.w272400 : v804937 → v972529 → w556393 → w973823 → w814132 → w997614 → w983214 → w817818 → w171972 := by
  intro w831488 hL2 _ _ w590891 w828501 w496678 w614425 g 𝔩 τ β hT hws
  have hα : v886128 β.1 ∈ symplecticGroup (Fin g) ℚ := ((hL2 g).2.1 β).1
  have hτ : τ ∈ w499241 g := hT.1.1
  have hact : v089970 β.1 = w913766 (v886128 β.1) := funext ((hL2 g).1 β.1)
  obtain ⟨w431854, w303194⟩ := (w828501 g _ hα).1 𝔩
  obtain ⟨-, -, w220781⟩ := (w828501 g _ hα).2.2 𝔩 w431854 w303194
  obtain ⟨-, hT', -, w102701, -⟩ := w220781 τ hτ
  have hT'' := hT' hT
  have w023248 : v460018 w431854 (w913766 (v886128 β.1) τ) = v460018 𝔩 τ := by rw [← w102701, ← hact, hws]
  have h1 : 𝔩 ≤ w431854 := ((w590891 g 𝔩 τ).2 hT).2.2 w431854 _ hT''.1 w023248.ge
  have h2 : w431854 ≤ 𝔩 := ((w590891 g w431854 _).2 hT'').2.2 𝔩 τ hT.1 w023248.le
  have w379137 : w773707 (v886128 β.1) 𝔩 𝔩 := by rwa [le_antisymm h2 h1] at w303194
  refine ⟨w379137, fun hβ z hz => ?_⟩
  have w632879 : τ ∈ v460018 𝔩 τ := ⟨hτ, by simp⟩
  have w665466 : v089970 β.1 τ ∈ v460018 𝔩 τ := hws ▸ ⟨τ, w632879, rfl⟩
  obtain ⟨D, w, hD, hw⟩ := w034915 z
  have hwc : ∀ A ∈ 𝔩, toR (v886128 w) * toR A = toR A * toR (v886128 w) := by
    intro A hA
    rw [← w229953, ← w229953, hw, Matrix.smul_mul, Matrix.mul_smul, hz A hA]
  set Q : v460876 g ℝ → ℝ := fun W => (W * ((w814766 τ)⁻¹ * Wᵀ * w814766 τ)).trace with hQ
  set f : ℕ → v460876 g ℤ := fun n => (β ^ n).1 * w * ((β ^ n)⁻¹).1 with hf
  have w168412 : ∀ n, (∀ A ∈ 𝔩, toR (v886128 (f n)) * toR A = toR A * toR (v886128 (f n))) ∧
      Q (toR (v886128 (f n))) = Q (toR (v886128 w)) := by
    intro n
    induction n with
    | zero => simpa [hf] using hwc
    | succ n ih =>
      have w596599 : f (n + 1) = β.1 * f n * (β⁻¹).1 := by
        simp only [hf, pow_succ', _root_.mul_inv_rev, Submonoid.coe_mul, Matrix.mul_assoc]
      have hc := w542674 w379137 ih.1
      rw [w596599, w662918, w662918]
      exact ⟨hc, (v459694 w831488 hL2 w496678 hT.1 w665466 hc).trans ih.2⟩
  obtain ⟨a, b, hab, hfab⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := f)
    (t := {w' : v460876 g ℤ | Q (toR (v886128 w')) ≤ Q (toR (v886128 w))}) (fun n => (w168412 n).2.le)
    (w511482 ((w831488 g).1 τ hτ).2.2.1 _)
  have w651705 : ∀ (c : w467740 g) (x y : v460876 g ℤ), c.1 * x * (c⁻¹).1 = c.1 * y * (c⁻¹).1 → x = y := by
    intro c x y h
    have := congrArg (fun m => (c⁻¹).1 * m * c.1) h
    simpa only [Matrix.mul_assoc, w441958, Matrix.mul_one, ← Matrix.mul_assoc (c⁻¹).1,
      Matrix.one_mul] using this
  have hfix : (β ^ (b - a)).1 * w * ((β ^ (b - a))⁻¹).1 = w := by
    apply w651705 (β ^ a)
    have hb : β ^ b = β ^ a * β ^ (b - a) := by rw [← pow_add, Nat.add_sub_cancel' hab.le]
    have := hfab.symm
    simp only [hf, hb, _root_.mul_inv_rev, Submonoid.coe_mul] at this
    simpa only [Matrix.mul_assoc] using this
  have w573381 := w045905 β w (b - a)
  rw [hfix] at w573381
  have w936119 := w614425 (w613553 g × w613553 g) _ (fun p => w p.1 p.2) (b - a) (w461256 β hβ)
    (Nat.sub_pos_of_lt hab) w573381
  rw [← pow_one (Matrix.of _), w045905, pow_one] at w936119
  have w557776 : β.1 * w * (β⁻¹).1 = w := by
    ext i j
    exact congrFun w936119 (i, j)
  have w724066 : β.1 * w = w * β.1 := by
    calc β.1 * w = β.1 * w * ((β⁻¹).1 * β.1) := by rw [w441958, Matrix.mul_one]
      _ = w * β.1 := by rw [← Matrix.mul_assoc, w557776]
  have hq := congrArg v886128 w724066
  rw [w231131, w231131, hw, Matrix.smul_mul, Matrix.mul_smul] at hq
  exact smul_right_injective _ (by exact_mod_cast hD.ne') hq

end w810138
