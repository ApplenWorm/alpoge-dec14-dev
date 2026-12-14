import P.M64158
import P.M74127
set_option autoImplicit false
noncomputable section
namespace v805736.w437506
open Matrix w810138
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

abbrev φ : v460876 g ℤ →+* v460876 g ℝ := (Int.castRingHom ℝ).mapMatrix
abbrev ψ : v460876 g ℚ →+* v460876 g ℝ := (Rat.castHom ℝ).mapMatrix
theorem w498961 : Function.Injective (φ (g := g)) := Matrix.map_injective (Int.cast_injective (α := ℝ))
theorem w613836 : φ (J (Fin g) ℤ) = J (Fin g) ℝ := by
  ext (i | i) (j | j) <;> simp [Matrix.J, Matrix.one_apply]
theorem m768693 (γ : w467740 g) : γ.1 * γ⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel γ)
theorem v825352 (γ : w467740 g) : γ⁻¹.1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)

theorem w379283 {n : Type} [Fintype n] [DecidableEq n] {P Q z : Matrix n n ℝ} (hP : P.PosDef) (hQ : Q.PosDef) (h : z ≠ 0) :
    0 < (zᵀ * P * z * Q).trace := by
  open scoped Kronecker in
  have := (hP.kronecker hQ).dotProduct_mulVec_pos (x := fun p => z p.1 p.2) fun e => h (Matrix.ext fun i j => congrFun e (i, j))
  have hs : ∀ i j, Q j i = Q i j := fun i j => by simpa using hQ.isHermitian.apply i j
  refine this.trans_eq ?_
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc P, trace, star_trivial, dotProduct, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => congrArg (z i j * ·) ?_
  simp only [mulVec, dotProduct, Fintype.sum_prod_type_right, Matrix.mul_apply, kroneckerMap_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by rw [hs j b]; ring

theorem w773239 (l1 : v804937) {τ : w300491 g} (hτ : τ ∈ w499241 g) {z : v460876 g ℝ} (h : z * w040329 τ = w040329 τ * z) (h0 : z ≠ 0) :
    0 < -(zᵀ * J (Fin g) ℝ * z * J (Fin g) ℝ).trace := by
  obtain ⟨a1, -, a3, -⟩ := (l1 g).1 τ hτ
  have := w379283 a3 a3.inv h0
  have w513829 := J_squared (Fin g) ℝ
  rwa [Matrix.inv_eq_right_inv (B := -(w040329 τ * J (Fin g) ℝ)) (by
    unfold w814766; linear_combination (norm := noncomm_ring) J (Fin g) ℝ * a1 * J (Fin g) ℝ - w513829),
    show zᵀ * w814766 τ * z * -(w040329 τ * J (Fin g) ℝ) = -(zᵀ * J (Fin g) ℝ * z * J (Fin g) ℝ) by
      unfold w814766
      linear_combination (norm := noncomm_ring) zᵀ * J (Fin g) ℝ * w040329 τ * h * J (Fin g) ℝ
        + zᵀ * J (Fin g) ℝ * a1 * z * J (Fin g) ℝ, trace_neg] at this

theorem v062926 (l1 : v804937) (w085608 : w230523.w042989) {𝔥 : Lie g} {τ : w300491 g} (h : w668408 𝔥 τ) {γ : w467740 g} (h4 : w217070 4 γ.1 1) (hn : w536022 𝔥 (w041377 γ)) (z : v460876 g ℤ)
    (hz : ∀ a ∈ 𝔥, φ z * ψ a = ψ a * φ z) : z * γ.1 = γ.1 * z := by
  have e1 : φ γ⁻¹.1 * φ γ.1 = 1 := by rw [← map_mul, v825352, map_one]
  have e2 : φ γ.1 * φ γ⁻¹.1 = 1 := by rw [← map_mul, m768693, map_one]
  let A : AddSubgroup (v460876 g ℤ) :=
    { carrier := {z | ∀ a ∈ 𝔥, φ z * ψ a = ψ a * φ z}
      add_mem' := fun a b τ h => by rw [map_add, add_mul, mul_add, a τ h, b τ h]
      zero_mem' := fun τ _ => by rw [map_zero, zero_mul, mul_zero]
      neg_mem' := fun a τ h => by rw [map_neg, neg_mul, mul_neg, a τ h] }
  have st : ∀ z ∈ A, γ⁻¹.1 * z * γ.1 ∈ A := fun z hz a ha => by
    obtain ⟨b, hb, e⟩ := hn a ha
    have e' : φ γ.1 * ψ a = ψ b * φ γ.1 := e
    have a1 := hz b hb
    rw [map_mul, map_mul]
    linear_combination (norm := noncomm_ring) φ γ⁻¹.1 * φ z * e' + φ γ⁻¹.1 * a1 * φ γ.1
      - φ γ⁻¹.1 * e' * φ γ⁻¹.1 * φ z * φ γ.1 - φ γ⁻¹.1 * ψ b * e2 * φ z * φ γ.1 + e1 * (ψ a * φ γ⁻¹.1 * φ z * φ γ.1)
  let B : A →+ A →+ ℤ := AddMonoidHom.mk' (fun x => AddMonoidHom.mk'
    (fun y => -(x.1ᵀ * J (Fin g) ℤ * y.1 * J (Fin g) ℤ).trace) fun a b => by
      rw [AddSubgroup.coe_add, mul_add, add_mul, trace_add, neg_add])
    fun a b => AddMonoidHom.ext fun y => by
      show -((a.1 + b.1)ᵀ * _ * _ * _).trace = -(a.1ᵀ * _ * _ * _).trace + -(b.1ᵀ * _ * _ * _).trace
      rw [transpose_add, add_mul, add_mul, add_mul, trace_add, neg_add]
  have hB : ∀ x y, B x y = -(x.1ᵀ * J (Fin g) ℤ * y.1 * J (Fin g) ℤ).trace := fun _ _ => rfl
  have key := w085608 A B (fun z => ⟨_, st z.1 z.2⟩) (fun a b => ?_) (fun a ha => ?_) (fun a b => ?_) (fun a => ?_) ⟨z, hz⟩
  · have := congrArg (γ.1 * ·) (congrArg Subtype.val key)
    simpa only [← mul_assoc, m768693, one_mul] using this
  · rw [hB, hB, ← trace_transpose]
    simp only [transpose_mul, transpose_transpose, J_transpose, neg_mul, mul_neg, neg_neg]
    rw [trace_mul_comm]
    simp only [mul_assoc]
  · have c : φ a.1 * w040329 τ = w040329 τ * φ a.1 := sub_eq_zero.1 ((Submodule.span_le
      (p := LinearMap.ker (LinearMap.mulLeft ℝ (φ a.1) - LinearMap.mulRight ℝ (φ a.1)))).2
      (by rintro _ ⟨b, hb, rfl⟩; exact sub_eq_zero.2 (a.2 b hb)) h.2.2)
    have := w773239 l1 h.1 c fun e => ha (Subtype.ext (w498961 (e.trans (map_zero φ).symm)))
    rw [← w613836, show (φ a.1)ᵀ = φ a.1ᵀ from rfl, ← map_mul, ← map_mul, ← map_mul] at this
    have e : (φ (a.1ᵀ * J (Fin g) ℤ * a.1 * J (Fin g) ℤ)).trace = ((a.1ᵀ * J (Fin g) ℤ * a.1 * J (Fin g) ℤ).trace : ℤ) :=
      (AddMonoidHom.map_trace (Int.castRingHom ℝ) _).symm
    rw [e] at this
    rw [hB]
    exact_mod_cast this
  · have s1 := SymplecticGroup.mem_iff'.1 γ⁻¹.2
    have s2 := SymplecticGroup.mem_iff.1 γ.2
    rw [hB, hB, show (γ⁻¹.1 * a.1 * γ.1)ᵀ * J (Fin g) ℤ * (γ⁻¹.1 * b.1 * γ.1) * J (Fin g) ℤ =
      γ.1ᵀ * (a.1ᵀ * (γ⁻¹.1ᵀ * J (Fin g) ℤ * γ⁻¹.1) * b.1 * (γ.1 * J (Fin g) ℤ)) by
        simp only [transpose_mul, mul_assoc], s1, trace_mul_comm, mul_assoc _ (γ.1 * _), s2]
  · choose w hw using h4
    have e : γ.1 - 1 = 4 • Matrix.of w := Matrix.ext fun i j => (hw i j).trans (nsmul_eq_mul 4 _).symm
    have w694113 : γ⁻¹.1 * a.1 * γ.1 - a.1 = 4 • (γ⁻¹.1 * (a.1 * Matrix.of w - Matrix.of w * a.1)) := by
      rw [← mul_smul_comm, smul_sub, ← mul_smul_comm, ← smul_mul_assoc, ← e]
      linear_combination (norm := noncomm_ring) v825352 γ * a.1
    refine ⟨⟨_, fun b hb => ?_⟩, Subtype.ext w694113⟩
    have := A.sub_mem (st a.1 a.2) a.2 b hb
    rw [w694113, map_nsmul, smul_mul_assoc, mul_smul_comm] at this
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ] at this
    exact smul_right_injective _ (by norm_num) this

section
variable (l : ℝ →ₗ[ℚ] ℚ)
theorem w990178 (a : v460876 g ℚ) (y : v460876 g ℝ) : (ψ a * y).map l = a * y.map l := by
  ext i j
  simp [Matrix.mul_apply, ← Rat.smul_def]
theorem w484823 (a : v460876 g ℚ) (y : v460876 g ℝ) : (y * ψ a).map l = y.map l * a := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm, mul_comm (l _)]
  exact (congrArg l (Rat.smul_def _ _).symm).trans (map_smul l _ _)
end
theorem w998503 {y z : v460876 g ℝ} (h : ∀ l : ℝ →ₗ[ℚ] ℚ, y.map l = z.map l) : y = z := Matrix.ext fun i j =>
  sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun l => by
    rw [map_sub, sub_eq_zero]; exact congrFun (congrFun (h l) i) j)
theorem w004446 {ι : Type} [Finite ι] (x : ι → v460876 g ℚ) : ∃ d : ℕ, 0 < d ∧ ∀ i, ∃ z, v886128 z = (d : ℚ) • x i := by
  haveI := Fintype.ofFinite ι
  refine ⟨∏ p : ι × w613553 g × w613553 g, (x p.1 p.2.1 p.2.2).den, Finset.prod_pos fun _ _ => Rat.den_pos _, fun i => ?_⟩
  choose c hc using fun a b => Finset.dvd_prod_of_mem (fun p : ι × w613553 g × w613553 g => (x p.1 p.2.1 p.2.2).den)
    (Finset.mem_univ (i, a, b))
  refine ⟨Matrix.of fun a b => c a b * (x i a b).num, Matrix.ext fun a b => ?_⟩
  rw [hc a b, Matrix.smul_apply, smul_eq_mul, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, mul_comm]
  simp [v886128]
theorem w023991 (z : v460876 g ℤ) : ψ (v886128 z) = φ z := by ext i j; simp [v886128]
theorem w780582 (q : ℚ) (a : v460876 g ℚ) : ψ (q • a) = q • ψ a := by ext i j; simp [Rat.smul_def]

theorem w765667 (w239942 : v804937) (w085608 : w230523.w042989) : v805736.w437506 := by
  classical
  intro g 𝔥 τ h u hu hn
  have hd : IsUnit u.det := SymplecticGroup.symplectic_det hu
  have u1 := mul_nonsing_inv u hd
  have w780697 := nonsing_inv_mul u hd
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero (α := ℝ))
  have l1 : (1 : v460876 g ℝ).map l = 1 := Matrix.map_one _ (map_zero l) hl
  let F : v460876 g ℚ →ₗ[ℚ] v460876 g ℚ :=
    { toFun := fun y => (u * ψ y * u⁻¹).map l
      map_add' := fun a b => by rw [map_add, mul_add, add_mul, Matrix.map_add _ (map_add l)]
      map_smul' := fun q a => by rw [w780582, mul_smul_comm, smul_mul_assoc, Matrix.map_smul _ _ (map_smul l q)]; rfl }
  obtain ⟨d, d0, hd'⟩ := w004446 fun p : w613553 g × w613553 g => F (single p.1 p.2 1)
  choose e he using hd'
  refine ⟨4 * d, by positivity, fun δ hδ w227763 => ?_⟩
  have c1 : ∀ z : v460876 g ℝ, (∀ a ∈ 𝔥, z * ψ a = ψ a * z) → z * ψ (v886128 δ.1) = ψ (v886128 δ.1) * z := fun z hz => w998503 fun m => by
    obtain ⟨D, w109557, hD⟩ := w004446 fun _ : Unit => z.map m
    obtain ⟨x, hx⟩ := hD ()
    have a1 := v062926 w239942 w085608 h (fun i j => (Int.natCast_dvd_natCast.2 (dvd_mul_right 4 d)).trans (hδ i j)) w227763 x fun a ha => by
      rw [← w023991, ← map_mul, ← map_mul, hx, smul_mul_assoc, mul_smul_comm, ← w990178, ← w484823, hz a ha]
    have a2 := congrArg (Int.castRingHom ℚ).mapMatrix a1
    rw [map_mul, map_mul] at a2
    have a3 : v886128 x * v886128 δ.1 = v886128 δ.1 * v886128 x := a2
    rw [hx, smul_mul_assoc, mul_smul_comm] at a3
    rw [w990178, w484823]
    exact smul_right_injective _ (Nat.cast_ne_zero.2 w109557.ne') a3
  have c2 : u * ψ (v886128 δ.1) = ψ (F (v886128 δ.1)) * u := w998503 fun m => by
    have a1 := c1 (u⁻¹ * ψ (u.map m)) fun a ha => by
      obtain ⟨b, -, e⟩ := hn a ha
      have e' : u * ψ a = ψ b * u := e
      have e2 : ψ (u.map m) * ψ a = ψ b * ψ (u.map m) := by rw [← map_mul, ← map_mul, ← w990178, ← w484823, e']
      linear_combination (norm := noncomm_ring) u⁻¹ * e2 - u⁻¹ * e' * u⁻¹ * ψ (u.map m)
        - u⁻¹ * ψ b * u1 * ψ (u.map m) + w780697 * (ψ a * u⁻¹ * ψ (u.map m))
    have a2 : 1 * ψ (u.map m * v886128 δ.1) = u * ψ (v886128 δ.1) * u⁻¹ * ψ (u.map m) := by
      rw [map_mul]
      linear_combination (norm := noncomm_ring) u * a1 - u1 * (ψ (u.map m) * ψ (v886128 δ.1))
    have a3 := congrArg (·.map l) a2
    simp only [w484823, l1] at a3
    rw [w990178, w484823, ← one_mul (u.map m * _)]
    exact a3
  choose w hw using hδ
  have w915672 : F (v886128 δ.1) = v886128 (1 + ∑ p : w613553 g × w613553 g, (4 * w p.1 p.2) • e p) := by
    have a1 : v886128 δ.1 = 1 + ∑ p : w613553 g × w613553 g, (4 * w p.1 p.2) • (d : ℚ) • single p.1 p.2 (1 : ℚ) := by
      rw [← sub_eq_iff_eq_add', matrix_eq_sum_single (v886128 δ.1 - 1), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have := congrArg (Int.cast : ℤ → ℚ) (hw i j)
      rw [smul_single, smul_single]
      refine congrArg _ (Eq.trans ?_ (this.trans ?_))
      · simp [v886128, Matrix.one_apply]
      · simp only [zsmul_eq_mul, smul_eq_mul]
        push_cast
        ring
    have a2 : F 1 = 1 := by
      change (u * ψ 1 * u⁻¹).map l = 1
      rw [map_one, mul_one, u1, l1]
    rw [a1, map_add, map_sum, a2]
    refine Eq.symm ((map_add (Int.castRingHom ℚ).mapMatrix _ _).trans ?_)
    rw [map_one, map_sum]
    exact congrArg _ (Finset.sum_congr rfl fun p _ => by rw [map_zsmul, map_zsmul, map_smul, ← he]; rfl)
  rw [w915672, w023991, w023991] at c2
  generalize 1 + ∑ p : w613553 g × w613553 g, (4 * w p.1 p.2) • e p = x at c2
  refine ⟨⟨x, SymplecticGroup.mem_iff.2 (w498961 ?_)⟩, c2⟩
  have s1 := SymplecticGroup.mem_iff.1 hu
  have s2 := congrArg φ (SymplecticGroup.mem_iff.1 δ.2)
  have w624511 := congrArg transpose c2
  rw [transpose_mul, transpose_mul] at w624511
  rw [map_mul, map_mul, w613836, show φ δ.1ᵀ = (φ δ.1)ᵀ from rfl] at s2
  rw [map_mul, map_mul, w613836, show φ xᵀ = (φ x)ᵀ from rfl]
  linear_combination (norm := noncomm_ring) -(φ x * s1 * (φ x)ᵀ) - c2 * (J (Fin g) ℝ * uᵀ * (φ x)ᵀ)
    - u * φ δ.1 * J (Fin g) ℝ * w624511 + u * s2 * uᵀ + s1
end v805736.w437506
