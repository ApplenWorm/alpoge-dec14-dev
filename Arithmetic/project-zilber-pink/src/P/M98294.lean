import P.M73067
import P.M85262
import P.M99357
import P.M57893
import P.M29272

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w209888.w417231
open Matrix Metric Polynomial w581521.L
open w581521.w692049 (w277309 w962158)
open w581521.w926680 (w871141)
variable {D : w063846} {V : w508236 D.n} {y : w295602 D.n ℝ} {N N' : ℕ} {α α' : w427199 D.n ℚ}

theorem w418333 {n : ℕ} (A B : w427199 n ℤ) : w277309 (A * B) = w277309 A * w277309 B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem w709852 (α β : w427199 D.n ℚ) : w871141 (α * β) = w871141 α * w871141 β := Matrix.map_mul (f := Rat.castHom ℂ)
variable (D) in
structure w833697 (N : ℕ) (α : w427199 D.n ℚ) : Prop where
  hom : D.Hom D α
  det : α.det ≠ 0
  int : 0 < N ∧ ∃ A, w277309 A = (N : ℚ) • α
theorem w833697.mul (h : w833697 D N α) (h' : w833697 D N' α') : w833697 D (N * N') (α * α') := by
  obtain ⟨a, A, e⟩ := h.int
  obtain ⟨a', A', e'⟩ := h'.int
  refine ⟨⟨w954675.mul h.hom.1 h'.hom.1, fun y hy => ?_⟩, (det_mul _ _).trans_ne (mul_ne_zero h.det h'.det), mul_pos a a', A * A', ?_⟩
  · show w343542 (α * α') *ᵥ y ∈ D.X
    rw [w932100, ← mulVec_mulVec]
    exact h.hom.2 _ (h'.hom.2 y hy)
  · rw [w418333, e, e', smul_mul_smul_comm, Nat.cast_mul]
theorem w833697.w430843 {γ : w473129 D.n} (h : w323984 D.L D.y₀ γ) : w833697 D 1 (w430843 γ) :=
  ⟨⟨w787498 h, fun y hy => (congrFun (v286093.w555126 γ) y).symm ▸ v286093.w688049 h hy⟩, (isUnit_det_of_right_inverse (w619373 (R := ℚ) γ).1).ne_zero,
    one_pos, γ.1, by rw [Nat.cast_one, one_smul]; rfl⟩
theorem w833697.w807418 (h : w833697 D N α) : w962158 ((w825663 D.L ℤ).det.natAbs ^ 2 * N) α := by
  obtain ⟨a, A, e⟩ := h.int
  have w450000 : ((w825663 D.L ℤ).det : ℚ) ≠ 0 := (Int.cast_det _).trans_ne (w084195 (R := ℚ) D.mem)
  have w846178 : ∀ (k : ℤ) (M : w427199 D.n ℤ), w277309 (k • M) = (k : ℚ) • w277309 M := fun k M => Matrix.ext fun i j => Int.cast_mul _ _
  have u := mul_nonsing_inv α h.det.isUnit
  have w456038 : αᵀ * w277309 (w825663 D.L ℤ) = w277309 (w825663 D.L ℤ) * α⁻¹ := by
    have : αᵀ * w277309 (w825663 D.L ℤ) * α = w277309 (w825663 D.L ℤ) := w954675.w825663 h.hom.1 u
    rw [← mul_one (αᵀ * _), ← u, ← mul_assoc, this]
  have w475049 : w277309 (w825663 D.L ℤ).adjugate * w277309 (w825663 D.L ℤ) = ((w825663 D.L ℤ).det : ℚ) • 1 := by
    rw [← w418333, adjugate_mul, w846178]; exact congrArg _ (Matrix.map_one _ Int.cast_zero Int.cast_one)
  have w303567 : w277309 Aᵀ = (N : ℚ) • αᵀ := congrArg transpose e
  have c : (((w825663 D.L ℤ).det.natAbs ^ 2 * N : ℕ) : ℚ) = (w825663 D.L ℤ).det * ((w825663 D.L ℤ).det * N) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, sq, mul_assoc]
  refine ⟨mul_pos (pow_pos (Int.natAbs_pos.2 (Int.cast_ne_zero.1 w450000)) 2) a, h.det, (w825663 D.L ℤ).det • (w825663 D.L ℤ).det • A,
    (w825663 D.L ℤ).det • ((w825663 D.L ℤ).adjugate * (Aᵀ * w825663 D.L ℤ)), ?_, ?_⟩
  · rw [w846178, w846178, e, c, mul_smul, mul_smul]
  · rw [w846178, w418333, w418333, w303567, smul_mul_assoc, w456038, mul_smul_comm, ← mul_assoc, w475049, smul_mul_assoc, one_mul, c, mul_smul, mul_smul,
      smul_comm (N : ℚ)]

theorem v959090 (o : D.w496948 V y) {a : w295602 D.n ℚ} (ha : a ∈ V) (h : α ∈ Algebra.adjoin ℚ {ad D.L ℚ a})
    (f : ∀ b, ad D.L ℚ a *ᵥ b = 0 → α *ᵥ b = b) {x : w295602 D.n ℝ} (hx : x - y ∈ w398963 V) : w343542 α *ᵥ x - y ∈ w398963 V := by
  rcases eq_or_ne a 0 with rfl | a0
  · rw [show α = 1 from ext_iff_mulVec.2 fun b => (f b (by rw [w611040, zero_mulVec])).trans (one_mulVec b).symm, w261683, one_mulVec]
    exact hx
  have st : ∀ v ∈ w398963 V, w343542 (ad D.L ℚ a) *ᵥ v ∈ w398963 V := fun v w573381 => by rw [← w691207]; exact w383338 o.2.1 _ (w663332 ha) v w573381
  have s0 : w343542 (ad D.L ℚ a) *ᵥ x ∈ w398963 V := by
    rw [← sub_add_cancel x y, mulVec_add]
    refine add_mem (st _ hx) ?_
    rw [← w691207, w605519]
    exact neg_mem (o.2.2 a ha)
  have k : ∃ c : ℚ, α *ᵥ a = c • a ∧ w343542 α *ᵥ x - (c : ℝ) • x ∈ w398963 V ∧ ∀ v ∈ w398963 V, w343542 α *ᵥ v ∈ w398963 V := by
    clear f
    induction h using Algebra.adjoin_induction with
    | mem β m =>
      obtain rfl := Set.mem_singleton_iff.1 m
      exact ⟨0, (w567354 a).trans (zero_smul _ _).symm, by rwa [Rat.cast_zero, zero_smul, sub_zero], st⟩
    | algebraMap r =>
      have e : ∀ v : w295602 D.n ℝ, w343542 (algebraMap ℚ (w427199 D.n ℚ) r) *ᵥ v = (r : ℝ) • v := fun v => by
        rw [algebraMap_eq_diagonal, w343542, diagonal_map Rat.cast_zero]
        exact funext fun i => mulVec_diagonal _ _ _
      exact ⟨r, by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec], by rw [e, sub_self]; exact zero_mem _,
        fun v w573381 => by rw [e]; exact Submodule.smul_mem _ _ w573381⟩
    | add β β' _ _ i i' =>
      obtain ⟨c, c1, c2, w915672⟩ := i
      obtain ⟨d, d1, d2, d3⟩ := i'
      have e : w343542 (β + β') = w343542 β + w343542 β' := Matrix.ext fun _ _ => Rat.cast_add _ _
      refine ⟨c + d, by rw [add_mulVec, c1, d1, add_smul], ?_, fun v w573381 => by rw [e, add_mulVec]; exact add_mem (w915672 v w573381) (d3 v w573381)⟩
      rw [e, add_mulVec, Rat.cast_add, add_smul, add_sub_add_comm]
      exact add_mem c2 d2
    | mul β β' _ _ i i' =>
      obtain ⟨c, c1, c2, w915672⟩ := i
      obtain ⟨d, d1, d2, d3⟩ := i'
      refine ⟨d * c, by rw [← mulVec_mulVec, d1, mulVec_smul, c1, mul_smul], ?_,
        fun v w573381 => by rw [w932100, ← mulVec_mulVec]; exact w915672 _ (d3 v w573381)⟩
      have := add_mem (w915672 _ d2) (Submodule.smul_mem _ (d : ℝ) c2)
      rwa [mulVec_sub, mulVec_smul, smul_sub, sub_add_sub_cancel, mulVec_mulVec, ← w932100, smul_smul, ← Rat.cast_mul] at this
  obtain ⟨c, c1, c2, -⟩ := k
  obtain rfl : 1 = c := smul_left_injective ℚ a0 ((one_smul _ _).trans ((f a (w567354 a)).symm.trans c1))
  rw [Rat.cast_one, one_smul] at c2
  rw [← sub_add_sub_cancel _ x]
  exact add_mem c2 hx

end w581521.w209888.w417231
