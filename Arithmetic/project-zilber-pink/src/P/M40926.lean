import P.M06622

set_option autoImplicit false
noncomputable section
namespace w581521.w569026.v747052
open Matrix Finset Pointwise
variable {m a b : ℕ} {T : ℝ} {x y : M m ℝ}
def w488775 (T : ℝ) (k : ℕ) (x : M m ℝ) : Prop := ∀ i j, |x i j| ≤ T ^ k
section
variable (h : 2 ≤ T)
include h
theorem w968726 (n : ℕ) : n ≤ T ^ n := (by exact_mod_cast Nat.lt_two_pow_self.le : (n : ℝ) ≤ 2 ^ n).trans (pow_le_pow_left₀ two_pos.le h n)
theorem w487574 (l : a ≤ b) : T ^ a ≤ T ^ b := pow_le_pow_right₀ (one_le_two.trans h) l
theorem w130187 {n : ℕ} {f : Fin n → ℝ} (k : ∀ i, |f i| ≤ T ^ a) : |∑ i, f i| ≤ T ^ (a + n) :=
  (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun i _ => k i).trans (by
    rw [card_fin, nsmul_eq_mul, pow_add, mul_comm]
    exact mul_le_mul_of_nonneg_left (w968726 h n) (pow_nonneg (two_pos.le.trans h) _)))
theorem w682903 {u v : ℝ} (p : |u| ≤ T ^ a) (q : |v| ≤ T ^ b) : |u * v| ≤ T ^ (a + b) :=
  abs_mul u v ▸ pow_add T a b ▸ mul_le_mul p q (abs_nonneg _) (pow_nonneg (two_pos.le.trans h) _)
theorem w488775.mul (p : w488775 T a x) (q : w488775 T b y) : w488775 T (a + b + m) (x * y) := fun i j => w130187 h fun k => w682903 h (p i k) (q k j)
theorem w488775.mono (p : w488775 T a x) (l : a ≤ b) : w488775 T b x := fun i j => (p i j).trans (w487574 h l)
theorem w488775.v078602 {n : ℕ} {f : Fin n → M m ℝ} (p : ∀ i, w488775 T a (f i)) : w488775 T (a + n) (∑ i, f i) := fun i j =>
  Matrix.sum_apply i j univ f ▸ w130187 h fun k => p k i j
theorem w488775.det (p : w488775 T a x) : |x.det| ≤ T ^ (m.factorial + a * m) := (det_le (abv := .abs) p).trans (by
  rw [Fintype.card_fin, nsmul_eq_mul, pow_add, pow_mul]
  exact mul_le_mul_of_nonneg_right (w968726 h _) (by positivity))
end
theorem w812610 (A : M m ℤ) : (w041377 A).trace = (A.trace : ℤ) := by simp [w041377, trace]

structure w689164 (𝒜 : Set (M m ℝ)) (Λ : Submodule ℤ (M m ℝ)) (π : M m ℝ → M m ℝ) (T : ℝ) (c : ℕ) {N : ℕ} (w w' : Fin N → M m ℝ) (Δ : ℤ) :
    Prop where
  le : N ≤ c ∧ Δ ≠ 0 ∧ |(Δ : ℝ)| ≤ T ^ c
  mem : ∀ i, w i ∈ Λ ∧ w' i ∈ Λ ∧ w488775 T c (π (w i)) ∧ w488775 T c (π (w' i)) ∧ (w i * w' i).trace = Δ
  eq : ∀ x ∈ 𝒜, Δ • x = ∑ i, (x * w' i).trace • w i ∧ Δ • x = ∑ i, (x * w i).trace • w' i
theorem w395860 (m : ℕ) : ∃ c, ∀ (s : Set (M m ℝ)) (π : M m ℝ →ₐ[ℝ] M m ℝ) (T : ℝ), 2 ≤ T → 1 ∈ s → (∀ x, (π x).trace = x.trace) →
    (∀ x ∈ s, x ∈ w041377.range ∧ w488775 T 1 (π x)) → (∀ x ∈ Algebra.adjoin ℝ s, (∀ y ∈ Algebra.adjoin ℝ s, (x * y).trace = 0) → x = 0) →
    ∃ N w w' Δ, w689164 (N := N) (Algebra.adjoin ℝ s) (Submodule.span ℤ s ^ (m * m + 1)) π T c w w' Δ := by
  obtain ⟨k, hk⟩ : ∃ k, k = (1 + m) * (m * m + 1) := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = (m * m).factorial + (k + k + m + m) * (m * m) := ⟨_, rfl⟩
  refine ⟨l + k + m * m, fun s π T h o tr b nd => ?_⟩
  have w097175 : Monotone fun j => Submodule.span ℝ (s ^ j) := fun i j l => Submodule.span_mono (Set.pow_subset_pow_right o l)
  have fr : ∀ V : Submodule ℝ (M m ℝ), Module.finrank ℝ V ≤ m * m := fun V => V.finrank_le.trans_eq (by simp [Module.finrank_matrix])
  have wd : ∀ j, ∀ x ∈ s ^ j, x ∈ Algebra.adjoin ℝ s ∧ x ∈ w041377.range ∧ w488775 T ((1 + m) * j) (π x) := fun j => by
    induction j with
    | zero =>
      rintro _ rfl
      exact ⟨one_mem _, one_mem _, fun i j => by rw [map_one, one_apply]; split_ifs <;> simp⟩
    | succ j ih =>
      rintro _ ⟨x, u, y, v, rfl⟩
      exact ⟨mul_mem (ih x u).1 (Algebra.subset_adjoin v), mul_mem (ih x u).2.1 (b y v).1,
        map_mul π x y ▸ ((ih x u).2.2.mul h (b y v).2).mono h (by grind)⟩
  have top : ∀ x ∈ Algebra.adjoin ℝ s, x ∈ Submodule.span ℝ (s ^ (m * m + 1)) := by
    obtain ⟨j, l, e⟩ : ∃ j < m * m + 1, Submodule.span ℝ (s ^ j) = Submodule.span ℝ (s ^ (j + 1)) := by
      by_contra! n
      have : ∀ j ≤ m * m + 1, j ≤ Module.finrank ℝ (Submodule.span ℝ (s ^ j)) := fun j => j.rec (fun _ => Nat.zero_le _)
        fun j ih l => (ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt ((w097175 j.le_succ).lt_of_ne (n j l)))
      exact absurd ((this _ le_rfl).trans (fr _)) (by omega)
    refine fun x u => w097175 l.le ((Algebra.adjoin_eq_span ℝ s).le.trans (Submodule.span_le.2 fun x u => ?_) u)
    induction u using Submonoid.closure_induction_right with
    | one => exact w097175 j.zero_le (Submodule.subset_span rfl)
    | mul_right x _ y v ih =>
      refine e.ge ?_
      rw [pow_succ, ← Submodule.span_mul_span]
      exact Submodule.mul_mem_mul ih (Submodule.subset_span v)
  obtain ⟨w, w247127, w187560, w850106⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (s ^ (m * m + 1))
  have w966260 := fr (Submodule.span ℝ (s ^ (m * m + 1)))
  rw [← w187560] at top
  clear w187560
  generalize Module.finrank ℝ (Submodule.span ℝ (s ^ (m * m + 1))) = N at w w247127 w850106 w966260 top
  choose W hW using fun i => (wd _ _ (w247127 i)).2.1
  obtain ⟨G, hG⟩ : ∃ G : M N ℤ, ∀ i j, (w i * w j).trace = w041377 G i j :=
    ⟨of fun i j => (W i * W j).trace, fun i j => by rw [← hW, ← hW, ← map_mul, w812610]; rfl⟩
  have w419095 : (w041377 G)ᵀ = w041377 G := Matrix.ext fun i j => by rw [transpose_apply, ← hG, ← hG, trace_mul_comm]
  have w747348 : ∀ i, w488775 T k (π (w i)) := fun i => hk ▸ (wd _ _ (w247127 i)).2.2
  have w583709 : w488775 T (k + k + m + m) (w041377 G) := fun i j => by
    rw [← hG, ← tr, map_mul]
    exact w130187 h fun p => (w747348 i).mul h (w747348 j) p p
  have w462446 : ∀ x : M N ℝ, w488775 T (k + k + m + m) x → |x.det| ≤ T ^ l := fun x u =>
    (u.det h).trans (w487574 h (hl ▸ add_le_add (Nat.factorial_le w966260) (Nat.mul_le_mul_left _ w966260)))
  have d : (G.det : ℝ) = (w041377 G).det := (Int.castRingHom ℝ).map_det G
  have ad : ∀ i j, (G.adjugate i j : ℝ) = (w041377 G).adjugate i j := congrFun₂ ((Int.castRingHom ℝ).map_adjugate G)
  have t1 : ∀ (c : Fin N → ℝ) j, ((∑ i, c i • w i) * w j).trace = (c ᵥ* w041377 G) j := fun c j => by
    simp [sum_mul, hG, vecMul, dotProduct]
  have t2 : ∀ (x : M m ℝ) i, (x * ∑ j, G.adjugate i j • w j).trace = ((w041377 G).adjugate *ᵥ fun j => (x * w j).trace) i := fun x i => by
    simp only [mul_sum, mul_smul_comm, trace_sum, trace_smul, zsmul_eq_mul (_ : ℝ), ad]
    rfl
  have w383109 : ∀ i, w i ∈ Submodule.span ℤ s ^ (m * m + 1) := fun i => Submodule.span_pow (R := ℤ) s _ ▸ Submodule.subset_span (w247127 i)
  refine ⟨N, w, fun i => ∑ j, G.adjugate i j • w j, G.det, ⟨by omega, fun z => ?_, d ▸ (w462446 _ w583709).trans (w487574 h (by omega))⟩,
    fun i => ⟨w383109 i, sum_mem fun j _ => Submodule.smul_mem _ _ (w383109 j), (w747348 i).mono h (by omega), ?_, ?_⟩, fun x u => ?_⟩
  · obtain ⟨c, c0, e⟩ := exists_vecMul_eq_zero_iff.2 (d.symm.trans (Int.cast_eq_zero.2 z))
    refine c0 (funext (Fintype.linearIndependent_iff.1 w850106 c (nd _ (sum_mem fun i _ => Subalgebra.smul_mem _ (wd _ _ (w247127 i)).1 _)
      fun y u => ?_)))
    obtain ⟨c', rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (top y u)
    simp [mul_sum, t1, e]
  · rw [map_sum]
    refine (w488775.v078602 (a := l + k) h fun j p q => ?_).mono h (by omega)
    rw [map_zsmul, Matrix.smul_apply, zsmul_eq_mul, ad, adjugate_apply]
    refine w682903 h (w462446 _ fun u v => ?_) (w747348 j p q)
    rw [updateRow_apply, Pi.single_apply]
    split_ifs
    exacts [abs_one.trans_le (one_le_pow₀ (one_le_two.trans h)), abs_zero.trans_le (by positivity), w583709 u v]
  · simp only [t2, hG, d]
    exact (congrFun₂ ((congrArg _ w419095).trans (adjugate_mul _)) i i).trans (by simp)
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (top x u)
  simp only [t2, t1]
  simp only [← Int.cast_smul_eq_zsmul ℝ, d, ad, smul_sum, smul_smul]
  refine ⟨sum_congr rfl fun i _ => ?_, Eq.trans (sum_congr rfl fun i _ => ?_) sum_comm⟩
  · rw [show (fun j => (c ᵥ* w041377 G) j) = w041377 G *ᵥ c by rw [← vecMul_transpose, w419095], mulVec_mulVec, adjugate_mul]
    simp [smul_mulVec]
  · rw [← sum_smul]
    exact congrArg (· • w i) ((congrFun (vecMul_vecMul c (w041377 G) (w041377 G).adjugate) i).trans (by simp [mul_adjugate, vecMul_smul])).symm

def w391106 {G G' : M m ℝ} (h : G' * G = 1) : M m ℝ →ₐ[ℝ] M m ℝ :=
  .ofLinearMap (LinearMap.mulRight ℝ G' ∘ₗ LinearMap.mulLeft ℝ G) ((congrArg (· * G') (mul_one G)).trans (mul_eq_one_comm.1 h))
    fun x y => by simp [mul_assoc, ← mul_assoc G' G, h]
theorem w857491 {s : Set (M m ℝ)} (f : M m ℝ →ₐ[ℝ] M m ℝ) (q r : ℕ) (h : ∀ x ∈ s, ∃ y ∈ Submodule.span ℤ s, q • f x = x + r • y) {j : ℕ}
    (w087246 : q = 1 ∨ r = 1) (u : x ∈ Submodule.span ℤ s ^ j) : ∃ y ∈ Submodule.span ℤ s ^ j, q ^ j • f x = x + r • y := by
  induction u using Submodule.pow_induction_on_left' with
  | algebraMap t => exact ⟨0, zero_mem _, by simp⟩
  | add x y i _ _ a b =>
    obtain ⟨⟨u, a, a'⟩, v, b, b'⟩ := And.intro a b
    exact ⟨u + v, add_mem a b, by rw [map_add, smul_add, a', b']; module⟩
  | mem_mul x a i y b c =>
    obtain ⟨u, a1, a'⟩ : ∃ y ∈ Submodule.span ℤ s, q • f x = x + r • y := Submodule.span_induction h ⟨0, zero_mem _, by simp⟩
      (fun x y _ _ ⟨u, a, a'⟩ ⟨v, b, b'⟩ => ⟨u + v, add_mem a b, by rw [map_add, smul_add, a', b']; module⟩)
      (fun t x _ ⟨u, a, a'⟩ => ⟨t • u, Submodule.smul_mem _ _ a, by rw [map_zsmul, smul_comm, a']; module⟩) a
    obtain ⟨v, c, c'⟩ := c
    refine ⟨x * v + u * y + r • (u * v), ?_, ?_⟩
    · rw [pow_succ']
      exact add_mem (add_mem (Submodule.mul_mem_mul a c) (Submodule.mul_mem_mul a1 b)) (nsmul_mem (Submodule.mul_mem_mul a1 c) _)
    · rw [map_mul, pow_succ', ← smul_mul_smul_comm, a', c']
      simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm]
      module
theorem w647272 {s : Set (M m ℝ)} {R : Subring (M m ℝ)} (h : s ⊆ R) {j : ℕ} (u : x ∈ Submodule.span ℤ s ^ j) : x ∈ R :=
  Submodule.pow_induction_on_left _ (C := (· ∈ R)) (intCast_mem R) (fun _ _ => add_mem)
    (fun _ a _ => mul_mem (Submodule.span_le (p := R.toAddSubgroup.toIntSubmodule).2 h a)) u
theorem w007366 {P P' : M m ℝ} (i : P * P' = 1) (h : xᵀ * (Pᵀ * P) = Pᵀ * P * y) : (y * x).trace = ∑ j, ∑ i, (P * x * P') i j ^ 2 := by
  have : (P * x * P')ᵀ * (P * x * P') = P * (y * x) * P' := by
    have := congrArg (P'ᵀ * · * x * P') h
    simpa only [transpose_mul, ← mul_assoc, ← transpose_mul P P', i, transpose_one, one_mul] using this
  rw [← one_mul (y * x), ← mul_eq_one_comm.1 i, ← trace_mul_cycle, ← this]
  simp only [trace, Matrix.diag, mul_apply (M := _ᵀ), transpose_apply, sq]
theorem w814977 {P P' : M m ℝ} (i : P * P' = 1) (h : xᵀ * (Pᵀ * P) = Pᵀ * P * y) (w744651 : 0 ≤ T) (l : (y * x).trace ≤ T ^ 2) :
    w488775 T 1 (P * x * P') := fun p q => (abs_le_of_sq_le_sq (((single_le_sum (f := fun p => (P * x * P') p q ^ 2)
  (fun _ _ => sq_nonneg _) (mem_univ p)).trans (single_le_sum (f := fun q => ∑ p, (P * x * P') p q ^ 2)
    (fun _ _ => by positivity) (mem_univ q))).trans (w007366 i h ▸ l)) w744651).trans_eq (pow_one T).symm
theorem w088935 {P P' : M m ℝ} (i : P * P' = 1) (h : xᵀ * (Pᵀ * P) = Pᵀ * P * y) (w744651 : 2 ≤ T) (l : w488775 T a (P * x * P')) :
    (y * x).trace ≤ T ^ (a + a + m + m) :=
  w007366 i h ▸ le_of_abs_le (w130187 w744651 fun q => w130187 w744651 fun p => sq ((P * x * P') p q) ▸ w682903 w744651 (l p q) (l p q))
open scoped MatrixOrder in
theorem w534913 {Q : M m ℝ} (h : Q.PosDef) : ∃ P P' : M m ℝ, P * P' = 1 ∧ Q = Pᵀ * P :=
  let ⟨P, ⟨u, a⟩, b⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 h.isStrictlyPositive
  ⟨P, ↑u⁻¹, a ▸ u.mul_inv, b⟩

theorem v576431 {α P P' G G' : M m ℝ} {Λ : Submodule ℤ (M m ℝ)} {c N : ℕ} {w w' : Fin N → M m ℝ} {Δ : ℤ} (h : 2 ≤ T) (m0 : 0 < m)
    (d : w689164 {x | Commute x α} Λ (P * · * P') T c w w' Δ) (i : P * P' = 1) (j : G * G' = 1) (g : Commute G α) (dg : |G'.det| = 1)
    (int : ∀ x ∈ Λ, Commute x α ∧ x ∈ w041377.range ∧ G * x * G' ∈ w041377.range)
    (fl : ∀ z ∈ w041377.range, (∀ x, Commute x α → Commute x z) → z ≠ 0 → IsUnit z)
    (w233073 : ∀ u v : Fin m → ℤ, (∀ x, Commute x α → (fun i => (u i : ℝ)) ⬝ᵥ x *ᵥ (fun i => (v i : ℝ)) = 0) → u = 0 ∨ v = 0) :
    ∃ κ, G * κ ∈ w041377.range ∧ κ ≠ 0 ∧ (∀ x, Commute x α → Commute x κ) ∧ w488775 T (4 * c + 3 * m) (P * κ * P') := by
  have w109557 : (Δ : ℝ) ≠ 0 := Int.cast_ne_zero.2 d.le.2.1
  have w780968 : ∀ u u' : Fin N → M m ℝ, (∀ i, u i ∈ Λ ∧ u' i ∈ Λ) → (∀ x, Commute x α → Δ • x = ∑ i, (x * u' i).trace • u i ∧
      Δ • x = ∑ i, (x * u i).trace • u' i) → ∀ y x, Commute x α → Commute x (∑ i, u i * y * u' i) := fun u u' k e y x v =>
    smul_right_injective _ w109557 (by
      simp only [Int.cast_smul_eq_zsmul, mul_sum, sum_mul, smul_sum]
      refine (sum_congr rfl fun i _ => ?_).trans ((sum_comm (f := fun i j => (x * u i * u' j).trace • (u j * y * u' i))).trans
        (sum_congr rfl fun j _ => ?_))
      · rw [← mul_assoc, ← mul_assoc, ← smul_mul_assoc, ← smul_mul_assoc, (e _ (v.mul_left (int _ (k i).1).1)).1]
        simp only [sum_mul, smul_mul_assoc]
      · rw [mul_assoc, ← mul_smul_comm, (e _ ((int _ (k j).2).1.mul_left v)).2]
        simp only [mul_sum, mul_smul_comm, trace_mul_cycle x])
  have P0 : P.det ≠ 0 := (isUnit_det_of_right_inverse i).ne_zero
  obtain ⟨t, t0, e⟩ : ∃ t : ℝ, 0 < t ∧ t ^ m = |P.det| := ⟨_, Real.rpow_pos_of_pos (abs_pos.2 P0) _,
    Real.rpow_inv_natCast_pow (abs_nonneg _) m0.ne'⟩
  obtain ⟨v, v0, v1⟩ := w410811 (P := P * G') m0 (by rwa [← abs_ne_zero, det_mul, abs_mul, dg, mul_one, abs_ne_zero]) t0
    (by rw [det_mul, abs_mul, dg, mul_one, e])
  obtain ⟨u, u0, u1⟩ := w410811 (P := P'ᵀ) m0 (det_transpose P' ▸ (isUnit_det_of_left_inverse i).ne_zero) (inv_pos.2 t0) (by
    rw [inv_pow, e, det_transpose, ← abs_inv, eq_inv_of_mul_eq_one_right ((det_mul P P').symm.trans (i ▸ det_one))])
  have w382967 : w041377 (vecMulVec v u) = vecMulVec (fun i => (v i : ℝ)) fun i => (u i : ℝ) := Matrix.ext fun _ _ => Int.cast_mul _ _
  have w277002 : w488775 T 0 (P * (G' * w041377 (vecMulVec v u)) * P') := fun p q => by
    rw [← mul_assoc P, w382967, mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose, vecMulVec_apply, abs_mul, pow_zero, ← mul_inv_cancel₀ t0.ne']
    exact mul_le_mul (v1 p) (u1 q) (abs_nonneg _) t0.le
  have pm : ∀ x y, P * (x * y) * P' = P * x * P' * (P * y * P') := fun x y => by
    simp only [mul_assoc, ← mul_assoc P' P, mul_eq_one_comm.1 i, one_mul]
  by_contra! n
  replace n := fun k => by_contra fun z => n (∑ i, w i * (G' * w041377 (vecMulVec v u) * w k) * w' i) (by
    simp only [mul_sum, ← mul_assoc]
    exact sum_mem fun i _ => mul_mem (mul_mem (mul_mem (int _ (d.mem i).1).2.2 ⟨_, rfl⟩) (int _ (d.mem k).1).2.1)
      (int _ (d.mem i).2.1).2.1) z (w780968 w w' (fun i => ⟨(d.mem i).1, (d.mem i).2.1⟩) d.eq _) (by
    rw [mul_sum, sum_mul]
    refine (w488775.v078602 h fun i => ?_).mono h (add_le_add (by omega : c + (0 + c + m) + m + c + m ≤ 3 * c + 3 * m) d.le.1) |>.mono h (by omega)
    rw [pm, pm, pm]
    exact ((d.mem i).2.2.1.mul h (w277002.mul h (d.mem k).2.2.1)).mul h (d.mem i).2.2.2.1)
  have w617143 := w780968 w' w (fun i => ⟨(d.mem i).2.1, (d.mem i).1⟩) (fun x k => (d.eq x k).symm) 1
  simp only [mul_one] at w617143
  obtain ⟨ζ, w020316⟩ := fl _ (sum_mem fun i _ => mul_mem (int _ (d.mem i).2.1).2.1 (int _ (d.mem i).1).2.1) w617143 fun z => by
    have := congrArg trace z
    simp only [trace_sum, trace_mul_comm (w' _), (d.mem _).2.2.2.2, sum_const, card_fin, trace_zero, nsmul_eq_mul, mul_eq_zero, w109557,
      or_false, Nat.cast_eq_zero] at this
    subst this
    simpa [w109557] using congrFun₂ (d.eq 1 (Commute.one_left α)).1 ⟨0, m0⟩ ⟨0, m0⟩
  refine (w233073 u v fun x k => mul_left_cancel₀ w109557 ?_).elim u0 v0
  have t1 : ∀ k, (w k * (ζ * (G' * w041377 (vecMulVec v u)))).trace = 0 := fun k => by
    rw [trace_mul_comm, mul_assoc, w020316, sum_mul, trace_sum, ← trace_zero (Fin m) ℝ, ← n k, trace_sum]
    exact sum_congr rfl fun i _ => (trace_mul_cycle _ _ _).symm
  have := congrArg (fun y => (y * (ζ * (G' * w041377 (vecMulVec v u)))).trace) (d.eq (x * G * ↑ζ⁻¹) ((k.mul_left g).mul_left
    (Commute.units_inv_left (w020316 ▸ (w617143 α (.refl α)).symm)))).1
  simp only [sum_mul, smul_mul_assoc, trace_sum, trace_smul, t1, smul_zero, sum_const_zero] at this
  rwa [mul_assoc, Units.inv_mul_cancel_left, mul_assoc, ← mul_assoc G, j, one_mul, w382967, mul_vecMulVec, trace_vecMulVec,
    dotProduct_comm, zsmul_eq_mul, ← mul_zero (Δ : ℝ)] at this

end w581521.w569026.v747052
