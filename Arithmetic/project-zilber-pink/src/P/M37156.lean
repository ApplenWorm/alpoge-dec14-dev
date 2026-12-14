import Mathlib

set_option autoImplicit false
noncomputable section
namespace w581521.w011635
open Matrix Finset
abbrev M (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R
variable {n : ℕ} {ι Z : Type} [Fintype ι] [CommRing Z] [Algebra ℚ Z] {U : Submodule ℚ (M n ℚ)} {b b' : ι → M n ℚ}
variable (Z) in
def up : M n ℚ →ₐ[ℚ] M n Z := (Algebra.ofId ℚ Z).mapMatrix
theorem w157589 (x : M n ℚ) (i j : Fin n) : up Z x i j = algebraMap ℚ Z (x i j) := rfl
theorem w741913 (x : M n ℚ) : up Z xᵀ = (up Z x)ᵀ := rfl
theorem w137381 (x : M n ℚ) : (up Z x).trace = algebraMap ℚ Z x.trace := by simp [trace, w157589]
theorem w383175 {Z' : Type} [CommRing Z'] [Algebra ℚ Z'] (f : Z →+* Z') (x : M n ℚ) : f.mapMatrix (up Z x) = up Z' x :=
  Matrix.ext fun i j => f.toRatAlgHom.commutes _
theorem w554895 (x : M n ℚ) : up ℚ x = x := rfl

structure w779472 (U : Submodule ℚ (M n ℚ)) (b b' : ι → M n ℚ) : Prop where
  m : ∀ i, b i ∈ U
  m' : ∀ i, b' i ∈ U
  e : ∀ x ∈ U, ∑ i, (b' i * x).trace • b i = x
  e' : ∀ x ∈ U, ∑ i, (b i * x).trace • b' i = x
theorem w779472.symm (h : w779472 U b b') : w779472 U b' b := ⟨h.2, h.1, h.4, h.3⟩
def w982008 (U : Submodule ℚ (M n ℚ)) : Prop := ∀ x ∈ U, (∀ y ∈ U, (x * y).trace = 0) → x = 0
theorem w745450 (d : M n ℚ →ₗ[ℚ] M n ℚ) (w116464 : ∀ x ∈ U, d x ∈ U) (w396367 : ∀ x, d (d x) = x)
    (w398810 : ∀ x y, (d x * y).trace = (d y * x).trace) (nd : w982008 U) : ∃ (k : ℕ) (b : Fin k → M n ℚ),
    w779472 U b (fun i => (d (b i) * b i).trace⁻¹ • d (b i)) ∧ ∀ i, (d (b i) * b i).trace ≠ 0 := by
  obtain ⟨v, o⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := (((LinearMap.mul ℚ (M n ℚ)).compr₂ (traceLinearMap (Fin n) ℚ ℚ)).compl₁₂
    (d ∘ₗ U.subtype) U.subtype : LinearMap.BilinForm ℚ U)) ⟨fun x y => w398810 x y⟩
  have k : ∀ i (x : U), (d (v i) * x).trace = v.repr x i * (d (v i) * v i).trace := fun i x => by
    conv_lhs => rw [← v.sum_repr x]
    simp only [Submodule.coe_sum, Submodule.coe_smul, mul_sum, mul_smul_comm, trace_sum, trace_smul]
    exact sum_eq_single i (fun j _ e => (congrArg _ (o e.symm)).trans (smul_zero _)) (by simp)
  have z : ∀ i, (d (v i) * v i).trace ≠ 0 := fun i e => v.ne_zero i (Subtype.ext (by
    rw [← w396367 (v i), nd _ (w116464 _ (v i).2) fun y m => by rw [k i ⟨y, m⟩, e, mul_zero], map_zero]; rfl))
  have e : ∀ x ∈ U, ∑ i, ((d (v i) * v i).trace⁻¹ • d (v i) * x).trace • (v i).1 = x := fun x m => by
    simp only [smul_mul_assoc, trace_smul, k _ ⟨x, m⟩, smul_eq_mul, mul_comm (v.repr _ _), inv_mul_cancel_left₀ (z _)]
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val (v.sum_repr ⟨x, m⟩)
  refine ⟨_, fun i => v i, ⟨fun i => (v i).2, fun i => U.smul_mem _ (w116464 _ (v i).2), e, fun x m => ?_⟩, z⟩
  simpa only [map_sum, map_smul, w396367, smul_mul_assoc, trace_smul, w398810 _ (d x), trace_mul_comm x, smul_smul, smul_eq_mul,
    mul_comm (_⁻¹ : ℚ)] using congrArg d (e _ (w116464 x m))
theorem w930027 (nd : w982008 U) : ∃ (k : ℕ) (b b' : Fin k → M n ℚ), w779472 U b b' ∧ ∀ i, (b' i * b i).trace = 1 := by
  obtain ⟨k, b, h, z⟩ := w745450 .id (fun _ => id) (fun _ => rfl) trace_mul_comm nd
  exact ⟨k, b, _, h, fun i => by rw [smul_mul_assoc, trace_smul]; exact inv_mul_cancel₀ (z i)⟩
section
variable (h : w779472 U b b') {N : Type} [AddCommGroup N] [Module ℚ N] (β : M n ℚ →ₗ[ℚ] M n ℚ →ₗ[ℚ] N) {x : M n ℚ}
  (l : ∀ y ∈ U, x * y ∈ U ∧ y * x ∈ U)
include h l
theorem w779472.w780968 : ∑ i, β (x * b i) (b' i) = ∑ i, β (b i) (b' i * x) := by
  rw [sum_congr rfl fun i _ => congrArg (β · (b' i)) (h.e _ (l _ (h.m i)).1).symm,
    sum_congr rfl fun i _ => congrArg (β (b i)) (h.e' _ (l _ (h.m' i)).2).symm]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, trace_mul_comm (b _), mul_assoc]
  exact sum_comm
theorem w779472.w212437 : ∑ i, β (b i * x) (b' i) = ∑ i, β (b i) (x * b' i) := (h.symm.w780968 β.flip l).symm
theorem w779472.w067924 (y : M n ℚ) : Commute x (∑ i, b i * y * b' i) := by
  simpa only [Commute, SemiconjBy, mul_sum, sum_mul, mul_assoc, LinearMap.compl₂_apply, LinearMap.mul_apply', LinearMap.mulLeft_apply]
    using h.w780968 ((LinearMap.mul ℚ _).compl₂ (LinearMap.mulLeft ℚ y)) l
end
theorem w779472.w534218 (h : w779472 U b b') (o : 1 ∈ U) {X : M n Z} (c : ∀ y, Commute X (up Z (∑ i, b i * y * b' i))) :
    ∑ i, (up Z (b' i) * X).trace • up Z (b i) = X := by
  have s : ∀ (A B : M n Z) p q r, (A * up Z (single p q 1) * B) r q = A r p * B q q := fun A B p q r => by
    simp [mul_apply, w157589, single_apply, ite_and, apply_ite (algebraMap ℚ Z)]
  ext r p
  have k : ∀ q, ∑ i, (X * up Z (b i)) r p * up Z (b' i) q q = ∑ i, up Z (b i) r p * (up Z (b' i) * X) q q := fun q => by
    simpa only [← s, map_sum, map_mul, mul_sum, sum_mul, Matrix.sum_apply, mul_assoc] using congrFun₂ (c (single p q 1)).eq r q
  have e := congrArg (fun y => (X * up Z y) r p) (h.e 1 o)
  simp only [map_one, mul_one, map_sum, map_smul, mul_sum, mul_smul_comm, Matrix.sum_apply, Matrix.smul_apply] at e
  simp only [Algebra.smul_def, ← w137381] at e
  simp only [← e, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, trace, diag_apply, sum_mul]
  rw [sum_comm, sum_comm (f := fun i q => up Z (b' i) q q * _)]
  exact sum_congr rfl fun q _ => by simpa only [mul_comm] using (k q).symm
theorem w779472.w387721 {A : Subalgebra ℚ (M n ℚ)} (h : w779472 A.toSubmodule b b') {X : M n Z}
    (c : ∀ y, (∀ x ∈ A, Commute x y) → Commute X (up Z y)) : ∑ i, (up Z (b' i) * X).trace • up Z (b i) = X :=
  h.w534218 A.one_mem fun y => c _ fun _ m => h.w067924 (fun _ k => ⟨A.mul_mem m k, A.mul_mem k m⟩) y
theorem w742459 {A : Subalgebra ℚ (M n ℚ)} (nd : w982008 A.toSubmodule) {X : M n ℚ} (c : ∀ y, (∀ x ∈ A, Commute x y) → Commute X y) :
    X ∈ A := by
  obtain ⟨k, b, b', h, -⟩ := w930027 nd
  exact h.w387721 (Z := ℚ) c ▸ sum_mem fun i _ => A.smul_mem (h.m i) _
theorem w314679 (U : Submodule ℚ (M n ℚ)) : ∃ p : Fin n × Fin n → M n ℚ, (∀ i, p i ∈ U) ∧
    ∀ X ∈ Submodule.span ℂ (up ℂ '' U), ∑ i, X i.1 i.2 • up ℂ (p i) = X := by
  obtain ⟨f, e⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  refine ⟨fun i => f (single i.1 i.2 1), fun i => (f _).2, fun X m => ?_⟩
  induction m using Submodule.span_induction with
  | mem x m =>
    obtain ⟨x, m, rfl⟩ := m
    have : x = ∑ i : Fin n × Fin n, x i.1 i.2 • single i.1 i.2 (1 : ℚ) := by
      simpa [Fintype.sum_prod_type] using matrix_eq_sum_single x
    conv_rhs => rw [← show (f x).1 = x from congrArg Subtype.val (LinearMap.congr_fun e ⟨x, m⟩), this]
    simp only [w157589, algebraMap_smul, map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul]
  | zero => simp
  | add x y _ _ p q => simp only [Matrix.add_apply, add_smul, sum_add_distrib, p, q]
  | smul c x _ p => simp only [Matrix.smul_apply, smul_assoc, ← smul_sum, p]
theorem w073904 (w p r : ι → ℝ) (N : ℝ) (t : ℤ) (w579066 : ∀ i, 0 < w i) (a : ∀ i, |r i| ≤ p i) (e : ∑ i, w i * (p i - r i) = N * t)
    (l : 2 * ∑ i, w i * p i < N) (i : ι) : r i = p i := by
  have u : ∀ i ∈ univ, 0 ≤ w i * (p i - r i) := fun i _ => mul_nonneg (w579066 i).le (sub_nonneg.2 (abs_le.1 (a i)).2)
  have v : ∑ i, w i * (p i - r i) ≤ 2 * ∑ i, w i * p i := by
    rw [mul_sum]; exact sum_le_sum fun i _ => by nlinarith [w579066 i, (abs_le.1 (a i)).1]
  have := sum_nonneg u
  have w314287 : 0 < N := by linarith
  obtain rfl : t = 0 := le_antisymm (Int.lt_add_one_iff.1 (Int.cast_lt (R := ℝ).1 (by push_cast; nlinarith)))
    (Int.cast_le (R := ℝ).1 (by push_cast; nlinarith))
  exact (sub_eq_zero.1 ((mul_eq_zero.1 ((sum_eq_zero_iff_of_nonneg u).1 (by simpa using e) i (mem_univ i))).resolve_left (w579066 i).ne')).symm
theorem w029846 (f : ι → ℚ) : ∃ C : ℕ, 0 < C ∧ ∀ i, ∃ z : ℤ, C • f i = z := ⟨∏ i, (f i).den, prod_pos fun i _ => (f i).den_pos, fun i => by
  obtain ⟨k, e⟩ := dvd_prod_of_mem (fun i => (f i).den) (mem_univ i)
  exact ⟨k * (f i).num, by rw [e, nsmul_eq_mul]; push_cast; rw [← Rat.den_mul_eq_num]; ring⟩⟩
theorem v185148 {σ : Type} (P : MvPolynomial σ ℚ) : ∃ C : ℕ, 0 < C ∧ ∀ (Z : Type) [CommRing Z] [Algebra ℚ Z] (O : Subring Z) (L : ℕ)
    (x y : σ → Z), (∀ i, x i ∈ O ∧ y i ∈ O) → C • P.aeval x ∈ O ∧ ∃ t ∈ O, C • P.aeval (x + L • y) = C • P.aeval x + L • t := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨c.den, c.den_pos, fun Z _ _ O L x y _ => ⟨by
      rw [MvPolynomial.algHom_C, ← map_nsmul, nsmul_eq_mul, Rat.den_mul_eq_num, map_intCast]; exact intCast_mem O _, 0, zero_mem _, by simp⟩⟩
  | add p q u v =>
    obtain ⟨C, C0, u⟩ := u
    obtain ⟨C', C1, v⟩ := v
    refine ⟨C * C', mul_pos C0 C1, fun Z _ _ O L x y h => ?_⟩
    obtain ⟨a, t, m, e⟩ := u Z O L x y h
    obtain ⟨a', t', m', e'⟩ := v Z O L x y h
    refine ⟨?_, _, add_mem (nsmul_mem m C') (nsmul_mem m' C), ?_⟩
    · convert add_mem (nsmul_mem a C') (nsmul_mem a' C) using 1
      simp only [map_add, nsmul_eq_mul]; push_cast; ring
    rw [map_add, map_add]
    generalize x + L • y = x' at *
    simp only [nsmul_eq_mul] at e e' ⊢
    push_cast
    linear_combination C' * e + C * e'
  | mul_X p i u =>
    obtain ⟨C, C0, u⟩ := u
    refine ⟨C, C0, fun Z _ _ O L x y h => ?_⟩
    obtain ⟨a, t, m, e⟩ := u Z O L x y h
    refine ⟨?_, _, add_mem (mul_mem a (h i).2) (mul_mem m (add_mem (h i).1 (nsmul_mem (h i).2 L))), ?_⟩
    · simpa only [map_mul, MvPolynomial.aeval_X, smul_mul_assoc] using mul_mem a (h i).1
    simp only [map_mul, MvPolynomial.aeval_X, Pi.add_apply, Pi.smul_apply]
    generalize x + L • y = x' at *
    simp only [nsmul_eq_mul] at e ⊢
    linear_combination (x i + L * y i) * e
theorem w620623 {O : Subring Z} {X : M n Z} (h : ∀ i j, X i j ∈ O) : ∃ Y : M n O, O.subtype.mapMatrix Y = X :=
  ⟨fun i j => ⟨_, h i j⟩, rfl⟩
theorem w756253 {O : Subring Z} {X : M n Z} (h : ∀ i j, X i j ∈ O) (L : ℕ) : ∃ t ∈ O, (1 + L • X).det = 1 + L • t := by
  obtain ⟨Y, rfl⟩ := w620623 h
  have := congrArg O.subtype (det_one_add_smul (L : O) Y)
  rw [RingHom.map_det, Nat.cast_smul_eq_nsmul, map_add, map_one, map_nsmul, add_assoc, sq, ← mul_assoc, ← add_mul, mul_comm,
    ← nsmul_eq_mul] at this
  exact ⟨_, Subtype.property _, this⟩
theorem w056107 {X : M n ℂ} (h : ∀ i j, IsIntegral ℤ (X i j)) {ζ : ℂ} (m : ζ ∈ spectrum ℂ (1 + 3 • X)) :
    ∃ w, IsIntegral ℤ w ∧ ζ = 1 + 3 * w := by
  refine ⟨(ζ - 1) / 3, ?_, by ring⟩
  have : (ζ - 1) / 3 ∈ spectrum ℂ X := fun u => m (show IsUnit _ by
    convert (((three_ne_zero (α := ℂ)).isUnit.map (algebraMap ℂ (M n ℂ))).mul u) using 1
    simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    module)
  obtain ⟨Y, rfl⟩ : ∃ Y : M n (integralClosure ℤ ℂ), Y.map (algebraMap _ ℂ) = X := ⟨fun i j => ⟨_, h i j⟩, rfl⟩
  rw [mem_spectrum_iff_isRoot_charpoly, charpoly_map, Polynomial.IsRoot, Polynomial.eval_map] at this
  exact isIntegral_trans (A := integralClosure ℤ ℂ) _ ⟨_, Y.charpoly_monic, this⟩
theorem w648953 {a p x : M n ℂ} {c : ℂ} (m : p ∈ Algebra.adjoin ℂ {a}) (i : p * p = p) (e : a * x = c • x) : p * x = x ∨ p * x = 0 := by
  obtain ⟨μ, k⟩ : ∃ μ : ℂ, p * x = μ • x := by
    clear i
    induction m using Algebra.adjoin_induction with
    | mem _ m => exact ⟨c, m ▸ e⟩
    | algebraMap r => exact ⟨r, (Algebra.smul_def r x).symm⟩
    | add _ _ _ _ u v => exact u.elim fun s u => v.elim fun t v => ⟨s + t, by rw [add_mul, u, v, add_smul]⟩
    | mul _ _ _ _ u v => exact u.elim fun s u => v.elim fun t v => ⟨t * s, by rw [mul_assoc, v, mul_smul_comm, u, smul_smul]⟩
  have := mul_assoc p p x
  rw [i, k, mul_smul_comm] at this
  exact (eq_or_ne μ 0).symm.imp (fun z => (smul_right_injective _ z this).symm) fun z => by rw [k, z, zero_smul]
theorem w058865 {P : Polynomial ℚ} (h : P ≠ 0) : ∃ C : ℕ, ∀ m (X : M m ℚ), P.aeval X = 0 → X.trace ≤ m * C := by
  obtain ⟨C, hC⟩ := ((P.rootSet_finite ℂ).image Complex.re).bddAbove
  refine ⟨⌈C⌉₊, fun m X e => Rat.cast_le (K := ℝ).1 ?_⟩
  have := congrArg Complex.reAddGroupHom (trace_eq_sum_roots_charpoly (up ℂ X))
  rw [w137381, map_multiset_sum] at this
  refine (show (X.trace : ℝ) = _ from this).trans_le ((Multiset.sum_le_card_nsmul _ (⌈C⌉₊ : ℝ) ?_).trans ?_)
  · refine Multiset.forall_mem_map_iff.2 fun x a => (hC ⟨x, Polynomial.mem_rootSet.2 ⟨h, by_contra fun c => ?_⟩, rfl⟩).trans (Nat.le_ceil C)
    have := spectrum.subset_polynomial_aeval _ (P.map (algebraMap ℚ ℂ))
      ⟨x, mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots a), rfl⟩
    rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_algHom_apply, e, map_zero, spectrum.mem_iff, sub_zero] at this
    exact this ((Ne.isUnit ((Polynomial.eval_map_algebraMap _ _).trans_ne c)).map _)
  rw [Multiset.card_map, nsmul_eq_mul]
  push_cast
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((Polynomial.card_roots' _).trans_eq (by simp))) (Nat.cast_nonneg _)

end w581521.w011635
