import Mathlib

set_option autoImplicit false
noncomputable section
namespace w581521.w569026.w002806
open Matrix Polynomial Finset Module
abbrev M (m : ℕ) (R : Type) := Matrix (Fin m) (Fin m) R
variable {m n : ℕ}
def w731930 {R : Type} [CommRing R] (W : Matrix (Fin n) (Fin m) R) : Subalgebra R (M n R × M m R) where
  carrier := {x | W * x.2 = x.1 * W}
  mul_mem' {x y} (a : _ = _) (b : _ = _) := show W * (x.2 * y.2) = x.1 * y.1 * W by
    rw [← Matrix.mul_assoc, a, Matrix.mul_assoc, b, Matrix.mul_assoc]
  add_mem' {x y} (a : _ = _) (b : _ = _) := show W * (x.2 + y.2) = (x.1 + y.1) * W by rw [Matrix.mul_add, Matrix.add_mul, a, b]
  algebraMap_mem' r := by simp [Algebra.algebraMap_eq_smul_one]
theorem w329105 {R : Type} [CommRing R] {W : Matrix (Fin n) (Fin m) R} {A B} : (A, B) ∈ w731930 W ↔ W * B = A * W := .rfl
section
variable {R A B : Type} [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B] {S : Subalgebra R (A × B)} {x x' : A} {y y' : B}
theorem w073720 : (1, 1) ∈ S := one_mem S
theorem w302371 : (0, 0) ∈ S := zero_mem S
variable (h : (x, y) ∈ S) (h' : (x', y') ∈ S)
include h
theorem w773085 : (-x, -y) ∈ S := neg_mem h
theorem w012584 (k : ℕ) : (x ^ k, y ^ k) ∈ S := pow_mem h k
theorem w135551 (c : R) : (c • x, c • y) ∈ S := S.smul_mem h c
include h'
theorem w052607 : (x * x', y * y') ∈ S := mul_mem h h'
theorem w533347 : (x + x', y + y') ∈ S := add_mem h h'
theorem w996612 : (x - x', y - y') ∈ S := sub_mem h h'
end
theorem w757506 {R A B : Type} [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B] {S : Subalgebra R (A × B)} {x y} (h : (x, y) ∈ S)
    (P : R[X]) : (aeval x P, aeval y P) ∈ S :=
  aeval_prod_apply (x, y) P ▸ Algebra.adjoin_le (Set.singleton_subset_iff.2 h) (aeval_mem_adjoin_singleton R _)
open scoped Matrix.Norms.Operator in
theorem w193770 {S : Subalgebra ℝ (M n ℝ × M m ℝ)} {x y} (h : (x, y) ∈ S) : (NormedSpace.exp x, NormedSpace.exp y) ∈ S :=
  (Prod.ext (Prod.fst_exp (x, y)) (Prod.snd_exp (x, y)) : NormedSpace.exp (x, y) = (_, _)) ▸
    NormedSpace.exp_mem (R := ℝ) (s := S) S.toSubmodule.closed_of_finiteDimensional h
theorem w777707 {K : Type} [Field K] {E : M m K} (h : E * E = E) : E.trace = E.rank := by
  have : LinearMap.IsProj (LinearMap.range E.mulVecLin) (toLin' E) := ⟨fun x => LinearMap.mem_range_self _ x, by
    rintro _ ⟨y, rfl⟩; rw [toLin'_apply, mulVecLin_apply, mulVec_mulVec, h]⟩
  rw [← trace_toLin'_eq, this.trace]; rfl
theorem w104207 {j ζ : M m ℝ} (c : Commute j ζ) (h : j ^ 3 = -j) (t : ∀ k, ((j - ζ) * ζ ^ k).trace = 0) : ∃ q : ℚ, ((j - ζ) * j).trace = q := by
  let φ := Complex.ofRealAm.mapMatrix (m := Fin m)
  have w516402 : ∀ x, (φ x).trace = x.trace := fun x => (AddMonoidHom.map_trace Complex.ofRealHom x).symm
  let A := (Rat.castHom ℂ).fieldRange
  suffices ((φ j - φ ζ) * φ j).trace ∈ A from this.imp fun q e => Complex.ofReal_injective (by
    rw [← w516402, map_mul, map_sub, ← e]; rfl)
  replace c := c.map φ
  replace h : φ j ^ 3 = -φ j := by rw [← map_pow, h, map_neg]
  replace t : ∀ P : ℂ[X], ((φ j - φ ζ) * aeval (φ ζ) P).trace = 0 := fun P => by
    simp only [aeval_eq_sum_range, mul_sum, trace_sum, mul_smul_comm, trace_smul, ← map_pow, ← map_sub, ← map_mul, w516402, t,
      Complex.ofReal_zero, smul_zero, sum_const_zero]
  generalize φ j = j, φ ζ = ζ at *
  have r : ∀ E : M m ℂ, E * E = E → E.trace ∈ A := fun E e => w777707 e ▸ natCast_mem _ _
  have r2 : ∀ E : M m ℂ, E * E = E → Commute E j → (j * j * E).trace ∈ A ∧ Complex.I * (j * E).trace ∈ A := fun E e d => by
    have k : ∀ x : M m ℂ, x * x = x → Commute E x → (x * E).trace ∈ A := fun x a b => r _ (by rw [b.mul_mul_mul_comm, a, e])
    have h3 : j * (j * j) = -j := by rw [← h]; noncomm_ring
    have a := k (-(j * j)) (by simp [mul_assoc, h3]) (d.mul_right d).neg_right
    have b := k ((2 : ℂ)⁻¹ • (Complex.I • j - j * j)) (by
      simp only [smul_mul_smul_comm, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc, h3, Complex.I_mul_I, smul_smul, mul_neg, smul_sub, smul_neg]
      match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> ring) (((d.smul_right _).sub_right (d.mul_right d)).smul_right _)
    rw [neg_mul, trace_neg, neg_mem_iff] at a
    rw [smul_mul_assoc, sub_mul, trace_smul, trace_sub, smul_mul_assoc, trace_smul] at b
    exact ⟨a, by convert add_mem (mul_mem (ofNat_mem A 2) b) a using 1; simp⟩
  have ev : ∀ l : ℂ, ζ.charpoly.IsRoot l → l ^ 2 ∈ A := fun l z => by
    obtain ⟨g, e, d⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ ζ.charpoly_monic.ne_zero l
    have w450000 := (rootMultiplicity_pos ζ.charpoly_monic.ne_zero).2 z
    generalize rootMultiplicity l ζ.charpoly = k at e w450000
    obtain ⟨u, v, b⟩ := ((irreducible_X_sub_C l).coprime_iff_not_dvd.2 d).pow_left (m := k)
    have w617143 : ∀ P, aeval ζ (P * ζ.charpoly) = 0 := fun P => by rw [map_mul, aeval_self_charpoly, mul_zero]
    have i : aeval ζ (v * g) * aeval ζ (v * g) = aeval ζ (v * g) := by
      rw [← map_mul, ← sub_eq_zero, ← map_sub, ← w617143 (-(u * v)), e]; congr 1; linear_combination v * g * b
    have w110838 : (aeval ζ ((X - C l) * (v * g))).trace = 0 := (isNilpotent_trace_of_isNilpotent ⟨k + 1, by
      rw [← map_pow, ← w617143 ((X - C l) * v * (v * g) ^ k), e, mul_pow (X - C l)]; exact congrArg _ (by ring)⟩).eq_zero
    have n0 : (aeval ζ (v * g)).trace ≠ 0 := fun e0 => by
      rw [w777707 i, Nat.cast_eq_zero, Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at e0
      have := congrArg (fun P => (aeval ζ P).det) b
      rw [IsRoot, eval_charpoly] at z
      simp only [map_add, toLin'.map_eq_zero_iff.1 e0, add_zero, map_mul (aeval ζ) u, map_pow, det_mul, det_pow, map_one, det_one] at this
      rw [← neg_sub, map_neg, det_neg, map_sub, aeval_X, aeval_C, show algebraMap ℂ _ l = scalar _ l from rfl, z, mul_zero,
        zero_pow w450000.ne', mul_zero] at this
      exact zero_ne_one this
    have t1 := t (v * g)
    have a := (r2 _ i (by
      rw [aeval_eq_sum_range]; exact Commute.sum_left _ _ _ fun _ _ => (c.symm.pow_left _).smul_left _)).2
    rw [map_mul, map_sub, aeval_X, aeval_C, sub_mul, ← Algebra.smul_def, trace_sub, trace_smul, sub_eq_zero] at w110838
    rw [sub_mul, trace_sub, sub_eq_zero, w110838] at t1
    convert neg_mem (pow_mem (div_mem a (r _ i)) 2) using 1
    rw [t1, smul_eq_mul, ← mul_assoc, mul_div_cancel_right₀ _ n0, mul_pow, Complex.I_sq, neg_mul, neg_neg, one_mul]
  have t1 := t X
  rw [aeval_X, sub_mul, trace_sub, sub_eq_zero] at t1
  rw [sub_mul, trace_sub, trace_mul_comm ζ, t1, trace_eq_sum_roots_charpoly (ζ * ζ)]
  refine sub_mem (mul_one (j * j) ▸ (r2 1 (mul_one _) (.one_left _)).1) (multiset_sum_mem _ fun ν hν => ?_)
  obtain ⟨l, rfl⟩ := IsAlgClosed.exists_pow_nat_eq ν two_pos
  have := isRoot_of_mem_roots hν
  rw [IsRoot, eval_charpoly, show scalar _ (l ^ 2) - ζ * ζ = -((scalar _ l - ζ) * (scalar _ (-l) - ζ)) by
    rw [map_neg, map_pow]; linear_combination (norm := noncomm_ring) (scalar_commute l (fun _ => .all _ _) ζ).symm.eq, det_neg, det_mul,
    ← eval_charpoly, ← eval_charpoly] at this
  exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (by simp))).elim (ev l) fun e => neg_sq l ▸ ev _ e
theorem proj {Q : M m ℝ} (h : Q.PosDef) (N : Submodule ℝ (Fin m → ℝ)) (y : Fin m → ℝ) : ∃ y' ∈ N, ∀ k ∈ N, (y - y') ⬝ᵥ Q *ᵥ k = 0 := by
  obtain ⟨y', e⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (toBilin' Q).restrict N) Subspace.dual_finrank_eq.symm).1
    ((injective_iff_map_eq_zero _).2 fun x e => Subtype.ext (by_contra fun z => (h.dotProduct_mulVec_pos z).ne'
      ((toBilin'_apply' Q _ _).symm.trans (LinearMap.congr_fun e x)))) (toBilin' Q y ∘ₗ N.subtype)
  exact ⟨y', y'.2, fun k m => by
    rw [sub_dotProduct, ← toBilin'_apply', ← toBilin'_apply', sub_eq_zero]; exact (LinearMap.congr_fun e ⟨k, m⟩).symm⟩
section
variable {K : Type} [Field K] {a : M m K}
def v642264 (a : M m K) (w : Fin m → K) : Submodule K (Fin m → K) := (Algebra.adjoin K {a}).toSubmodule.map ((mulVecBilin K K).flip w)
theorem w088861 : finrank K (Algebra.adjoin K {a}) = (minpoly K a).natDegree := by
  rw [← finrank_quotient_span_eq_natDegree, ← show _ = Ideal.span _ from minpoly.ker_aeval_eq_span_minpoly K a,
    Algebra.adjoin_singleton_eq_range_aeval]
  exact (aeval (R := K) a).toLinearMap.quotKerEquivRange.finrank_eq.symm
theorem w151758 {W : Submodule K (Fin m → K)} {w} (h : W ≤ v642264 a w) : finrank K W ≤ (minpoly K a).natDegree :=
  (Submodule.finrank_mono h).trans ((Submodule.finrank_map_le _ _).trans_eq w088861)
theorem w934031 (u : ∀ c ∈ Algebra.adjoin K {a}, c ≠ 0 → IsUnit c) {W : Submodule K (Fin m → K)} (s : ∀ c ∈ Algebra.adjoin K {a}, ∀ v ∈ W, c *ᵥ v ∈ W)
    (h : finrank K W ≤ (minpoly K a).natDegree) : ∃ w ∈ W, W ≤ v642264 a w := by
  by_cases z : W = ⊥
  · exact ⟨0, zero_mem _, z ▸ bot_le⟩
  obtain ⟨w, m, z⟩ := W.ne_bot_iff.1 z
  refine ⟨w, m, (Submodule.eq_of_le_of_finrank_le (by rintro _ ⟨c, k, rfl⟩; exact s c k w m) (h.trans_eq ?_)).ge⟩
  rw [v642264, ← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun c e => Subtype.ext
    (by_contra fun k => z (mulVec_injective_of_isUnit (u _ c.2 k) (e.trans (mulVec_zero _).symm))))]
  exact w088861.symm
theorem w403806 (a0 : a ≠ 0) (u : ∀ c ∈ Algebra.adjoin K {a}, c ≠ 0 → IsUnit c) : Irreducible (minpoly K a) := by
  have := nontrivial_of_ne _ _ a0
  have : NoZeroDivisors (Algebra.adjoin K {a}) := ⟨fun {x y} e => or_iff_not_imp_left.2 fun n => Subtype.ext
    ((u _ x.2 fun k => n (Subtype.ext k)).mul_right_eq_zero.1 (congrArg Subtype.val e))⟩
  have := NoZeroDivisors.to_isDomain (Algebra.adjoin K {a})
  exact minpoly.algHom_eq (Algebra.adjoin K {a}).val Subtype.val_injective ⟨a, Algebra.self_mem_adjoin_singleton K a⟩ ▸
    minpoly.irreducible (Algebra.IsIntegral.isIntegral _)
def w595371 (E N : M m K) : Submodule K (Fin m → K) := LinearMap.range N.mulVecLin ⊓ LinearMap.ker E.mulVecLin
theorem w517429 (E N : M m K) : N.rank = (E * N).rank + finrank K (w595371 E N) := by
  have := (E.mulVecLin.domRestrict (LinearMap.range N.mulVecLin)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, ← LinearMap.range_comp, ← mulVecLin_mul,
    ← Submodule.finrank_map_subtype_eq _ (Submodule.comap _ _), Submodule.map_comap_subtype] at this
  exact this.symm
theorem w458773 {E N : M m K} (h : N * N = N) {v} : v ∈ w595371 E N ↔ N *ᵥ v = v ∧ E *ᵥ v = 0 := and_congr_left fun _ =>
  ⟨by rintro ⟨u, rfl⟩; exact (mulVec_mulVec _ _ _).trans (by rw [h]), fun e => ⟨v, e⟩⟩
end
theorem w747341 {Q : M m ℝ} (h : ∃ c : ℝ, 0 < c ∧ ∀ x : Fin m → ℝ, c * ∑ i, x i ^ 2 ≤ x ⬝ᵥ Q *ᵥ x) (b : M m ℝ) :
    ∃ C : ℕ, ∀ u, |u ⬝ᵥ b *ᵥ u| ≤ C * (u ⬝ᵥ Q *ᵥ u) := by
  obtain ⟨c, c0, h⟩ := h
  obtain ⟨C, hC⟩ := exists_nat_ge ((∑ i, ∑ j, |b i j|) / c)
  refine ⟨C, fun u => le_trans ?_ (mul_le_mul hC (h u) (by positivity) C.cast_nonneg)⟩
  rw [← mul_assoc, div_mul_cancel₀ _ c0.ne', sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [mulVec, dotProduct, mul_sum, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  have k := fun i => single_le_sum (f := fun i => u i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
  rw [mul_left_comm, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by nlinarith [k i, k j, sq_nonneg (u i + u j)], by nlinarith [k i, k j, sq_nonneg (u i - u j)]⟩)
    (abs_nonneg _)
theorem w968726 {T : ℝ} (h : 2 ≤ T) (n : ℕ) : n ≤ T ^ n :=
  (by exact_mod_cast Nat.lt_two_pow_self.le : (n : ℝ) ≤ 2 ^ n).trans (pow_le_pow_left₀ two_pos.le h n)
theorem w365333 (n : ℕ) : ∃ c : ℕ, ∀ (F : Type) [Field F] [NumberField F] (S : Set F) (T : ℝ) (j : F), finrank ℚ F ≤ n → 2 ≤ T → j ≠ 0 →
    ⊤ ≤ Submodule.span ℚ S → (∀ w ∈ S, IsIntegral ℤ w ∧ ∀ φ : F →ₐ[ℚ] ℂ, ‖φ w‖ ≤ T) → ∃ (Δ : ℕ) (s : F), 0 < Δ ∧ Δ ≤ T ^ c ∧
      (∀ t, (∀ w ∈ S, ∃ z : ℤ, Algebra.trace ℚ F (w * t) = z) → IsIntegral ℤ (Δ * t)) ∧ s ≠ 0 ∧ IsIntegral ℤ s ∧
      (∀ φ : F →ₐ[ℚ] ℂ, ‖φ s‖ ≤ T ^ c) ∧ Algebra.adjoin ℚ {s ^ 2 * j} = ⊤ := by
  classical
  refine ⟨n.factorial + (n + 2) * n + (n * (n * (2 * n) + 1) ^ n + 1), fun F _ _ S T j d w074002 w271445 sp h => ?_⟩
  have T1 : 1 ≤ T := by linarith
  obtain ⟨w, ws, w247127, w187560⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ S
  obtain ⟨b, rfl⟩ : ∃ b : Basis _ ℚ F, ⇑b = w := ⟨.mk w187560 (sp.trans_eq w247127.symm), Basis.coe_mk _ _⟩
  have d' : finrank ℚ (Submodule.span ℚ S) ≤ n := (Submodule.finrank_le _).trans d
  generalize finrank ℚ (Submodule.span ℚ S) = k at b ws d'
  have w879939 : Fintype.card (F →ₐ[ℚ] ℂ) ≤ n := (AlgHom.card ℚ F ℂ).trans_le d
  choose G hG using fun i i' => IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace (L := ℚ) ((h _ (ws i)).1.mul (h _ (ws i')).1))
  have e : Algebra.traceMatrix ℚ b = (Int.castRingHom ℚ).mapMatrix (of G) := Matrix.ext fun i i' => (hG i i').symm
  let L := fun φ : F →ₐ[ℚ] ℂ => ∑ i, monomial i.1 (φ (b i))
  have co : ∀ φ (i : Fin k), (L φ).coeff i = φ (b i) := fun φ i => by
    rw [finsetSum_coeff, sum_eq_single i (fun a _ k => coeff_monomial_of_ne _ (Fin.val_ne_of_ne k.symm)) (by simp), coeff_monomial_same]
  have w444354 : ∀ φ, (L φ ^ 2 * C (φ j)).natDegree ≤ 2 * n := fun φ => (natDegree_mul_C_le _ _).trans (natDegree_pow_le_of_le _
    (natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_monomial_le _).trans (i.2.le.trans d')))
  have φ₀ : F →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have key : ∀ φ x, L φ₀ = C x * L φ → x = 1 ∧ φ = φ₀ := fun φ x e => by
    have k : φ₀.toLinearMap = x • φ.toLinearMap := b.ext fun i => by simpa [co] using congrArg (coeff · i) e
    obtain rfl : 1 = x := by simpa using LinearMap.congr_fun k 1
    exact ⟨rfl, AlgHom.toLinearMap_injective (k.trans (one_smul _ _)).symm⟩
  obtain ⟨β, hβ⟩ : ∃ β : Fin (n * (2 * n) + 1), ∀ φ, (L φ₀ ^ 2 * C (φ₀ j) - if φ = φ₀ then 0 else L φ ^ 2 * C (φ j)).eval (β.1 : ℂ) ≠ 0 := by
    by_contra! z
    obtain ⟨φ, -, e⟩ := prod_eq_zero_iff.1 (eq_zero_of_natDegree_lt_card_of_eval_eq_zero (∏ φ, (L φ₀ ^ 2 * C (φ₀ j) -
      if φ = φ₀ then 0 else L φ ^ 2 * C (φ j))) (Nat.cast_injective.comp Fin.val_injective)
      (fun β => let ⟨φ, e⟩ := z β; (eval_prod _ _ _).trans (prod_eq_zero (mem_univ φ) e))
      ((Nat.lt_succ_of_le ((natDegree_prod_le _ _).trans ((sum_le_card_nsmul _ _ _ fun φ _ => (natDegree_sub_le _ _).trans (max_le (w444354 _) (by
        split_ifs; exacts [Nat.zero_le _, w444354 _]))).trans (Nat.mul_le_mul_right _ w879939)))).trans_eq (Fintype.card_fin _).symm))
    have c0 := C_ne_zero.2 ((map_ne_zero φ₀).2 w271445)
    split_ifs at e with k
    · exact zero_ne_one (key φ 0 (by simpa [w271445] using e)).1
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (φ j / φ₀ j) two_pos
    rw [(div_eq_iff ((map_ne_zero φ₀).2 w271445)).1 hx.symm, C_mul, C_pow, ← mul_assoc, ← mul_pow, sub_eq_zero, mul_left_inj' c0,
      sq_eq_sq_iff_eq_or_eq_neg, mul_comm, ← neg_mul, ← C_neg] at e
    exact k (e.elim (key _ _ · |>.2) (key _ _ · |>.2))
  have ev : ∀ φ, (L φ).eval (β.1 : ℂ) = φ (∑ i, b i * β.1 ^ i.1) := fun φ => by simp [L, eval_finsetSum]
  have d0 : ((of G).det : ℚ) ≠ 0 := by rw [Int.cast_det]; exact (congrArg det e).symm.trans_ne (Algebra.discr_not_zero_of_basis ℚ b)
  refine ⟨(of G).det.natAbs, ∑ i, b i * β.1 ^ i.1, Int.natAbs_pos.2 (Int.cast_ne_zero.1 d0), ?_, fun t ht => ?_,
    fun z => hβ φ₀ (by simp [ev, z]), IsIntegral.sum _ fun i _ => (h _ (ws i)).1.mul ((isIntegral_natCast _).pow _), fun φ => ?_, ?_⟩
  · rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_det]
    refine (det_le (abv := .abs) (x := T ^ (n + 2)) fun i i' => ?_).trans (le_trans ?_ (pow_le_pow_right₀ T1 le_self_add))
    · have := trace_eq_sum_embeddings ℂ (K := ℚ) (x := b i * b i')
      rw [← hG, eq_intCast, map_intCast] at this
      refine (Complex.norm_intCast _).symm.trans_le (this ▸ (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (T * T) fun φ _ => ?_).trans ?_))
      · rw [map_mul, norm_mul]; exact mul_le_mul ((h _ (ws i)).2 φ) ((h _ (ws i')).2 φ) (norm_nonneg _) (by linarith)
      · rw [nsmul_eq_mul, pow_add, pow_two]; exact mul_le_mul_of_nonneg_right ((Nat.cast_le.2 w879939).trans (w968726 w074002 n)) (by positivity)
    · rw [nsmul_eq_mul, Fintype.card_fin, pow_add T n.factorial, pow_mul]
      exact mul_le_mul ((Nat.cast_le.2 (Nat.factorial_le d')).trans (w968726 w074002 _)) (pow_le_pow_right₀ (one_le_pow₀ T1) d') (by positivity)
        (by positivity)
  · choose z hz using fun i => ht _ (ws i)
    have k := congrArg (((of G).adjugate.map (Int.castRingHom ℚ)) *ᵥ ·) (Algebra.traceMatrix_of_basis_mulVec b t)
    simp only [e, mulVec_mulVec, RingHom.mapMatrix_apply, ← Matrix.map_mul, adjugate_mul, mul_comm t, hz] at k
    have : IsIntegral ℤ ((of G).det * t) := by
      rw [← b.sum_equivFun t, mul_sum]
      refine IsIntegral.sum _ fun i _ => ?_
      have : (of G).det * b.equivFun t i = (((of G).adjugate *ᵥ z) i : ℤ) := by
        simpa [mulVec, dotProduct, one_apply, -zsmul_eq_mul, Matrix.intCast_apply] using congrFun k i
      rw [← Rat.cast_intCast, ← Rat.smul_def, smul_smul, this, Int.cast_smul_eq_zsmul]
      exact (h _ (ws i)).1.smul _
    rw [Nat.cast_natAbs]
    rcases abs_choice (of G).det with k | k <;> rw [k]
    exacts [this, by rw [Int.cast_neg, neg_mul]; exact this.neg]
  · rw [map_sum]
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (((n * (2 * n) + 1) ^ n : ℕ) * T) fun i _ => ?_).trans
      (le_trans ?_ (pow_le_pow_right₀ T1 le_add_self)))
    · rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast, mul_comm, ← Nat.cast_pow]
      exact mul_le_mul (Nat.cast_le.2 ((Nat.pow_le_pow_left β.2.le _).trans (Nat.pow_le_pow_right (by omega) (i.2.le.trans d'))))
        ((h _ (ws i)).2 φ) (norm_nonneg _) (by positivity)
    · rw [nsmul_eq_mul, pow_succ, ← mul_assoc, ← Nat.cast_mul, card_univ, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_right ((Nat.cast_le.2 (Nat.mul_le_mul_right _ d')).trans (w968726 w074002 _)) (by linarith)
  · rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic _),
      (Field.primitive_element_iff_algHom_eq_of_eval ℚ ℂ (fun _ => IsAlgClosed.splits _) _ φ₀).2 fun φ e => by_contra fun k =>
        hβ φ (by rw [if_neg (Ne.symm k)]; simpa [ev, sub_eq_zero] using e), IntermediateField.top_toSubalgebra]

end w581521.w569026.w002806
